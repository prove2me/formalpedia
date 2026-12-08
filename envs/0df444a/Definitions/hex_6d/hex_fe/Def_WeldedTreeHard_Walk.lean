-- Prove2me | Definitions.hex_6d.hex_fe.Def_WeldedTreeHard_Walk
-- name    : WeldedTreeHard_Walk
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:50.775829+00:00
-- url     : https://prove2.me/theorems/6dfe0fe0-e668-56c9-8869-000df789a3e3
-- title:
--   The discrete quantum walk with the compressed oracle: half-edges H^ν_c, column-direction states |c, ν⟩, R, SWAP, S and S_∘
-- statement:
--   $H^\nu_c=\{(v,\alpha):v\in col(c),\ col(Nb(v,\alpha))=c+\nu\}$, $\nu\in\{+,0,-\}=\{1,0,-1\}$; $|c,\nu\rangle=(|H^\nu_c|M)^{-1/2}\sum_{(v,\alpha)\in H^\nu_c}\sum_{l\in[M]}|l,\alpha,0\rangle|[v\to l]\rangle_L|\perp\rangle_C$ for $c\ne0$ and $|H^\nu_0|^{-1/2}\sum_{(0,\alpha)\in H^\nu_0}|0,\alpha,0\rangle|\perp\rangle_I$; $R=\mathrm{Span}\{|c,\nu\rangle:|H^\nu_c|>0\}$; SWAP exchanges the query label and the answer register; $S=cpWT\cdot SWAP\cdot cpWT$; $S_\circ=pC_{edg}pC^{for}_{lab}P\,SWAP\,P\,pC^{for}_{lab}pC_{edg}$.
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 5, pp. 46-47

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

/-!
# The discrete quantum walk with the compressed oracle (Section 5)

Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*, arXiv:2609.20651v1,
pp. 46–48. Directions `ν ∈ {+, 0, −}` are the integers `1, 0, −1`.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

variable {n : ℕ}

/-- The directed half-edges `H^ν_c := {(v, α) : v ∈ col(c), col(Nb(v, α)) = c + ν}` (p. 46), with `Nb` the
neighbor function of the welded tree (published `Nb` with the identity edge permutation; a
color-preserving permutation does not change columns). -/
noncomputable def halfEdges (l : ℕ) (G : WeldedInstance n) (c : ℕ) (ν : ℤ) : Finset (ℕ × Fin 3) :=
  ((Finset.range (numV n)) ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    col n p.1 = c ∧ ((col n (G.Nb l (Equiv.refl _) p.1 p.2) : ℕ) : ℤ) = (c : ℤ) + ν

/-- The label database `[v → x]` with the single record `v ↦ x` (`v, x ∈ [M]`). -/
def singleLab (v x : ℕ) : LabelDb n := addLab ⊥ v x

/-- The column-direction state `|c, ν⟩` (p. 46): for `c ≠ 0`,
`(|H^ν_c| M)^{-1/2} Σ_{(v,α) ∈ H^ν_c} Σ_{l ∈ [M]} |l, α, 0⟩_{XY} |[v → l]⟩_L |⊥⟩_C`; for `c = 0`,
`|H^ν_0|^{-1/2} Σ_{(0,α) ∈ H^ν_0} |0, α, 0⟩_{XY} |⊥⟩_I`. -/
noncomputable def colState (l : ℕ) (G : WeldedInstance n) (c : ℕ) (ν : ℤ) :
    Hil (QReg n × Db l G) :=
  if c = 0 then
    ((Real.sqrt ((halfEdges l G 0 ν).card : ℝ))⁻¹ : ℂ) •
      ∑ p ∈ halfEdges l G 0 ν,
        WeldedPath.ket (((natToBits (2 * n + 1) 0, p.2), (0 : Qubits (2 * n + 1))), emptyDb l G)
  else
    ((Real.sqrt (((halfEdges l G c ν).card : ℝ) * (labelBound n : ℝ)))⁻¹ : ℂ) •
      ∑ p ∈ halfEdges l G c ν, ∑ x ∈ Finset.Icc 1 (labelBound n),
        WeldedPath.ket (((natToBits (2 * n + 1) x, p.2), (0 : Qubits (2 * n + 1))),
          ((singleLab p.1 x : LabelDb n), (fun _ => ⊥ : EdgeDb l G)))

/-- `R = Span{|c, ν⟩ : |H^ν_c| > 0, ν ∈ {+, 0, −}}` (p. 47), `c ∈ [0, 2n + 1]`. -/
noncomputable def walkSpace (l : ℕ) (G : WeldedInstance n) : Submodule ℂ (Hil (QReg n × Db l G)) :=
  Submodule.span ℂ {ψ | ∃ c ν, c ≤ 2 * n + 1 ∧ (ν = 1 ∨ ν = 0 ∨ ν = -1) ∧
    0 < (halfEdges l G c ν).card ∧ ψ = colState l G c ν}

/-- The SWAP of the query-input label and the query-output register, `|l, α, a⟩ ↦ |a, α, l⟩` (p. 46). -/
noncomputable def swapXY (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  basisMap fun p => (((p.1.2, p.1.1.2), p.1.1.1), p.2)

/-- The shift operator `S = cpWT · SWAP · cpWT` (p. 47). -/
noncomputable def shiftS (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  (cpWT l G).comp ((swapXY l G).comp (cpWT l G))

/-- `S_∘ := pC_edg · pC^{for}_lab · P · SWAP · P · pC^{for}_lab · pC_edg` (p. 47). -/
noncomputable def shiftCirc (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  (pCedge l G).comp ((pCforLab l G).comp ((xorP l G).comp ((swapXY l G).comp
    ((xorP l G).comp ((pCforLab l G).comp (pCedge l G))))))

end WeldedTreeHard


