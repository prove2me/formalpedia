-- Prove2me | Definitions.hex_da.hex_f8.Def_QFTLocalOps_SecVA
-- name    : QFTLocalOps_SecVA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:44.854977+00:00
-- url     : https://prove2.me/theorems/daf8ac44-e018-5ace-92bd-59d689179b75
-- title:
--   Section V A: probe modes, the projector $\Pi$ and the post-selected state $\omega'$
-- statement:
--   For a probe field $\Psi$ in a GNS representation $(H_P,\pi_P,|\mathrm{vac}\rangle)$: test functions $h_{j,1},h_{j,2}$ forming $n$ independent modes ($\langle h_{j,1},Eh_{j,2}\rangle=1$, other products $0$), $\vec\xi\cdot\vec R=\Psi(\sum\xi_{j,k}h_{j,k})$, the operator
--   $$\Pi=\frac1{(2\pi)^n}\int d\vec\xi\,e^{-\vec\xi^2/4}e^{-i\vec\xi\cdot\vec R}\qquad(76)$$
--   (weak integral) and the post-selected state $\omega'(X)=\omega(\Pi X\Pi)/\omega(\Pi)$ (81).
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 21-23, Section V A, eqs. (76)-(81), (85)

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_9c.hex_57.Def_QFTLocalOps_FV

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-! # The asymptotic FV scheme of Section V A (arXiv:2607.12976v2, pp. 21-23, eqs. (74)-(93))

The probe `Ψ` is a free scalar field in the GNS representation `(H_P, π_P, |vac⟩)` of a quasi-free
state `ω` (eq. (79)). Test functions `h_{j,1}, h_{j,2}` (`j < n`) give `n` independent modes
`(R_{j,1}, R_{j,2}) = (Ψ(h_{j,1}), Ψ(h_{j,2}))`: `[R_{j,1}, R_{j,2}] = i`, all other commutators
vanish. For `ξ ∈ ℝ^{2n}`, `e^{i ξ·R} = e^{iΨ(Σ ξ_{j,k} h_{j,k})}`. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

namespace FreeScalarQFT

variable {st : Spacetime E M} (Ψ : FreeScalarQFT st)

/-- The test function `ξ·h = Σ_{j,k} ξ_{j,k} h_{j,k}`. -/
noncomputable def lin {n : ℕ} (h : Fin n → Fin 2 → testFun E M) (ξ : Fin n × Fin 2 → ℝ) :
    testFun E M :=
  ∑ p : Fin n × Fin 2, ξ p • h p.1 p.2

/-- The `h_{j,k}` define `n` independent modes: `⟨h_{j,1}, E h_{j,2}⟩ = 1` and all other
symplectic products between different `h`'s vanish. -/
def IsModes {n : ℕ} (h : Fin n → Fin 2 → testFun E M) : Prop :=
  ∀ p q : Fin n × Fin 2, Ψ.symp (h p.1 p.2) (h q.1 q.2) =
    if p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1 then 1 else if p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 then -1 else 0

/-- `Π` is the operator (76) `Π = (2π)^{-n} ∫ dξ e^{-ξ²/4} e^{-iξ·R}` (weak integral) in the
representation `π_P`. -/
def IsPi {HP : Type*} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP] [CompleteSpace HP]
    (πP : WeylRep HP Ψ.σ) {n : ℕ} (h : Fin n → Fin 2 → testFun E M) (Pi : HP →L[ℂ] HP) :
    Prop :=
  ∀ u v : HP, inner ℂ u (Pi v) =
    ((2 * Real.pi) ^ n : ℝ)⁻¹ • ∫ ξ : Fin n × Fin 2 → ℝ,
      (Real.exp (-(∑ p, ξ p ^ 2) / 4) : ℂ) * inner ℂ u (πP.toLin (Ψ.weyl (-(lin h ξ))) v)

/-- The post-selected probe state (81), `ω'(X) = ω(Π X Π)/ω(Π) = ⟨Π vac, X Π vac⟩/⟨vac, Π vac⟩`. -/
noncomputable def postSel {HP : Type*} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
    (vac : HP) (Pi : HP →L[ℂ] HP) (X : HP →L[ℂ] HP) : ℂ :=
  inner ℂ (Pi vac) (X (Pi vac)) / inner ℂ vac (Pi vac)

end FreeScalarQFT

end QFTLocalOps


