-- Prove2me | Definitions.hex_72.hex_4d.Def_NodeStableProj_Main_Release
-- name    : NodeStableProj_Main_Release
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:35:15.282166+00:00
-- url     : https://prove2.me/theorems/724df1a0-e2b3-53a0-ad11-f6eff3263f68
-- title:
--   The idealized private-size release mechanism of Theorem 3.5 (Appendix C)
-- statement:
--   The release mechanism of Appendix C as a law on pairs (edge set, degree bound), depending only on the graph $G$:
--
--   1. The size estimate is $N=\max\{1,\,|V|+B+Z\}$ with $(\varepsilon_s,\delta_s)=(\varepsilon/2,\delta/2)$, where $B$ and the truncated discrete Laplace variable $Z$ are those of the mission's size-estimate definitions.
--   2. The vertices are placed into $[N]=\{1,\dots,N\}$ by a uniformly random injection $\pi$ and the graph is padded with isolated vertices to vertex set $[N]$ (`padGraph`, with labels given by `lab`).
--   3. The degree bound is $\hat D_N=D+\lceil 9216(\lambda_N\sqrt D+\lambda_N^2)\rceil$ with $\lambda_N=\log(18N/\delta)\sqrt{\log(6/\delta)}/(\varepsilon/2)$ (`lamN`, `dHat`), and $\tilde\varepsilon_N=\tfrac12(\varepsilon/2)/\sqrt{\hat D_N\log(6/\delta)}$ (`epsT`).
--   4. Algorithm 1 with parameters $D,\hat D_N,\tilde\varepsilon_N$ and a fallback rule $F(\hat D_N)$ runs on the padded graph, and the edges of $G$ whose images it keeps are released together with $\hat D_N$ (`pull`, `releaseVal`, `condRelease`, `idealRelease`).
--
--   **Formalization Note.** The constant $9216=96^2$ comes from the constant $c_1=24$ of the accuracy lemma for the noisy counter and the choice $c_0=1/2$; the paper states these choices with unspecified constants. Averaging over all injections is the uniform random injection.
-- source:
--   Theorem 3.5 and Appendix C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 33-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_28.hex_ed.Def_NodeStableProj_Main_SizeEstimate
import Definitions.hex_7a.hex_e6.Def_NodeStableProj_Main_Machine

/-! The idealized release mechanism of Theorem 3.5 (Appendix C): private size estimate, padding by a
uniformly random injection into `[N]`, the projection of Algorithm 1 on the padded graph, and the
result pulled back to the original labels. It depends only on the graph. -/

open MeasureTheory

namespace NodeStableProj.Release
open NodeStableProj.Main

/-- `λ_N = log(9N/δ_p) √(ln(3/δ_p)) / ε_p` with `ε_p = ε/2`, `δ_p = δ/2`. -/
noncomputable def lamN (ε δ : ℝ) (N : ℕ) : ℝ :=
  Real.log (18 * N / δ) * Real.sqrt (Real.log (6 / δ)) / (ε / 2)

/-- `D̂_N = D + ⌈9216 (λ_N √D + λ_N²)⌉` (`9216 = 96²`, from `c₁ = 24` and `c₀ = 1/2`). -/
noncomputable def dHat (D : ℕ) (ε δ : ℝ) (N : ℕ) : ℕ :=
  D + ⌈9216 * (lamN ε δ N * Real.sqrt D + lamN ε δ N ^ 2)⌉₊

/-- `ε̃_N = (1/2) ε_p / √(D̂_N ln(3/δ_p))`. -/
noncomputable def epsT (D : ℕ) (ε δ : ℝ) (N : ℕ) : ℝ :=
  1 / 2 * (ε / 2) / Real.sqrt ((dHat D ε δ N : ℝ) * Real.log (6 / δ))

/-- The label in `[N] = {1, …, N}` of a vertex under the injection `π` (`0` outside `V`). -/
def lab {V : Finset ℕ} {N : ℕ} (π : ↥V ↪ Fin N) (v : ℕ) : ℕ :=
  if h : v ∈ V then (π ⟨v, h⟩ : ℕ) + 1 else 0

/-- The padded graph on `[N]`. -/
def padGraph (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) : Graph where
  V := Finset.Icc 1 N
  E := G.E.image (Sym2.map (lab π))
  loopless := fun e he => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    have hl := G.loopless f hf
    have hs := G.edge_subset f hf
    induction f using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      intro hab
      have ha : a ∈ G.V := hs a (Sym2.mem_mk_left a b)
      have hb : b ∈ G.V := hs b (Sym2.mem_mk_right a b)
      simp only [lab, dif_pos ha, dif_pos hb, add_left_inj] at hab
      exact hl (Sym2.mk_isDiag_iff.2
        (congrArg Subtype.val (π.injective (Fin.val_injective hab))))
  edge_subset := fun e he x hx => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    have haV : a ∈ G.V := G.edge_subset f hf a ha
    simp only [lab, dif_pos haV, Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), (π ⟨a, haV⟩).isLt⟩

/-- The edges of `G` whose image under `π` is an edge of `H`. -/
def pull (G : Graph) {N : ℕ} (π : ↥G.V ↪ Fin N) (H : Graph) : Finset (Sym2 ℕ) :=
  G.E.filter (fun e => Sym2.map (lab π) e ∈ H.E)

/-- The release value `(E, D̂)`. -/
def releaseVal (E : Finset (Sym2 ℕ)) (Dh : ℕ) : ReleaseOutput :=
  (some (E, Dh) : Option (Finset (Sym2 ℕ) × ℕ))

/-- The release law conditioned on the size estimate `N`: average over the injections
`π : V(G) ↪ [N]` of the pulled-back output of Algorithm 1 on the padded graph, with fallback rule
`F D̂`. -/
noncomputable def condRelease (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph) (N : ℕ) :
    Measure ReleaseOutput :=
  ∑ π : ↥G.V ↪ Fin N, ((Fintype.card (↥G.V ↪ Fin N) : ENNReal))⁻¹ •
    (alg1Law D (dHat D ε δ N) (epsT D ε δ N) (F (dHat D ε δ N)) (padGraph G π)).map
      (fun H => releaseVal (pull G π H) (dHat D ε δ N))

/-- The idealized release law: `N = max 1 (|V| + B + Z)`, then `condRelease`. -/
noncomputable def idealRelease (F : ℕ → Graph → Graph) (D : ℕ) (ε δ : ℝ) (G : Graph) :
    Measure ReleaseOutput :=
  (sizeEstimateLaw (ε / 2) (δ / 2) G.V.card).bind
    (fun s => condRelease F D ε δ G (max 1 s).toNat)

end NodeStableProj.Release


