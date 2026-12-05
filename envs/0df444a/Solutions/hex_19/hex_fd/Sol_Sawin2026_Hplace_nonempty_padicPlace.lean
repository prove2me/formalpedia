-- Prove2me | solution 1 for Sawin2026.Hplace.nonempty_padicPlace
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:45:03.062771+00:00
-- url     : https://prove2.me/submissions/b46688bb-67c1-4f3e-b5cc-0750e9d1bdfd

import Definitions.hex_70.hex_af.Def_GRHLeanT016

-- GRHLean (Def_GRHLeanT000) makes Classical.decEq a global instance; undo it here.
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Every prime has a `p`-adic place: a ring hom `ℂ →+* ℂ_[p]`

`ℂ` and `ℂ_[p]` are algebraically closed of characteristic zero and both have cardinality
`𝔠`, so they are isomorphic as abstract fields (Steinitz). Mathlib has the isomorphism theorem
(`IsAlgClosed.ringEquiv_of_equiv_of_charZero`) and the lower bound `𝔠 ≤ #ℂ_[p]`; the upper
bound `#ℂ_[p] ≤ 𝔠` is proved here from the chain of dense maps `ℚ → ℚ_[p]`,
`PadicAlgCl p → ℂ_[p]` and the algebraic bound `#PadicAlgCl p ≤ max #ℚ_[p] ℵ₀`. -/

namespace Sawin2026.Hplace

open Cardinal

/-- A Fréchet-Urysohn Hausdorff space with a dense map from `Y` has at most `#(ℕ → Y)`
points: each point is the limit of a sequence in the range, and limits are unique. -/
theorem mk_le_of_denseRange {X Y : Type} [TopologicalSpace X] [FrechetUrysohnSpace X]
    [T2Space X] (f : Y → X) (hf : DenseRange f) : #X ≤ #(ℕ → Y) := by
  have hseq : ∀ x : X, ∃ u : ℕ → Y, Filter.Tendsto (f ∘ u) Filter.atTop (nhds x) := by
    intro x
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hf.closure_eq ▸ Set.mem_univ x)
    choose u hu using hs
    refine ⟨u, ?_⟩
    have : f ∘ u = s := funext hu
    rw [this]
    exact hlim
  choose g hg using hseq
  refine mk_le_of_injective (f := g) ?_
  intro x y hxy
  have h1 := hg x
  rw [hxy] at h1
  exact tendsto_nhds_unique h1 (hg y)

theorem mk_nat_arrow_le_continuum {Y : Type} (hY : #Y ≤ 𝔠) : #(ℕ → Y) ≤ 𝔠 := by
  rw [← power_def, mk_nat]
  calc #Y ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := power_le_power_right hY
    _ = 𝔠 := continuum_power_aleph0

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 :=
  (mk_le_of_denseRange _ (Padic.denseRange_ratCast p)).trans
    (mk_nat_arrow_le_continuum ((mk_eq_aleph0 ℚ).le.trans aleph0_lt_continuum.le))

theorem mk_padicAlgCl_le (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
    (max_le (mk_padic_le p) aleph0_lt_continuum.le)

theorem mk_padicComplex (p : ℕ) [Fact p.Prime] : #ℂ_[p] = 𝔠 :=
  le_antisymm
    ((mk_le_of_denseRange _ UniformSpace.Completion.denseRange_coe).trans
      (mk_nat_arrow_le_continuum (mk_padicAlgCl_le p)))
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

/-- `ℂ ≃+* ℂ_[p]` as abstract fields (uses choice; not continuous). -/
theorem nonempty_ringEquiv (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* ℂ_[p]) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [mk_complex]; exact aleph0_lt_continuum)
    ?_
  exact Cardinal.eq.1 (by rw [mk_complex, mk_padicComplex])

/-- Every prime carries a GRHLean `PadicPlace`, discharging the `hplace` hypothesis. -/
theorem nonempty_padicPlace (p : ℕ) [Fact p.Prime] : Nonempty (GRHLean.PadicPlace p) :=
  (nonempty_ringEquiv p).map fun e => ⟨e.toRingHom⟩

end Sawin2026.Hplace


open Sawin2026.Hplace Sawin2026 in
theorem solution (p : ℕ) [Fact p.Prime] : Nonempty (GRHLean.PadicPlace p) :=
  Sawin2026.Hplace.nonempty_padicPlace p
