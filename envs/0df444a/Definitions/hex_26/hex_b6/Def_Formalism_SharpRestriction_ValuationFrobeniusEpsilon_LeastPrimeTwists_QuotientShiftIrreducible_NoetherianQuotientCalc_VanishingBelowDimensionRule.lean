-- Prove2me | Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:58:51.214375+00:00
-- url     : https://prove2.me/theorems/26b667b4-c29d-5ac8-942f-d93931b05947
-- title:
--   Vanishing Below Dimension Rule
-- statement:
--   Definitions and structural lemmas for Vanishing Below Dimension Rule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace E4
section Gen
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def isoTop (F : GMod B R k) (N : Submodule R F.M) (h : N = ⊤) : GIso (F.sub N) F where
  e := LinearEquiv.ofTop N h
  map_gr m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, h ▸ Submodule.mem_top⟩, hx, rfl⟩
def isoAnn (F : GMod B R k) (s : R) (d : Deg k) (h : ∀ x : F.M, s • x = 0) :
    GIso (F.ann s d) (F.shift d) where
  e := LinearEquiv.ofTop (LinearMap.ker (LinearMap.lsmul R F.M s))
    (by rw [eq_top_iff]; intro x _; exact h x)
  map_gr m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, h x⟩, hx, rfl⟩
def isoQuot (F : GMod B R k) (s : R) (h : ∀ x : F.M, s • x = 0) : GIso F (F.quot s) where
  e := (Submodule.quotEquivOfEqBot (LinearMap.range (LinearMap.lsmul R F.M s))
    (by rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; exact h x)).symm
  map_gr m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
end Gen
section Graded
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
theorem nzd_on_quo {𝔮 : Ideal R} (hp : 𝔮.IsPrime) {σ : R} (hn : σ ∉ 𝔮)
    (x : ((GMod.self 𝒜).quo 𝔮).M) (h : σ • x = 0) : x = 0 := by
  have hx : ∀ x : R ⧸ (𝔮 : Submodule R R), σ • x = 0 → x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact fun h => (hp.mem_or_mem h).resolve_left hn
  exact hx x h
theorem comp_of_mul {𝔮 : Ideal R} (hp : 𝔮.IsPrime) (hh : 𝔮.IsHomogeneous 𝒜) {d : Deg k} {σ : R}
    (hσ : σ ∈ 𝒜 d) (hn : σ ∉ 𝔮) (m : Deg k) (r a : R) (ha : a ∈ 𝒜 m) (h : σ * r - a ∈ 𝔮) :
    r - (DirectSum.decompose 𝒜 r (m - d) : R) ∈ 𝔮 := by
  classical
  have key : ∀ j, j ≠ m - d → (DirectSum.decompose 𝒜 r j : R) ∈ 𝔮 := by
    intro j hj
    have h1 := hh (d + j) h
    have hne : m ≠ d + j := by
      intro hc
      apply hj
      rw [hc]
      abel
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hσ, DirectSum.decompose_of_mem_ne 𝒜 ha hne,
      sub_zero] at h1
    exact (hp.mem_or_mem h1).resolve_left hn
  rw [← DirectSum.sum_support_decompose 𝒜 (r - (DirectSum.decompose 𝒜 r (m - d) : R))]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, DirectSum.decompose_coe]
  by_cases hj : j = m - d
  · subst hj
    rw [DirectSum.of_eq_same, sub_self]
    exact 𝔮.zero_mem
  · rw [DirectSum.of_eq_of_ne _ _ _ hj, Submodule.coe_zero, sub_zero]
    exact key j hj
def sesMul {𝔮 : Ideal R} (hp : 𝔮.IsPrime) (hh : 𝔮.IsHomogeneous 𝒜) {d : Deg k} {σ : R}
    (hσ : σ ∈ 𝒜 d) (hn : σ ∉ 𝔮) :
    SES (((GMod.self 𝒜).quo 𝔮).shift d) ((GMod.self 𝒜).quo 𝔮) (((GMod.self 𝒜).quo 𝔮).quot σ) where
  f := LinearMap.lsmul R ((GMod.self 𝒜).quo 𝔮).M σ
  g := (LinearMap.range (LinearMap.lsmul R ((GMod.self 𝒜).quo 𝔮).M σ)).mkQ
  inj := (injective_iff_map_eq_zero _).mpr fun x hx => nzd_on_quo 𝒜 hp hn x hx
  surj := Submodule.mkQ_surjective _
  exact := LinearMap.exact_map_mkQ_range _
  f_gr m := by
    ext x
    constructor
    · rintro ⟨r', hr, rfl⟩
      obtain ⟨r, rfl⟩ : ∃ r : R, r = r' := ⟨r', rfl⟩
      have hr' : r ∈ 𝒜 (m - d) := hr
      refine ⟨(σ * r : R), ?_, rfl⟩
      have := SetLike.mul_mem_graded (A := 𝒜) hσ hr'
      rwa [add_sub_cancel] at this
    · rintro ⟨a', ha', hax⟩
      obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, rfl⟩ : ∃ a : R, a = a' := ⟨a', rfl⟩
      obtain ⟨r, rfl⟩ : ∃ r : R, r = r' := ⟨r', rfl⟩
      have ha : a ∈ 𝒜 m := ha'
      refine ⟨(DirectSum.decompose 𝒜 r (m - d) : R), SetLike.coe_mem _, ?_⟩
      have h1 : σ * r - a ∈ 𝔮 := by
        have h2 : Submodule.Quotient.mk (p := (𝔮 : Submodule R R)) a
            = Submodule.Quotient.mk (p := (𝔮 : Submodule R R)) (σ * r) := hax
        exact (Submodule.Quotient.eq _).mp h2.symm
      exact ((Submodule.Quotient.eq (𝔮 : Submodule R R)).mpr
        (comp_of_mul 𝒜 hp hh hσ hn m r a ha h1)).symm
  g_gr m := rfl
end Graded
section Main
end Main
end E4
end Formalism.MainNotions.V.Pf.V2.Calc


