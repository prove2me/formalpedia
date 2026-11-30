-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagDual.dual_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:26.945705+00:00
-- url     : https://prove2.me/submissions/4a49b923-a22f-42da-9d6a-18a9121733b0

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrame
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagDual_form_eq_sum
import Theorems.hex_eb.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagDual_exists_coeffs
import Theorems.hex_bb.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagDual_exists_basis
import Theorems.hex_85.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagDual_coord_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagDual
variable {O Ω : Type*} [CommRing O] [Field Ω] [Algebra O Ω]
variable {V V₁ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagDual
theorem _root_.solution (R : Subalgebra O Ω) (L : AddSubgroup V) (L₁ : AddSubgroup V₁)
    (hst : ∀ a ∈ R, ∀ v ∈ L, a • v ∈ L) (w : Module.Basis (Fin N) Ω V) (m : Fin N → Ω)
    (hm : ∀ i, m i ≠ 0)
    (hg : ∀ i s, (∃ v ∈ L, (∀ j, i < j → w.repr v j = 0) ∧ w.repr v i = s) ↔ ∃ a ∈ R, s = a * m i)
    (β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω) (hβ : Function.Surjective β.flip)
    (hL₁ : ∀ u, u ∈ L₁ ↔ ∀ v ∈ L, β v u ∈ R) (w₁ : Module.Basis (Fin N) Ω V₁)
    (hw : ∀ i j, β (w i) (w₁ j) = if i = j.rev then 1 else 0) (j : Fin N) (s : Ω) :
    (∃ u ∈ L₁, (∀ l, j < l → w₁.repr u l = 0) ∧ w₁.repr u j = s) ↔
      ∃ a ∈ R, s = a * (m j.rev)⁻¹ := by
  have hcoord : ∀ u l, w₁.repr u l = β (w l.rev) u := by
    intro u l
    rw [form_eq_sum w₁ (β (w l.rev)) u]
    simp [hw, Fin.rev_inj]
  have hex : ∀ i, ∃ v, v ∈ L ∧ (∀ l, i < l → w.repr v l = 0) ∧ w.repr v i = m i := by
    intro i
    obtain ⟨v, hv, h1, h2⟩ := (hg i (m i)).2 ⟨1, one_mem _, by simp⟩
    exact ⟨v, hv, h1, h2⟩
  choose e heL hez hed using hex
  obtain ⟨e', he'⟩ := exists_basis w m hm e hez hed
  have hez' : ∀ i l, i < l → w.repr (e' i) l = 0 := fun i l h => by rw [he']; exact hez i l h
  have hed' : ∀ i, w.repr (e' i) i = m i := fun i => by rw [he']; exact hed i
  set r := j.rev with hr
  obtain ⟨hlow, htop⟩ := coord_w w e' m hm hez' hed' r
  constructor
  · rintro ⟨u, hu, hz, rfl⟩
    refine ⟨m r * w₁.repr u j, ?_, ?_⟩
    · have hmem := (hL₁ u).1 hu _ (heL r)
      have hsum : β (e r) u = m r * w₁.repr u j := by
        have h0 : β (e r) u = ∑ l, w.repr (e r) l * β (w l) u :=
          form_eq_sum w (β.flip u) (e r)
        rw [h0, Finset.sum_eq_single r]
        · rw [hed, hcoord u j]
        · intro l _ hlr
          rcases lt_or_gt_of_ne hlr with h | h
          · have hl : j < l.rev := by
              rw [hr] at h
              have := Fin.rev_lt_rev.2 h
              simpa using this
            have h2 := hcoord u l.rev
            rw [Fin.rev_rev] at h2
            rw [← h2, hz _ hl, mul_zero]
          · simp [hez r l h]
        · simp
      rwa [hsum] at hmem
    · field_simp [hm r]
  · rintro ⟨a, haR, rfl⟩
    obtain ⟨u, hu⟩ := hβ (a • e'.coord r)
    have hβu : ∀ v, β v u = a * e'.repr v r := fun v => by
      have := LinearMap.congr_fun hu v
      simpa using this
    refine ⟨u, (hL₁ u).2 fun v hv => ?_, fun l hl => ?_, ?_⟩
    · obtain ⟨c, hcR, hc⟩ := exists_coeffs R L hst w m hg e heL hez hed N v hv
        (fun l hl => by have := l.isLt; omega)
      have hcoef : e'.repr v r = c r := by
        have : v = ∑ i, c i • e' i := by simpa [he'] using hc
        rw [this]
        simp [map_sum, Finsupp.finset_sum_apply, Finsupp.single_apply]
      rw [hβu, hcoef]
      exact mul_mem haR (hcR r)
    · rw [hcoord, hβu, hlow _ (by simpa [hr] using Fin.rev_lt_rev.2 hl), mul_zero]
    · rw [hcoord, hβu, ← hr, htop]
end GlobalTheory.CompanionTheory.Ar.Num.FlagDual
