-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.exists_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:40.803131+00:00
-- url     : https://prove2.me/submissions/df6990e0-7b31-4c5b-ab67-f1bba73612f3

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_ed.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_exists_kill
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution {S : Type} [CommRing S] (q : Ideal S) [hq : q.IsPrime] (g₀ : S) (hg₀ : g₀ ∉ q)
    (ι : Localization.Away g₀ →+* Localization.AtPrime q)
    (hι : ι.comp (algebraMap S _) = algebraMap S _) (Z : Finset (Localization.Away g₀))
    (hZ : ∀ b ∈ Z, ι b = 0) (d : Localization.Away g₀) (hd : IsUnit (ι d)) :
    ∃ (g : S) (ρ : Localization.Away g₀ →+* Localization.Away g), g ∉ q ∧
      ρ.comp (algebraMap S _) = algebraMap S _ ∧ (∀ b ∈ Z, ρ b = 0) ∧ IsUnit (ρ d) := by
  classical
  have hk : ∃ s, s ∉ q ∧ ∀ b ∈ Z, algebraMap S (Localization.Away g₀) s * b = 0 := by
    induction Z using Finset.induction_on with
    | empty => exact ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simp⟩
    | insert b Z _ ih =>
      obtain ⟨s, hs, h⟩ := ih fun c hc => hZ c (Finset.mem_insert_of_mem hc)
      obtain ⟨s', hs', h'⟩ := exists_kill q g₀ ι hι b (hZ b (Finset.mem_insert_self _ _))
      refine ⟨s * s', fun hm => (hq.mem_or_mem hm).elim hs hs', fun c hc => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [map_mul, mul_comm (algebraMap S _ s), _root_.mul_assoc, mul_comm (algebraMap S _ s),
          ← _root_.mul_assoc, h', zero_mul]
      · rw [map_mul, mul_comm (algebraMap S _ s), _root_.mul_assoc, h c hc, mul_zero]
  obtain ⟨s, hs, hsZ⟩ := hk
  obtain ⟨⟨t, m⟩, ht⟩ := IsLocalization.surj (Submonoid.powers g₀) d
  have hιm : ∀ a : S, ι (algebraMap S _ a) = algebraMap S (Localization.AtPrime q) a := fun a =>
    RingHom.congr_fun hι a
  have hm : (m : S) ∉ q := by
    obtain ⟨k, hk⟩ := m.2
    intro hmem
    rw [← hk] at hmem
    exact hg₀ (hq.mem_of_pow_mem k hmem)
  have htq : t ∉ q := by
    have h1 : IsUnit (algebraMap S (Localization.AtPrime q) t) := by
      rw [← hιm, ← ht, map_mul, hιm]
      exact hd.mul ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q _).2 hm)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q t).1 h1
  let g := g₀ * s * t
  have hg : g ∉ q := fun hmem =>
    (hq.mem_or_mem hmem).elim (fun h => (hq.mem_or_mem h).elim hg₀ hs) htq
  have hgu : IsUnit (algebraMap S (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have hgm : algebraMap S (Localization.Away g) g =
      algebraMap S _ g₀ * algebraMap S _ s * algebraMap S _ t := by
    simp only [g, map_mul]
  rw [hgm] at hgu
  have ht' : IsUnit (algebraMap S (Localization.Away g) t) := isUnit_of_mul_isUnit_right hgu
  have hgs := isUnit_of_mul_isUnit_left hgu
  have hg₀' : IsUnit (algebraMap S (Localization.Away g) g₀) := isUnit_of_mul_isUnit_left hgs
  have hs' : IsUnit (algebraMap S (Localization.Away g) s) := isUnit_of_mul_isUnit_right hgs
  let ρ : Localization.Away g₀ →+* Localization.Away g := IsLocalization.Away.lift g₀ hg₀'
  have hρ : ρ.comp (algebraMap S _) = algebraMap S _ := IsLocalization.Away.lift_comp g₀ hg₀'
  have hρa : ∀ a : S, ρ (algebraMap S _ a) = algebraMap S (Localization.Away g) a := fun a =>
    RingHom.congr_fun hρ a
  refine ⟨g, ρ, hg, hρ, fun b hb => ?_, ?_⟩
  · have := congrArg ρ (hsZ b hb)
    rw [map_mul, map_zero, hρa] at this
    exact (hs'.mul_right_eq_zero).1 this
  · have h1 : IsUnit (ρ d * ρ (algebraMap S _ (m : S))) := by
      rw [← map_mul, ht, hρa]
      exact ht'
    exact isUnit_of_mul_isUnit_left h1
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
