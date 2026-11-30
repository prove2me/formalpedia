-- Prove2me | solution 1 for GlobalTheory.EtC.AwayCont.kill_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:18:23.260734+00:00
-- url     : https://prove2.me/submissions/a1b07b0a-1f61-42cc-bcf3-06cdded70baa

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyClassDiesOnLocalizationAway
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AwayCont
namespace GlobalTheory.EtC.AwayCont
theorem _root_.solution : B1 → ∀ (q : ℕ) (A : Type) [CommRing A] (M : Submonoid A) (n i : ℤ), IsUnit (q : A) →
    ∀ m ∈ M, ∀ y : Ht q (sp (Localization.Away m)) n i, ∀ φ : Localization.Away m →+* Localization M,
    φ.comp (algebraMap A _) = algebraMap A _ → pull _ (spMap φ) _ _ y = 0 →
    ∃ m' ∈ M, ∀ ψ : Localization.Away m →+* Localization.Away (m * m'),
      ψ.comp (algebraMap A _) = algebraMap A _ → pull _ (spMap ψ) _ _ y = 0 := by
  intro hB q A _ M n i hq m hm y φ hφ hy
  let a : Idx M := ⟨m, hm⟩
  have hq' : IsUnit ((q : ℕ) : (diag M).obj a) := by
    have h0 : IsUnit ((q : ℕ) : Localization.Away m) := by
      simpa using hq.map (algebraMap A (Localization.Away m))
    exact h0
  have hφ' : ((cocone M).ι.app a).hom = φ := by
    show toLoc M a = φ
    exact ext_away (by rw [hφ]; exact toLoc_comp M a)
  have hy' : pull _ (spMap ((cocone M).ι.app a).hom) _ _ y = 0 := by
    rw [hφ']; exact hy
  obtain ⟨⟨k1, hk1⟩, f, hk⟩ := (hB q (diag M) (cocone M) (isColimit M) n i).2 a y hq' hy'
  obtain ⟨t, ht, hkt⟩ := f.le
  change k1 = m * t at hkt
  subst hkt
  refine ⟨t, ht, fun ψ hψ => ?_⟩
  have hψ' : ((diag M).map f).hom = ψ := by
    show trans M f.le = ψ
    exact ext_away (by rw [hψ]; exact trans_comp M f.le)
  rw [← hψ']
  exact hk
end GlobalTheory.EtC.AwayCont
