-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:10:49.576652+00:00
-- url     : https://prove2.me/submissions/96e46f88-8f12-45d5-a9b3-3388b55c5c77

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Theorems.hex_90.hex_92.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_frob_0f255d79a7f2
import Theorems.hex_23.hex_a6.Thm_Formalism_FrobeniusOrbits_ConjReal_hcl_neg_one
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_16.hex_3f.Thm_Formalism_FrobeniusOrbits_hcl_neg_one
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_10.hex_85.Thm_Formalism_HC_Frame_hH_apply
import Theorems.hex_f1.hex_70.Thm_Formalism_HC_Frame_iotaInv_eq_zero_iff
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f2.hex_69.Thm_Formalism_HC_HostRaw_PsQ_psAt_prime
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (hinj : Function.Injective R.h) (p : ℕ) [hp : Fact p.Prime]
    (hpN : ¬ p ∣ H.condN) (hjq : jacobiSym (-(H.q : ℤ)) p = 1) (hjd : jacobiSym (-(H.d : ℤ)) p = 1)
    (hpm : (p : ZMod (2 ^ (R.e + 2))) = 1 ∨ (p : ZMod (2 ^ (R.e + 2))) = -1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by
  refine placesOver_ncard_of_frob H p hpN ?_
  intro P _ _ σ hσ
  obtain ⟨h1, h2, u, hu, h3⟩ := (H.der.frob p hpN P).2.2.1 σ hσ
  rw [H.flPS.psAt_prime hp.out hpN] at h1
  have hu1 : Formalism.FrobeniusOrbits.hcl R.e u = 1 := by
    rcases hpm with h | h
    · have : u = 1 := Units.ext (by rw [hu, h]; rfl)
      rw [this]; rfl
    · have : u = -1 := Units.ext (by rw [hu, h]; simp)
      rw [this]; exact Formalism.FrobeniusOrbits.hcl_neg_one
  refine Prod.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) ?_
  · rw [h1, hjq]; rfl
  · rw [h2, hjd]; rfl
  · rw [hu1, R.toFrame.hH_apply] at h3
    have h4 : R.h (R.iotaInv (H.gal σ).2) = R.h 0 := by rw [map_zero]; exact h3
    exact (R.toFrame.iotaInv_eq_zero_iff _).1 (hinj h4)
end Formalism.BasicNotions.Examples₂
