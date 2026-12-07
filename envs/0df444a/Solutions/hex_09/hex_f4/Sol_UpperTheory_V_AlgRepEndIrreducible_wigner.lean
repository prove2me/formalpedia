-- Prove2me | solution 1 for UpperTheory.V.AlgRepEndIrreducible.wigner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:58.954676+00:00
-- url     : https://prove2.me/submissions/6776fc48-38ff-4ebb-9911-b9a7d2e198e8

import Definitions.hex_91.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_MsetSep
import Definitions.hex_dc.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_QdetIntertw
import Definitions.hex_f2.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_ActOpApply
import Definitions.hex_7f.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlphaReal
import Definitions.hex_d7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AltFlip
import Definitions.hex_dc.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_InfAbs
import Definitions.hex_a4.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TensDer
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_20.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_Wigner
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_96.hex_b7.Thm_UpperTheory_Reformulated_B_MultisetSeparation_msetSep
import Theorems.hex_2e.hex_59.Thm_UpperTheory_V_AlgRepEndIrreducible_alphaReal
import Theorems.hex_4f.hex_ea.Thm_UpperTheory_V_AlgRepEndIrreducible_homot
import Theorems.hex_91.hex_f2.Thm_UpperTheory_V_AlgRepEndIrreducible_infAbs
import Theorems.hex_41.hex_b1.Thm_UpperTheory_V_AlgRepEndIrreducible_lieA_commute
import Theorems.hex_2b.hex_9f.Thm_UpperTheory_V_AlgRepEndIrreducible_msetSep
import Theorems.hex_5f.hex_e5.Thm_UpperTheory_V_AlgRepEndIrreducible_tensA
import Theorems.hex_e4.hex_75.Thm_UpperTheory_V_AlgRepEndIrreducible_tensB
import Theorems.hex_5c.hex_13.Thm_UpperTheory_V_AlgRepEndIrreducible_tensDer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
namespace UpperTheory.V.AlgRepEndIrreducible
theorem _root_.solution : GlobalTheory.Published.WignerVanishingGL := by
  intro E _ _ _ a π Ξ m m' hm hm' hne
  obtain ⟨τ, hτ⟩ := Function.ne_iff.1 hne
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ((m τ).map (u + ·)).prod ≠ ((m' τ).map (u + ·)).prod := by
    by_contra h
    exact hτ (msetSep _ _ fun u => not_not.1 fun h' => h ⟨u, h'⟩)
  obtain ⟨a1, a2, a3⟩ := tensA E a π Ξ
  obtain ⟨b1, b2, b3⟩ := tensB E a π Ξ
  obtain ⟨α, hα⟩ := alphaReal E a _ (tensorK π Ξ) (lieA π Ξ) (lieB π Ξ) a1 b1 (lieA_commute π Ξ) a2 b2 τ _ _ _
    (a3 τ _ (hm τ) u) (b3 τ _ (hm' τ) u) hu
  exact homot E a _ (tensorK π Ξ) (tensorLie π Ξ) α hα (infAbs E a _ _ _ (tensDer E a π Ξ))
end UpperTheory.V.AlgRepEndIrreducible
