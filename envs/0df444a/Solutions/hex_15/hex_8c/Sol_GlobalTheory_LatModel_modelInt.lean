-- Prove2me | solution 1 for GlobalTheory.LatModel.modelInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:58:02.551512+00:00
-- url     : https://prove2.me/submissions/70a07d38-b47d-4a69-b486-0d1ec474ca63

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_72.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldLatticeBaseConditionStatement
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldLatticePrimeConditionStatement
import Definitions.hex_13.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelOfAlgebraicModel
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_34.hex_3b.Thm_GlobalTheory_T_cm_field_lattice_base_condition
import Theorems.hex_d3.hex_99.Thm_GlobalTheory_T_cm_field_lattice_prime_condition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatModel
namespace GlobalTheory.LatModel
theorem _root_.solution : GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.SerreTateGoodReductionSt → GlobalTheory.Published.AbelianDeRham →
    GlobalTheory.Published.AbelianDualCrystal → GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex.PolarisationModule → GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations.Statement → ModelAlg → ModelInt := by
  intro hPC hST hDR hDC hPM h31 _
  intro E _ _ _ _ I _ d φ _ hd _ _ _ 𝔣 Λ h𝔣 hΛ l _ Q hQ hQl y hy _ lam Ω hΩ
  exact GlobalTheory.T.cm_field_lattice_prime_condition hPC hDR hDC hPM h31 E I d φ hd 𝔣 Λ h𝔣 hΛ l Q hQ hQl y hy lam Ω hΩ
    (GlobalTheory.T.cm_field_lattice_base_condition hPC hST hDR hDC hPM E I d φ hd 𝔣 Λ h𝔣 hΛ l Q hQ hQl y hy lam Ω hΩ)
end GlobalTheory.LatModel
