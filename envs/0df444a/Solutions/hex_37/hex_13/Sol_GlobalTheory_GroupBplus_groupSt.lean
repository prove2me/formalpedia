-- Prove2me | solution 1 for GlobalTheory.GroupBplus.groupSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:30:24.013561+00:00
-- url     : https://prove2.me/submissions/3d4a7f21-4ad7-45ee-b51a-c37c3de0316f

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagationStatement
import Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBaseStatement
import Definitions.hex_f0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniquenessStatement
import Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfHyp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_T_cm_abelian_type_propagation
import Theorems.hex_66.hex_be.Thm_GlobalTheory_T_p_divisible_extension_normal_base
import Theorems.hex_60.hex_ad.Thm_GlobalTheory_T_p_divisible_extension_uniqueness
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.GroupBplus
namespace GlobalTheory.GroupBplus
theorem _root_.solution : GlobalTheory.Published.RaynaudExtension → GlobalTheory.Published.GrothendieckOrthogonality → GlobalTheory.Published.DualAbelianScheme →
    GlobalTheory.Published.CubeTheorem → GroupSt := by
  intro hR _ hD hC E _ _ _ H Dw p _ X Z _ _ g tZ hX hgen t m
  obtain ⟨t₀, ⟨m₀⟩, ht₀⟩ := hgen
  obtain ⟨GG₀, act₀, pol₀, θ₀, ε₀, τ₀, hP₀⟩ := GlobalTheory.T.cm_abelian_type_propagation E H Dw p (Kbar X) t₀ ht₀
  choose GG act pol θ ε τ hU using fun U =>
    GlobalTheory.T.p_divisible_extension_normal_base hR hD hC E H Dw p X Z g tZ hX t₀ m₀ ht₀ GG₀ act₀ pol₀ θ₀ ε₀ τ₀ hP₀ U (t U) (m U)
  exact ⟨GG, act, pol, θ, ε, τ, fun U => (hU U).1, fun U U' h =>
    GlobalTheory.T.p_divisible_extension_uniqueness E H Dw p X Z g tZ hX t₀ m₀ ht₀ GG₀ act₀ pol₀ θ₀ ε₀ τ₀ hP₀ U U' h (t U) (m U) (t U') (m U')
      _ _ _ _ _ _ _ _ _ _ _ _ (hU U).1 (hU U).2 (hU U').1 (hU U').2⟩
end GlobalTheory.GroupBplus
