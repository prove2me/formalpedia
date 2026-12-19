-- Prove2me | Definitions.hex_18.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_MuHeckeE
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_InertiaPartMaps_MuHeckeE
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T17:07:07.695472+00:00
-- url     : https://prove2.me/theorems/183920e3-0431-5689-915c-1b51866961b1
-- title:
--   Mu Hecke E
-- statement:
--   Definitions and structural lemmas for Mu Hecke E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/InertiaPartMaps/MuHeckeE.lean

import Definitions.hex_64.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_EigBoxE
import Definitions.hex_c5.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_FieldNontrivial
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_d7.hex_fa.Thm_UpperTheory_Reformulated_B_Ra9_exists_semi
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial TensorProduct UpperTheory.V.Hi UpperTheory.V.J UpperTheory.V.Z.J.D
namespace UpperTheory.V.Z.Desc.V0
section Lin
end Lin
section Frame
end Frame
section Main
variable {O A B K : Type} [CommRing O] [CommRing A] [CommRing B] [Field K] [Algebra O A] [Algebra O B] [Algebra O K]
  (lam : A →ₐ[O] B) (M : Type) [AddCommGroup M] [Module B M] [Module A M] (hs : ∀ (a : A) (m : M), a • m = lam a • m)
  (y : B →ₐ[O] K) (hann : ∀ b : B, (∀ m : M, b • m = 0) → y b = 0)
end Main
section Hecke
end Hecke
end UpperTheory.V.Z.Desc.V0
open UpperTheory.V.Z.Desc.V0


