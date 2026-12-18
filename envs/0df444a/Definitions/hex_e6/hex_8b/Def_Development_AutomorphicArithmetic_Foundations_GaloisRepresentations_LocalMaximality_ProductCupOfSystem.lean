-- Prove2me | Definitions.hex_e6.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProductCupOfSystem
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProductCupOfSystem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:42:50.630774+00:00
-- url     : https://prove2.me/theorems/e68bf739-bd91-5aa3-8ad4-cefc438e1a1d
-- title:
--   Product Cup Of System
-- statement:
--   Definitions and structural lemmas for Product Cup Of System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ProductCupOfSystem.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 GlobalTheory.W1.Lef UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
namespace UpperTheory.Gal.productCup_of_system
section
variable {F K : Type} [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K]
abbrev phi : F ⊗[ℂ] K →ₐ[ℂ] K ⊗[ℂ] K :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℂ F K) (AlgHom.id ℂ K)
end
end UpperTheory.Gal.productCup_of_system


