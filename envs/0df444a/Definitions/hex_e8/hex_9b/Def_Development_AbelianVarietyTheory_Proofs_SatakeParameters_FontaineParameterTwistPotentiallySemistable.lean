-- Prove2me | Definitions.hex_e8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterTwistPotentiallySemistable
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterTwistPotentiallySemistable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:10:18.975053+00:00
-- url     : https://prove2.me/theorems/e89b6959-c240-55d6-81ad-56b90eb27ec1
-- title:
--   Fontaine Parameter Twist Potentially Semistable
-- statement:
--   Definitions and structural lemmas for Fontaine Parameter Twist Potentially Semistable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FontaineParameterTwistPotentiallySemistable.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_79.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFrobSSWdRep
import Definitions.hex_8b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PotSemistableParameterCoefficientFieldEnlargeStatement
import Definitions.hex_43.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstLetterTwistTensorEquivStatement
import Definitions.hex_2d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TensorFrobeniusSemisimplificationStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwistParamAbove
end GlobalTheory.TwistParamAbove


