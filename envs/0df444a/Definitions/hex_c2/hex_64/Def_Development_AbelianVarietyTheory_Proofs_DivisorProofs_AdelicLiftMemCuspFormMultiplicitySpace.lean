-- Prove2me | Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:30.485527+00:00
-- url     : https://prove2.me/theorems/c2641369-30bb-5530-b11f-8bfe663dd1b1
-- title:
--   Adelic Lift Mem Cusp Form Multiplicity Space
-- statement:
--   Definitions and structural lemmas for Adelic Lift Mem Cusp Form Multiplicity Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLiftMemCuspFormMultiplicitySpace.lean

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicity
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_aa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatum
import Definitions.hex_66.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelHolomorphicOverReflexFieldStatement
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweringPartKillsFockProductMinorsStatement
import Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
namespace GlobalTheory.LowRow.CuspLift
end GlobalTheory.LowRow.CuspLift
end


