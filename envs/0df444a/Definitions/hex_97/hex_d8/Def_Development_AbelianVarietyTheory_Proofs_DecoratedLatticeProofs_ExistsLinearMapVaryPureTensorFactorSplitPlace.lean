-- Prove2me | Definitions.hex_97.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearMapVaryPureTensorFactorSplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:16.16657+00:00
-- url     : https://prove2.me/theorems/97d8dbb4-d8ec-5674-b9e4-b8bd5b074879
-- title:
--   Exists Linear Map Vary Pure Tensor Factor Split Place
-- statement:
--   Definitions and structural lemmas for Exists Linear Map Vary Pure Tensor Factor Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLinearMapVaryPureTensorFactorSplitPlace.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_8a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniquePureTensorRestrictedFamily
import Definitions.hex_00.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorLinearInFactorAndHeisenbergDerivReal
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepActsOnPureTensorsPlacewise
import Definitions.hex_db.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelCoordinatesBijOnAndWeilLinear
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Definitions.hex_3b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceMatrixCoordinateOnHalf
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


