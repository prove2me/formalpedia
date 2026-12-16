-- Prove2me | Definitions.hex_ac.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_HoweDualityUnramifiedAllPlaces
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_HoweDualityUnramifiedAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:11:30.386972+00:00
-- url     : https://prove2.me/theorems/ace06c68-271a-5f5e-a65c-63885e096d21
-- title:
--   Howe Duality Unramified All Places
-- statement:
--   Definitions and structural lemmas for Howe Duality Unramified All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/HoweDualityUnramifiedAllPlaces.lean

import Mathlib
import Definitions.hex_6c.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_Imports
import Definitions.hex_c2.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RelStable
import Definitions.hex_e6.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadSph
import Definitions.hex_13.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadIrr
import Definitions.hex_9e.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerV
import Definitions.hex_3e.hex_14.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerVp
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsIntertwining
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianKernel
import Definitions.hex_2e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitaryStatement
import Definitions.hex_87.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsRealFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
namespace UpperTheory.Lit.HoweDuality
open GlobalTheory.HoweGlobalPair
end UpperTheory.Lit.HoweDuality
end


