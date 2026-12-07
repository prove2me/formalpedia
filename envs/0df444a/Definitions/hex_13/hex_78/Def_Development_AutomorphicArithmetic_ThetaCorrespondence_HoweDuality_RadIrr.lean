-- Prove2me | Definitions.hex_13.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadIrr
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadIrr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:03.489717+00:00
-- url     : https://prove2.me/theorems/1378faa7-d98b-5432-aaba-a39da09647f4
-- title:
--   Rad Irr
-- statement:
--   Definitions and structural lemmas for Rad Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/RadIrr.lean

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelInfAlt
import Definitions.hex_c7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianTransform
import Definitions.hex_2b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitKernel
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open UpperTheory.Lit.HoweDuality GlobalTheory.HoweGlobalPair


