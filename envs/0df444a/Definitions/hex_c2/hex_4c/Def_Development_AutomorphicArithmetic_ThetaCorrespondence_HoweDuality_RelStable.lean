-- Prove2me | Definitions.hex_c2.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RelStable
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RelStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:53.777837+00:00
-- url     : https://prove2.me/theorems/c24c805c-ed91-51f6-afd8-f621bda8347c
-- title:
--   Rel Stable
-- statement:
--   Definitions and structural lemmas for Rel Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/RelStable.lean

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


