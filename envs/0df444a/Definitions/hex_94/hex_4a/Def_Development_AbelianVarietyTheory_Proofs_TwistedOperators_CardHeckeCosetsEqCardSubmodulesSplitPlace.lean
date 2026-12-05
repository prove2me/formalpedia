-- Prove2me | Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardHeckeCosetsEqCardSubmodulesSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardHeckeCosetsEqCardSubmodulesSplitPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T22:56:44.112638+00:00
-- url     : https://prove2.me/theorems/944a5c91-53a2-540a-84b4-80ccb5d23bbe
-- title:
--   Card Hecke Cosets Eq Card Submodules Split Place
-- statement:
--   Definitions and structural lemmas for Card Hecke Cosets Eq Card Submodules Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardHeckeCosetsEqCardSubmodulesSplitPlace.lean

import Mathlib
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_53.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinomStatement
import Definitions.hex_cc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardStableLatticeSubgroupsEqGaussianBinomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
namespace GlobalTheory.HeckeCosetCount
end GlobalTheory.HeckeCosetCount


