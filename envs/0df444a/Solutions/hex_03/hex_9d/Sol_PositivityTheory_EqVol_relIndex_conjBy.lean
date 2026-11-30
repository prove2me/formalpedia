-- Prove2me | solution 1 for PositivityTheory.EqVol.relIndex_conjBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:04.284078+00:00
-- url     : https://prove2.me/submissions/ac047b4f-708c-44d0-8b72-e105a17ac9f5

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
namespace PositivityTheory.EqVol
theorem _root_.solution (g : G) (A B : Subgroup G) : (conjBy g A).relIndex (conjBy g B) = A.relIndex B :=
  Subgroup.relIndex_map_map_of_injective A B (MulAut.conj g).injective
end PositivityTheory.EqVol
