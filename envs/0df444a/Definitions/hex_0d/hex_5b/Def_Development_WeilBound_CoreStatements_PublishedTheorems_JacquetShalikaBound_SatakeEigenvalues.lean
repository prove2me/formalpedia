-- Prove2me | Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:00:11.79198+00:00
-- url     : https://prove2.me/theorems/0d5b65e8-5de6-544a-9661-6b8fe46616d2
-- title:
--   Satake Eigenvalues
-- statement:
--   Definitions and structural lemmas for Satake Eigenvalues, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/SatakeEigenvalues.lean

import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_60.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymmetricFunctionAbsoluteValues
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.JacquetShalikaLocal
namespace SatakeEigenvalues
open GLnLocal Iwasawa
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
end SatakeEigenvalues
end PositivityTheory.JacquetShalikaLocal
end


