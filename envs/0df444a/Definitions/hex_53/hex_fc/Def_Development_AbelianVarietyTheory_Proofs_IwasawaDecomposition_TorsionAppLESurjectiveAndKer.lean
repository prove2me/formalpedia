-- Prove2me | Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionAppLESurjectiveAndKer
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionAppLESurjectiveAndKer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:59:06.467024+00:00
-- url     : https://prove2.me/theorems/53fcd4ff-66f3-5b0e-89e7-ea0568e21047
-- title:
--   Torsion App LESurjective And Ker
-- statement:
--   Definitions and structural lemmas for Torsion App LESurjective And Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionAppLESurjectiveAndKer.lean

import Mathlib
import Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCommMonObjTors
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.MuConst GlobalTheory.HTSheaf GlobalTheory.LieVB
open GlobalTheory.Conormal
namespace GlobalTheory.TorsionChart
end GlobalTheory.TorsionChart


