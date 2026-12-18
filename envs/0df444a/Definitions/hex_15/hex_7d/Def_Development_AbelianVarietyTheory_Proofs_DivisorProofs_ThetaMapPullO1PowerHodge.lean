-- Prove2me | Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1PowerHodge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1PowerHodge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:53:20.632097+00:00
-- url     : https://prove2.me/theorems/157de75a-7758-56d7-b6de-433605ce13b9
-- title:
--   Theta Map Pull O1 Power Hodge
-- statement:
--   Definitions and structural lemmas for Theta Map Pull O1 Power Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMapPullO1PowerHodge.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTripleFibrePrincipallyPolarisedDimensioStatement
import Definitions.hex_e8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelSemiAbelianRelDimCotangentVectorBundleStatement
import Definitions.hex_f3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationModelFiniteExtensionStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPowMultipleDegreeDescendsNormalStatement
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyFormulaNormalCoverRationalThetaConstantsStatement
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsListedFiniteGaloisExtensionStatement
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreExistsGeneratorStableStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UMin.KeyOne
end GlobalTheory.UMin.KeyOne


