-- Prove2me | Definitions.hex_1b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormsArcCompare
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormsArcCompare
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T22:13:28.551552+00:00
-- url     : https://prove2.me/theorems/1bc6c54f-06f2-5da1-a927-530ced7ff64b
-- title:
--   Admissible Forms Arc Compare
-- statement:
--   Definitions and structural lemmas for Admissible Forms Arc Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormsArcCompare.lean

import Mathlib
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsPullCubicalId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
noncomputable section
namespace GlobalTheory.ArcSubst
open GlobalTheory.ArcBaseChange GlobalTheory.ObjRebase
end GlobalTheory.ArcSubst


