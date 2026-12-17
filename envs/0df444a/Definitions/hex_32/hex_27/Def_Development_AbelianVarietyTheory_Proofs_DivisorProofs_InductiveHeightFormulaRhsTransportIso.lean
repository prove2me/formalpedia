-- Prove2me | Definitions.hex_32.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveHeightFormulaRhsTransportIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveHeightFormulaRhsTransportIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:27.747687+00:00
-- url     : https://prove2.me/theorems/32273c2b-7878-533d-afae-b2d417663074
-- title:
--   Inductive Height Formula Rhs Transport Iso
-- statement:
--   Definitions and structural lemmas for Inductive Height Formula Rhs Transport Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductiveHeightFormulaRhsTransportIso.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntegralPullMulDegreeStatement
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithAmbientVerticalOrArithmeticVarietyStatement
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchRestrictedEqZeroOfNoComplexPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixHt
open GlobalTheory.TrueGeo.SmallSec GlobalTheory.FrameGlue.Pull GlobalTheory.MultPull GlobalTheory.Points
variable {k : Type} [CommRing k]
end GlobalTheory.MixHt


