-- Prove2me | Definitions.hex_00.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartResidueTrdegEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:04:49.628163+00:00
-- url     : https://prove2.me/theorems/00f70839-6b56-5da8-bd77-dbf7563853fa
-- title:
--   Chart Residue Trdeg Eq
-- statement:
--   Definitions and structural lemmas for Chart Residue Trdeg Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartResidueTrdegEq.lean

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointEqOfFlagAt
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPtOfFlagAt
import Definitions.hex_58.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfieldStatement
import Definitions.hex_15.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraicStatement
import Definitions.hex_47.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGeneratorsStatement
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
namespace GlobalTheory.LocM.FibTrdeg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end GlobalTheory.LocM.FibTrdeg
namespace GlobalTheory.LocM.FibTrdeg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end GlobalTheory.LocM.FibTrdeg
namespace GlobalTheory.LocM.FibTrdeg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
end GlobalTheory.LocM.FibTrdeg
namespace GlobalTheory.LocM.FibTrdeg
end GlobalTheory.LocM.FibTrdeg


