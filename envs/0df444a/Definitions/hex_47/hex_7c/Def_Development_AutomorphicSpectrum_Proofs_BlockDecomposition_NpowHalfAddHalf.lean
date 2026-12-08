-- Prove2me | Definitions.hex_47.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NpowHalfAddHalf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NpowHalfAddHalf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T04:10:03.464771+00:00
-- url     : https://prove2.me/theorems/477cd337-5964-541a-bff9-f611be86a796
-- title:
--   Npow Half Add Half
-- statement:
--   Definitions and structural lemmas for Npow Half Add Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NpowHalfAddHalf.lean

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_79.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightFunctionsExist
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_9b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRhoRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.SetCell
variable {D : D7} {p : ℕ}
def hp (H : G D p → ℝ≥0) (g : G D p) : ℝ := (H g : ℝ) ^ p
end GlobalTheory.CompanionTheory.SetCell
end


