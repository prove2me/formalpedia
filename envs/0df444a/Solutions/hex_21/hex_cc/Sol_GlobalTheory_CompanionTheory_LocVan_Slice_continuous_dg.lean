-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Slice.continuous_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:20:19.554936+00:00
-- url     : https://prove2.me/submissions/5184675d-b06c-4456-a858-e098b6dad088

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice
namespace GlobalTheory.CompanionTheory.LocVan.Slice
theorem _root_.solution {n : ℕ} : Continuous (dg (n := n)) :=
  continuous_id.matrix_diag.matrix_diagonal
end GlobalTheory.CompanionTheory.LocVan.Slice
