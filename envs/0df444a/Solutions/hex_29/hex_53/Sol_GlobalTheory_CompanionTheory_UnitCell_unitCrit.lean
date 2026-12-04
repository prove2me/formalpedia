-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitCell.unitCrit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:05.149276+00:00
-- url     : https://prove2.me/submissions/0e55c66e-e6f6-418c-b060-38628c54a392

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_90.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianFields
import Theorems.hex_8a.hex_16.Thm_GlobalTheory_CompanionTheory_UnitCell_crit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU PositivityTheory.Rg.Rsw.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitCell
namespace GlobalTheory.CompanionTheory.UnitCell
theorem _root_.solution : PositivityTheory.Rg.Rsw.L.IdemEx → PositivityTheory.Rg.Rsw.Cell.UnitCrit := fun _ D S e he =>
  crit S e he.1 (by convert he.2 using 4)
end GlobalTheory.CompanionTheory.UnitCell
