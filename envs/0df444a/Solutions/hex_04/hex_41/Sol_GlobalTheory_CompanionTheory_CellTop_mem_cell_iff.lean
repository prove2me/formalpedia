-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.mem_cell_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:54.914605+00:00
-- url     : https://prove2.me/submissions/b7b65df0-8779-448d-8149-64a91da31d85

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Definitions.hex_fe.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNMapAdd
import Definitions.hex_e9.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnipotentBlockFamily
import Definitions.hex_e9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBUnique
import Definitions.hex_af.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSymplecticFormSqNegOne
import Definitions.hex_0b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerDiagonalOfUpperTriangularBlock
import Definitions.hex_40.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellConditionsOfSmulEq
import Definitions.hex_46.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulNBlockInr
import Definitions.hex_d5.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnTau
import Theorems.hex_d6.hex_df.Thm_GlobalTheory_CompanionTheory_CellTop_isUnit_mix_iff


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
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open GlobalTheory.CompanionTheory.MuC
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution {e : AE D} (hee : e * e = e) (g : G D p) : g ∈ cell e ↔ InCell e g :=
  isUnit_mix_iff hee (cB g)
end GlobalTheory.CompanionTheory.CellTop
