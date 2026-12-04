-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbExist.isClosed_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:08.395078+00:00
-- url     : https://prove2.me/submissions/cd79882f-9ba0-41cc-a3cd-3dbb2133b253

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_07.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestAlg
import Definitions.hex_d9.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbscissaConvergenceIdentity
import Definitions.hex_fc.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinedBlockFormula
import Definitions.hex_08.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousThetaKernelComponents
import Definitions.hex_f8.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IpSmulRight
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulInvSub
import Definitions.hex_27.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIpFst
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbExist
variable {D : D7} {a n r t : ℕ}
namespace GlobalTheory.CompanionTheory.OrbExist
theorem _root_.solution (e : AE D) :
    IsClosed {z : Mx D a r × Mx D a t | e • z.1 = z.1 ∧ e • z.2 = z.2} := by
  have := isTopologicalRing_tens (F := D.host.F) (E := D.host.E) (R := AF D.host.F)
  obtain ⟨-, -, -, h1, -⟩ := GlobalTheory.CompanionTheory.ColumnSplitting.top_mx (D := D) a r
  obtain ⟨-, -, -, h2, -⟩ := GlobalTheory.CompanionTheory.ColumnSplitting.top_mx (D := D) a t
  have c1 : Continuous fun x : Mx D a r => e • x := continuous_const_smul e
  have c2 : Continuous fun x : Mx D a t => e • x := continuous_const_smul e
  exact (isClosed_eq (c1.comp continuous_fst) continuous_fst).inter (isClosed_eq (c2.comp continuous_snd) continuous_snd)
end GlobalTheory.CompanionTheory.OrbExist
