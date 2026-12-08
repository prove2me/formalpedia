-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcB.sh_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:34.031267+00:00
-- url     : https://prove2.me/submissions/7ef28c00-bc11-41cf-a893-01fbfb2f29be

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_f1.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_PcB_mat_mul__6cc775ba4caf
import Theorems.hex_b0.hex_f0.Thm_GlobalTheory_CompanionTheory_PcB_block_diagonal_mul
import Theorems.hex_f7.hex_5e.Thm_GlobalTheory_CompanionTheory_PcB_blockMatrix_upper
import Theorems.hex_a3.hex_a0.Thm_GlobalTheory_CompanionTheory_PcB_lowerUnipotent_mul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_2c.hex_60.Thm_GlobalTheory_SplitOnto_adj_add
import Theorems.hex_04.hex_72.Thm_GlobalTheory_UnitarySplit_adj_add
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_add



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.PcB
theorem _root_.solution (M : Maps D hn) (y y' : Mx D ρ p) : M.sh y * M.sh y' = M.sh (y + y') := by
  apply mat_injective
  rw [mat_mul', M.sh_mat, M.sh_mat, M.sh_mat, block_diagonal_mul, blockMatrix_upper, lowerUnipotent_mul, adj_add, neg_add]
end GlobalTheory.CompanionTheory.PcB
