-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewMod.skewPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:18:32.814486+00:00
-- url     : https://prove2.me/submissions/fcbbee5d-75f8-406b-b6b2-cd17155c30fb

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarSkewMatricesConjScaling
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_BadShare_Basic_adj_adj
import Theorems.hex_d1.hex_5c.Thm_GlobalTheory_HalfDecomp_adj_adj
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_SplitOnto_adj_adj
import Theorems.hex_1c.hex_75.Thm_GlobalTheory_SplitOnto_adj_smul
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_TowerForm_adj_adj
import Theorems.hex_8e.hex_c8.Thm_GlobalTheory_UnitarySplit_adj_adj
import Theorems.hex_55.hex_ae.Thm_GlobalTheory_UnitarySplit_adj_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.cA_half



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewMod
open GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.CgMod
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.SkewMod
theorem _root_.solution (x : Mx D n n) : skewPart D n x ∈ skewA D n := by
  rw [mem_skewA, skewPart, adj_smul, cA_half, adj_sub, adj_adj, ← smul_neg, neg_sub]
end GlobalTheory.CompanionTheory.SkewMod
