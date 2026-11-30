-- Prove2me | solution 1 for GlobalTheory.MatrixLatticeIndex.card_lattice_quot_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:11:02.261811+00:00
-- url     : https://prove2.me/submissions/771e5a32-ea9c-4327-8cd0-e27a5990d5d6

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_2c.hex_b8.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormEqRelIndexMul
import Definitions.hex_6a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLatticeQuotIdeal
import Theorems.hex_65.hex_f5.Thm_GlobalTheory_MatrixLatticeIndex_card_matIn
import Theorems.hex_2d.hex_ca.Thm_GlobalTheory_MatrixLatticeIndex_relIndex_smul
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_MatrixLatticeIndex_coefLat_eq
import Theorems.hex_a1.hex_2b.Thm_GlobalTheory_NormSum_MovedLattice_ext_ne_zero
import Theorems.hex_64.hex_30.Thm_GlobalTheory_NormSum_MovedLattice_inverseHalfDifferent_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
open GlobalTheory.NormSum.MovedLattice GlobalTheory.MatrixLatticeIndex
namespace GlobalTheory.MatrixLatticeIndex
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (a d : ℕ) (q : Ideal (𝓞 D.host.E)), cc ≠ ⊥ → q ≠ ⊥ → Nat.card (lat0 D cc a d ⧸ (latQ D cc a d q).addSubgroupOf (lat0 D cc a d)) = Ideal.absNorm q ^ (a * d) := by
  intro D cc a d q hcc hq
  rw [card_matIn, coefLat_eq, relIndex_smul _ (mul_ne_zero (ext_ne_zero D hcc) (inverseHalfDifferent_ne_zero D)) q hq]
end GlobalTheory.MatrixLatticeIndex
