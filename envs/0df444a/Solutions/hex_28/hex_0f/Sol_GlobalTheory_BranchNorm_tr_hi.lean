-- Prove2me | solution 1 for GlobalTheory.BranchNorm.tr_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:47.813895+00:00
-- url     : https://prove2.me/submissions/ded6c21c-b09d-4b71-873b-bf30510bd022

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_c6.hex_98.Thm_GlobalTheory_BranchNorm_pair_tr
import Theorems.hex_d4.hex_7c.Thm_GlobalTheory_BranchNorm_ext_pair
import Theorems.hex_c3.hex_c4.Thm_GlobalTheory_BranchNorm_pair_hi
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_02.hex_01.Thm_Formalism_L2_DIV_pairingBSymm_holds
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
open GlobalTheory.BrCompare GlobalTheory.BranchFormula
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
  {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
variable (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
include hI hS
namespace GlobalTheory.BranchNorm
theorem _root_.solution : tr K lam sg (hiV K sg) = (∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) • xiV K hI hS := by
  refine ext_pair fun z => ?_
  rw [pair_tr, map_smul, LinearMap.smul_apply, smul_eq_mul, pairBK_apply, pairBK_apply, pairingBSymm_holds,
    pairingBSymm_holds K ι _ lam]
  exact (pair_hi hI hS z.2).symm
end GlobalTheory.BranchNorm
