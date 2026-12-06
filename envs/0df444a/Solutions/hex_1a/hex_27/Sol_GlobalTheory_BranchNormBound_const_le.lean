-- Prove2me | solution 1 for GlobalTheory.BranchNormBound.const_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:11:05.289652+00:00
-- url     : https://prove2.me/submissions/1f046541-461c-44ef-af9e-3e6ee40ea96c

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_ef.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingMapHermitianNormLeProdBounds
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_50.hex_32.Thm_Formalism_BranchingDeterminantCap_bm_IL_of
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_c5.hex_97.Thm_Formalism_L2_DIV_BrJ_branching_interlacing_pairs
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_BrCompare_detShift_succ
import Theorems.hex_bf.hex_d2.Thm_GlobalTheory_BrCompare_interlace_iff
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_BrCompare_sameShift_iff
import Theorems.hex_61.hex_22.Thm_GlobalTheory_BrCompare_shifted_branching_list_character
import Theorems.hex_63.hex_74.Thm_GlobalTheory_BranchFormula_brOne_xi
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_BranchFormula_fockF_eq
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_BranchFormula_fockF_self_ne
import Theorems.hex_65.hex_31.Thm_GlobalTheory_BranchFormula_normFock_smul
import Theorems.hex_2b.hex_bc.Thm_GlobalTheory_BranchFormula_onePlace
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_BranchNorm_kapBr_map
import Theorems.hex_b8.hex_c0.Thm_GlobalTheory_BranchNorm_kapBr_pos
import Theorems.hex_16.hex_b6.Thm_GlobalTheory_Branching_AddColumn_colAddGen_rename_castSucc
import Theorems.hex_10.hex_54.Thm_GlobalTheory_Branching_AddColumn_colAddGen_rename_last
import Theorems.hex_43.hex_29.Thm_GlobalTheory_Branching_AddColumn_weight_mapDomain
import Theorems.hex_b6.hex_0d.Thm_GlobalTheory_Proof_TensorMapDescent_xiBr_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
open GlobalTheory.Branching.AddColumn
end One
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
end One
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
end One
end GlobalTheory.BranchNorm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.BranchNormBound
open GlobalTheory.BranchFormula GlobalTheory.BranchNorm GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
theorem solution {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n} (hI : Interlace rfl lam sg) (hS : SameShift lam sg) :
    ((cBr rfl lam sg : ℤ) : ℝ) ^ 2 * kapBr ℝ rfl lam sg ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd rfl lam sg ^ 2 := by
  have hx : xiBr ℂ rfl lam sg ∈ delSq ℂ (n + 1) lam := nablaSq_eq_delSq ℂ lam ▸ xi_mem hI hS
  have h := (onePlace Formalism.L2.DIV.BrJ.branching_interlacing_pairs (n + 1) n rfl lam sg hI hS).2.2.2.2.2 _ hx
  have hk : normFock lam (xiBr ℂ rfl lam sg) (xiBr ℂ rfl lam sg) = kapBr ℂ rfl lam sg := by
    rw [kapBr, normFock, fockF_eq, fockF_eq, GlobalTheory.Proof.TensorMapDescent.xiBr_map, Formalism.L2.DIV.map_extremal]
  have e1 : ((kapBr ℝ rfl lam sg : ℝ) : ℂ) = kapBr ℂ rfl lam sg := kapBr_map Complex.ofRealHom
  obtain ⟨s1, -⟩ := fockF_self_ne (f := extremal ℂ n sg) (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl sg.natW)
  have h5 : normFock sg (extremal ℂ n sg) (extremal ℂ n sg) = 1 := div_self s1
  rw [brOne_xi rfl hI hS, normFock_smul, h5, hk, ← e1] at h
  simp only [map_mul, map_intCast, Complex.conj_ofReal, mul_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero] at h
  have hp := kapBr_pos hI hS
  refine le_of_mul_le_mul_right ?_ hp
  nlinarith
