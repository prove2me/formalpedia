-- Prove2me | solution 1 for GlobalTheory.MinorFrame.fockS_rowSub_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:21.102838+00:00
-- url     : https://prove2.me/submissions/36ad342b-6a7d-4083-a8d1-f65f06a453bb

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_60.hex_11.Def_ReciprocityTheory_DualLattices_ConstantCoeffRowSubst
import Definitions.hex_34.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_MinorFrame_FockRowSub_varFlat_injective
import Theorems.hex_d6.hex_f0.Thm_GlobalTheory_MinorFrame_FockRowSub_rename_rowSub
import Theorems.hex_84.hex_5c.Thm_GlobalTheory_MinorFrame_FockRowSub_bigMat_conjTranspose_mul
import Theorems.hex_62.hex_c2.Thm_GlobalTheory_MinorFrame_FockRowSub_fockS_eq_fischer
import Theorems.hex_3a.hex_00.Thm_GlobalTheory_Proof_ColumnInclusionRenaming_fockS_rename
import Theorems.hex_ff.hex_aa.Thm_ReciprocityTheory_PGsh_fischer_rowSubst
import Theorems.hex_f5.hex_5b.Thm_ReciprocityTheory_PGsh_rowSubst_mul
import Theorems.hex_7d.hex_cf.Thm_ReciprocityTheory_PGsh_rowSubst_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.MinorFrame
open FockRowSub
namespace GlobalTheory.MinorFrame
theorem _root_.solution {ι : Type} [Fintype ι] (a d : ℕ) (κ : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (P Q : Pol ι d a) :
    Formalism.L2.DIV.fockS (rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) P)
      (rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) Q) = Formalism.L2.DIV.fockS P Q := by
  rw [← GlobalTheory.Proof.ColumnInclusionRenaming.fockS_rename varFlat_injective, rename_rowSub, rename_rowSub, fockS_eq_fischer,
    ReciprocityTheory.PGsh.fischer_rowSubst, ReciprocityTheory.PGsh.rowSubst_mul, bigMat_conjTranspose_mul, ReciprocityTheory.PGsh.rowSubst_one,
    ← fockS_eq_fischer, GlobalTheory.Proof.ColumnInclusionRenaming.fockS_rename varFlat_injective]
end GlobalTheory.MinorFrame
