-- Prove2me | solution 1 for GlobalTheory.RelabDR.sum_sign_rename_neg_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:38.156501+00:00
-- url     : https://prove2.me/submissions/c6afe61d-3152-4d1a-9145-8894c154c627

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Definitions.hex_2b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminant
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_42.hex_20.Thm_GlobalTheory_prod_Ioi_sub_eq_antisymm_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR
namespace GlobalTheory.RelabDR
theorem _root_.solution (n : ℕ) :
    (∑ v : Equiv.Perm (Fin n), ((Equiv.Perm.sign v : ℤˣ) : ℤ) •
        rename v (∏ i : Fin n, (-X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (i : ℕ)))) =
      ∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, (X i' - X i) := by
  rw [GlobalTheory.prod_Ioi_sub_eq_antisymm_monomial]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Int.cast_smul_eq_zsmul]
end GlobalTheory.RelabDR
