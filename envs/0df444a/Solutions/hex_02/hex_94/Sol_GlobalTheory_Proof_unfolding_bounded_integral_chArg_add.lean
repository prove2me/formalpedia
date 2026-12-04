-- Prove2me | solution 1 for GlobalTheory.Proof.unfolding_bounded_integral.chArg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:35.240671+00:00
-- url     : https://prove2.me/submissions/42cd8bd6-d96d-4665-956d-09aea430a2b0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Theorems.hex_13.hex_56.Thm_GlobalTheory_Proof_unfolding_bounded_integral_extZ_apply
import Theorems.hex_c5.hex_44.Thm_GlobalTheory_QNormal_atN_add
import Theorems.hex_97.hex_b3.Thm_GlobalTheory_QNormal_atN_of_mem_Ufl
import Theorems.hex_6a.hex_64.Thm_GlobalTheory_QNormal_atN_smul
import Theorems.hex_2a.hex_e2.Thm_GlobalTheory_QNormal_inX_mem_Ufl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.unfolding_bounded_integral
variable {F : Type} [Field F] {n' c' n c : ℕ}
namespace GlobalTheory.Proof.unfolding_bounded_integral
theorem _root_.solution (x : (Fin (n' + c') → F) →ₗ[F] (Fin (n + c) → F)) (z : (Fin n' → F) →ₗ[F] (Fin n → F)) (a : F) :
    Loc.chArg (x + a • extZ c' c z) = Loc.chArg x := by
  unfold Loc.chArg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, atN_add, atN_smul, extZ_apply,
    atN_of_mem_Ufl (inX_mem_Ufl i _), mul_zero, add_zero]
end GlobalTheory.Proof.unfolding_bounded_integral
