-- Prove2me | Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:40:15.973049+00:00
-- url     : https://prove2.me/theorems/08278b79-96a8-4677-8a7d-08d3a304d8b3
-- title:
--   Exists Frobenius Twisted Frame
-- statement:
--   Definitions and structural lemmas for Exists Frobenius Twisted Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusTwistedFrame.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Theorems.hex_05.hex_14.Thm_P2M_GlobalTheory_DetInv_PsiPhi_frobenius_phiInv__7e3fdf573703
import Theorems.hex_93.hex_f4.Thm_P2M_GlobalTheory_DetInv_PsiPhi_phiInv_frobenius__8a17b581bd6d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv.Twist
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
def phiR : RL p O Λ →+* RL p O Λ :=
  (Algebra.TensorProduct.map (PsiPhi.frobAlg (p := p) (O := O)) (AlgHom.id ℤ_[p] Λ)).toRingHom
def psiR : RL p O Λ →+* RL p O Λ :=
  (Algebra.TensorProduct.map (PsiPhi.phiInvAlg (p := p) (O := O)) (AlgHom.id ℤ_[p] Λ)).toRingHom
theorem phiR_tmul (a : Ainf p O) (l : Λ) : phiR (a ⊗ₜ[ℤ_[p]] l) = WittVector.frobenius a ⊗ₜ l := rfl
theorem psiR_tmul (a : Ainf p O) (l : Λ) : psiR (a ⊗ₜ[ℤ_[p]] l) = phiInv p O a ⊗ₜ l := rfl
theorem phiR_psiR (r : RL p O Λ) : phiR (psiR r) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => rw [psiR_tmul, phiR_tmul, PsiPhi.frobenius_phiInv']
  | add x y hx hy => rw [map_add, map_add, hx, hy]
theorem psiR_phiR (r : RL p O Λ) : psiR (phiR r) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => rw [phiR_tmul, psiR_tmul, PsiPhi.phiInv_frobenius']
  | add x y hx hy => rw [map_add, map_add, hx, hy]
theorem phiR_smul (a : Ainf p O) (r : RL p O Λ) :
    phiR (a • r) = WittVector.frobenius a • phiR r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul x l => rw [TensorProduct.smul_tmul', phiR_tmul, phiR_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
variable {N h : ℕ}
def twist (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) :
    (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O) where
  toFun w := fun j => phiInv p O (e (fun i => phiR (w i)) j)
  invFun v := fun i => psiR (e.symm (fun j => WittVector.frobenius (v j)) i)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, map_add]
    rw [show (fun i => phiR (x i) + phiR (y i)) = (fun i => phiR (x i)) + fun i => phiR (y i) from rfl,
      map_add, Pi.add_apply, map_add]
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, phiR_smul, smul_eq_mul]
    rw [show (fun i => WittVector.frobenius a • phiR (x i)) =
      WittVector.frobenius a • (fun i => phiR (x i)) from rfl, map_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, PsiPhi.phiInv_frobenius']
  left_inv w := by
    funext i
    simp only [PsiPhi.frobenius_phiInv']
    rw [show (fun j => e (fun i => phiR (w i)) j) = e (fun i => phiR (w i)) from rfl,
      LinearEquiv.symm_apply_apply, psiR_phiR]
  right_inv v := by
    funext j
    simp only [phiR_psiR]
    rw [show (fun i => e.symm (fun j => WittVector.frobenius (v j)) i) =
      e.symm (fun j => WittVector.frobenius (v j)) from rfl, LinearEquiv.apply_symm_apply,
      PsiPhi.phiInv_frobenius']
end GlobalTheory.DetInv.Twist
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


