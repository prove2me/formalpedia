-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G3.ClsEqP.GA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:55:28.781719+00:00
-- url     : https://prove2.me/submissions/c04ec583-fbf9-46ab-9486-cd6aacd56317

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_9f.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]
theorem solution {d : B} {ρ : B →+* Matrix (Fin n) (Fin n) k} {s : k} (hd : ρ d = (s ^ 2) • (1 : Matrix (Fin n) (Fin n) k))
    (u v a : B) : (ρ u + s • ρ v) * ρ a * (ρ u - s • ρ v) = ρ ((u ^ 2 - d * v ^ 2) * a) := by
  have hcomm : ∀ x y : B, ρ x * ρ y = ρ y * ρ x := fun x y => by
    rw [← map_mul, mul_comm, map_mul]
  have h1 : ρ u * ρ a * ρ u = ρ u * ρ u * ρ a := by rw [mul_assoc, hcomm a u, ← mul_assoc]
  have h2 : ρ u * ρ a * ρ v = ρ v * ρ a * ρ u := by
    rw [mul_assoc, hcomm a v, ← mul_assoc, hcomm u v, mul_assoc, hcomm u a, ← mul_assoc]
  have h3 : ρ v * ρ a * ρ v = ρ v * ρ v * ρ a := by rw [mul_assoc, hcomm a v, ← mul_assoc]
  simp only [mul_sub, add_mul, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    map_mul, map_sub, hd, sq, Matrix.one_mul, h1, h2, h3]
  abel
