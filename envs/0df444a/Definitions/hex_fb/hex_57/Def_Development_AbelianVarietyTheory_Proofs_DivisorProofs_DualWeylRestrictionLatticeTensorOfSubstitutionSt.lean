-- Prove2me | Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:34.287273+00:00
-- url     : https://prove2.me/theorems/fb571f17-1d41-5d0d-8bf4-ae15d5fcef37
-- title:
--   Dual Weyl Restriction Lattice Tensor Of Substitution St
-- statement:
--   Definitions and structural lemmas for Dual Weyl Restriction Lattice Tensor Of Substitution St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
def psiR (p q : ℕ) (v : Fin (p + q) × Fin (p + q)) :
    MvPolynomial (Fin q × Fin q) (MvPolynomial (Fin p × Fin p) ℤ) :=
  Fin.addCases (motive := fun _ => MvPolynomial (Fin q × Fin q) (MvPolynomial (Fin p × Fin p) ℤ))
    (fun a => Fin.addCases (motive := fun _ => MvPolynomial (Fin q × Fin q) (MvPolynomial (Fin p × Fin p) ℤ))
      (fun s => C (X (a, s))) (fun _ => 0) v.2)
    (fun b => Fin.addCases (motive := fun _ => MvPolynomial (Fin q × Fin q) (MvPolynomial (Fin p × Fin p) ℤ))
      (fun _ => 0) (fun t => X (b, t)) v.2) v.1
def psiL (p q : ℕ) (v : Fin (p + q) × Fin (p + q)) :
    MvPolynomial (Fin p × Fin p) (MvPolynomial (Fin q × Fin q) ℤ) :=
  Fin.addCases (motive := fun _ => MvPolynomial (Fin p × Fin p) (MvPolynomial (Fin q × Fin q) ℤ))
    (fun a => Fin.addCases (motive := fun _ => MvPolynomial (Fin p × Fin p) (MvPolynomial (Fin q × Fin q) ℤ))
      (fun s => X (a, s)) (fun _ => 0) v.2)
    (fun b => Fin.addCases (motive := fun _ => MvPolynomial (Fin p × Fin p) (MvPolynomial (Fin q × Fin q) ℤ))
      (fun _ => 0) (fun t => C (X (b, t))) v.2) v.1
def phiR (p q : ℕ) : MvPolynomial (Fin q × Fin q) (MvPolynomial (Fin p × Fin p) ℤ) →+*
    MvPolynomial (Fin p × Fin p) ℤ ⊗[ℤ] MvPolynomial (Fin q × Fin q) ℤ :=
  eval₂Hom Algebra.TensorProduct.includeLeftRingHom (fun v => 1 ⊗ₜ X v)
def phiL (p q : ℕ) : MvPolynomial (Fin p × Fin p) (MvPolynomial (Fin q × Fin q) ℤ) →+*
    MvPolynomial (Fin p × Fin p) ℤ ⊗[ℤ] MvPolynomial (Fin q × Fin q) ℤ :=
  eval₂Hom (Algebra.TensorProduct.includeRight : MvPolynomial (Fin q × Fin q) ℤ →ₐ[ℤ] _).toRingHom
    (fun v => X v ⊗ₜ 1)
def toQ (p q : ℕ) : MvPolynomial (Fin p × Fin p) ℤ ⊗[ℤ] MvPolynomial (Fin q × Fin q) ℤ →+*
    MvPolynomial (Fin p × Fin p) ℚ ⊗[ℚ] MvPolynomial (Fin q × Fin q) ℚ :=
  (Algebra.TensorProduct.lift
    (RingHom.toIntAlgHom ((Algebra.TensorProduct.includeLeftRingHom).comp (map (Int.castRingHom ℚ))))
    (RingHom.toIntAlgHom ((Algebra.TensorProduct.includeRight :
      MvPolynomial (Fin q × Fin q) ℚ →ₐ[ℚ] MvPolynomial (Fin p × Fin p) ℚ ⊗[ℚ] _).toRingHom.comp
        (map (Int.castRingHom ℚ))))
    (fun _ _ => Commute.all _ _)).toRingHom
end GlobalTheory.LeviCut


