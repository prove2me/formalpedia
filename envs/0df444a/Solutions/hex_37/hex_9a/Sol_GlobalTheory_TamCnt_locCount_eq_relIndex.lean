-- Prove2me | solution 1 for GlobalTheory.TamCnt.locCount_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:49.590459+00:00
-- url     : https://prove2.me/submissions/2a09fa83-943e-444b-9303-80b9e0ba1d7c

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.TamCnt
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    GlobalTheory.TamSU.locCount σ J Λ v k = (congG σ J Λ v k).relIndex (stabG σ J Λ) := by
  unfold GlobalTheory.TamSU.locCount Subgroup.relIndex Subgroup.index
  refine Nat.card_congr (Quot.congr (Equiv.subtypeEquivRight fun _ => Iff.rfl) fun a b => ?_)
  refine Iff.trans ?_ QuotientGroup.leftRel_apply.symm
  rw [Subgroup.mem_subgroupOf]
  have hA : GlobalTheory.Mem.Vol.StabHat F (Λ : Set (Fin M → E)) (finMat σ J a.1.1) := a.2
  have e1 : ∀ y, (finMat σ J (a.1⁻¹ * b.1).1 - 1) *ᵥ y =
      -(finMat σ J a.1.1⁻¹ *ᵥ ((finMat σ J a.1.1 - finMat σ J b.1.1) *ᵥ y)) := by
    intro y
    rw [show (a.1⁻¹ * b.1).1 = a.1.1⁻¹ * b.1.1 from rfl, finMat_mul, Matrix.mulVec_mulVec, Matrix.mul_sub,
      finMat_inv_mul, ← Matrix.neg_mulVec, neg_sub]
  have e2 : ∀ y, (finMat σ J a.1.1 - finMat σ J b.1.1) *ᵥ y =
      -(finMat σ J a.1.1 *ᵥ ((finMat σ J (a.1⁻¹ * b.1).1 - 1) *ᵥ y)) := by
    intro y
    rw [show (a.1⁻¹ * b.1).1 = a.1.1⁻¹ * b.1.1 from rfl, finMat_mul, Matrix.mulVec_mulVec, Matrix.mul_sub,
      ← Matrix.mul_assoc, finMat_mul_inv, Matrix.one_mul, Matrix.mul_one, ← Matrix.neg_mulVec, neg_sub]
  constructor
  · intro h
    refine ⟨(stabG σ J Λ).mul_mem ((stabG σ J Λ).inv_mem a.2) b.2, fun y hy => ?_⟩
    have := neg_mem (mulVec_mem_latK Λ v k _ (stabHat_inv σ J hA) (h y hy))
    rw [← e1] at this
    exact this
  · intro h y hy
    rw [e2]
    exact neg_mem (mulVec_mem_latK Λ v k _ hA (h.2 y hy))
end GlobalTheory.TamCnt
