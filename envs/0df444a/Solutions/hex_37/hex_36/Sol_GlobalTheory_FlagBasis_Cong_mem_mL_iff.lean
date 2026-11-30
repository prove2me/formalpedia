-- Prove2me | solution 1 for GlobalTheory.FlagBasis.Cong.mem_mL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:41.73027+00:00
-- url     : https://prove2.me/submissions/f09c2bb1-c67f-49c7-a796-0ca196b1f2a2

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
import Theorems.hex_12.hex_26.Thm_GlobalTheory_FlagBasis_Cong_hatL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong
namespace GlobalTheory.FlagBasis.Cong
theorem _root_.solution (I : AutInst) (g : ℕ) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsFrame β I.L) (y : VA I) :
    y ∈ mL I g ↔ ∀ i, ∃ t ∈ IntAf I.F I.E,
      (((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *ᵥ y) i =
        (g : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) * t := by
  have hL : ∀ x : VA I, x ∈ I.Lf ↔ ∀ i,
      (((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *ᵥ x) i ∈
        IntAf I.F I.E := fun x => by rw [← hatL_eq]; exact hβ x
  constructor
  · intro hy i
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨_, (hL x).1 hx i, by rw [Matrix.mulVec_smul]; rfl⟩
    | zero => exact ⟨0, zero_mem _, by rw [Matrix.mulVec_zero, mul_zero]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs, ha⟩ := ha
      obtain ⟨t, ht, hb⟩ := hb
      exact ⟨s + t, add_mem hs ht, by rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, mul_add]⟩
    | smul c a _ ha =>
      obtain ⟨s, hs, ha⟩ := ha
      refine ⟨c * s, mul_mem c.2 hs, ?_⟩
      show (_ *ᵥ ((c : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • a)) i = _
      rw [Matrix.mulVec_smul, Pi.smul_apply, ha, smul_eq_mul, mul_left_comm]
  · intro h
    choose t ht ht' using h
    have e : y = (g : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) •
        ((β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *ᵥ t) := by
      have : ((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *ᵥ y =
          (g : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • t := funext ht'
      rw [← Matrix.mulVec_smul, ← this, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rw [e]
    refine Submodule.subset_span ⟨_, (hL _).2 fun i => ?_, rfl⟩
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    exact ht i
end GlobalTheory.FlagBasis.Cong
