-- Prove2me | solution 1 for SumsDifferences.shearer_four_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:02.230499+00:00
-- url     : https://prove2.me/submissions/548c533c-a7e0-43b7-93c1-d2d610f6340d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable {ζ κ : Type*} [DecidableEq ζ] [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (Y₁ Y₂ Y₃ Y₄ : ι → ζ) (V : ι → κ) :
    3 * pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) + pushEntropy s p V
      ≤ pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i))
        + pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i, V i))
        + pushEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i, V i))
        + pushEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i, V i)) := by
  classical
  -- (A′)  H(1,2,4,V) + H(1,2,3,V) ≥ H(1,2,3,4,V) + H(1,2,V)
  have hA := pushEntropy_submodular hp hsum Y₄ (fun i => (Y₁ i, Y₂ i, V i)) Y₃
  have hA1 : pushEntropy s p (fun i => (Y₄ i, (Y₁ i, Y₂ i, V i), Y₃ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × (ζ × ζ × κ) × ζ => (z.2.1.1, z.2.1.2.1, z.2.2, z.1, z.2.1.2.2))
      (fun z : ζ × ζ × ζ × ζ × κ => (z.2.2.2.1, (z.1, z.2.1, z.2.2.2.2), z.2.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hA2 : pushEntropy s p (fun i => (Y₄ i, (Y₁ i, Y₂ i, V i)))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × ζ × ζ × κ => (z.2.1, z.2.2.1, z.1, z.2.2.2))
      (fun z : ζ × ζ × ζ × κ => (z.2.2.1, z.1, z.2.1, z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hA3 : pushEntropy s p (fun i => ((Y₁ i, Y₂ i, V i), Y₃ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × κ) × ζ => (z.1.1, z.1.2.1, z.2, z.1.2.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.1, z.2.2.2), z.2.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hA1, hA2, hA3] at hA
  -- (B1)  H(1,3,V) + H(1,2,V) ≥ H(1,2,3,V) + H(1,V)
  have hB1 := pushEntropy_submodular hp hsum Y₃ (fun i => (Y₁ i, V i)) Y₂
  have hB11 : pushEntropy s p (fun i => (Y₃ i, (Y₁ i, V i), Y₂ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × (ζ × κ) × ζ => (z.2.1.1, z.2.2, z.1, z.2.1.2))
      (fun z : ζ × ζ × ζ × κ => (z.2.2.1, (z.1, z.2.2.2), z.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hB12 : pushEntropy s p (fun i => (Y₃ i, (Y₁ i, V i)))
      = pushEntropy s p (fun i => (Y₁ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × ζ × κ => (z.2.1, z.1, z.2.2))
      (fun z : ζ × ζ × κ => (z.2.1, z.1, z.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hB13 : pushEntropy s p (fun i => ((Y₁ i, V i), Y₂ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × κ) × ζ => (z.1.1, z.2, z.1.2))
      (fun z : ζ × ζ × κ => ((z.1, z.2.2), z.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hB11, hB12, hB13] at hB1
  -- (B2)  H(1,3,4,V) + H(1,2,3,V) ≥ H(1,2,3,4,V) + H(1,3,V)
  have hB2 := pushEntropy_submodular hp hsum Y₄ (fun i => (Y₁ i, Y₃ i, V i)) Y₂
  have hB21 : pushEntropy s p (fun i => (Y₄ i, (Y₁ i, Y₃ i, V i), Y₂ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × (ζ × ζ × κ) × ζ => (z.2.1.1, z.2.2, z.2.1.2.1, z.1, z.2.1.2.2))
      (fun z : ζ × ζ × ζ × ζ × κ => (z.2.2.2.1, (z.1, z.2.2.1, z.2.2.2.2), z.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hB22 : pushEntropy s p (fun i => (Y₄ i, (Y₁ i, Y₃ i, V i)))
      = pushEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × ζ × ζ × κ => (z.2.1, z.2.2.1, z.1, z.2.2.2))
      (fun z : ζ × ζ × ζ × κ => (z.2.2.1, z.1, z.2.1, z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hB23 : pushEntropy s p (fun i => ((Y₁ i, Y₃ i, V i), Y₂ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × κ) × ζ => (z.1.1, z.2, z.1.2.1, z.1.2.2))
      (fun z : ζ × ζ × ζ × κ => ((z.1, z.2.2.1, z.2.2.2), z.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hB21, hB22, hB23] at hB2
  -- (step 1)  H(2,V) + H(1,V) ≥ H(1,2,V) + H(V)
  have hC1 := pushEntropy_submodular hp hsum Y₂ V Y₁
  have hC11 : pushEntropy s p (fun i => (Y₂ i, V i, Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × κ × ζ => (z.2.2, z.1, z.2.1))
      (fun z : ζ × ζ × κ => (z.2.1, z.2.2, z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hC12 : pushEntropy s p (fun i => (V i, Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : κ × ζ => (z.2, z.1)) (fun z : ζ × κ => (z.2, z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hC11, hC12] at hC1
  -- (step 2)  H(2,3,V) + H(1,2,V) ≥ H(1,2,3,V) + H(2,V)
  have hC2 := pushEntropy_submodular hp hsum Y₃ (fun i => (Y₂ i, V i)) Y₁
  have hC21 : pushEntropy s p (fun i => (Y₃ i, (Y₂ i, V i), Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × (ζ × κ) × ζ => (z.2.2, z.2.1.1, z.1, z.2.1.2))
      (fun z : ζ × ζ × ζ × κ => (z.2.2.1, (z.2.1, z.2.2.2), z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hC22 : pushEntropy s p (fun i => (Y₃ i, (Y₂ i, V i)))
      = pushEntropy s p (fun i => (Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × ζ × κ => (z.2.1, z.1, z.2.2))
      (fun z : ζ × ζ × κ => (z.2.1, z.1, z.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hC23 : pushEntropy s p (fun i => ((Y₂ i, V i), Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × κ) × ζ => (z.2, z.1.1, z.1.2))
      (fun z : ζ × ζ × κ => ((z.2.1, z.2.2), z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hC21, hC22, hC23] at hC2
  -- (step 3)  H(2,3,4,V) + H(1,2,3,V) ≥ H(1,2,3,4,V) + H(2,3,V)
  have hC3 := pushEntropy_submodular hp hsum Y₄ (fun i => (Y₂ i, Y₃ i, V i)) Y₁
  have hC31 : pushEntropy s p (fun i => (Y₄ i, (Y₂ i, Y₃ i, V i), Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × (ζ × ζ × κ) × ζ => (z.2.2, z.2.1.1, z.2.1.2.1, z.1, z.2.1.2.2))
      (fun z : ζ × ζ × ζ × ζ × κ => (z.2.2.2.1, (z.2.1, z.2.2.1, z.2.2.2.2), z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hC32 : pushEntropy s p (fun i => (Y₄ i, (Y₂ i, Y₃ i, V i)))
      = pushEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : ζ × ζ × ζ × κ => (z.2.1, z.2.2.1, z.1, z.2.2.2))
      (fun z : ζ × ζ × ζ × κ => (z.2.2.1, z.1, z.2.1, z.2.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hC33 : pushEntropy s p (fun i => ((Y₂ i, Y₃ i, V i), Y₁ i))
      = pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i)) :=
    pushEntropy_eq_of_comp hp
      (fun z : (ζ × ζ × κ) × ζ => (z.2, z.1.1, z.1.2.1, z.1.2.2))
      (fun z : ζ × ζ × ζ × κ => ((z.2.1, z.2.2.1, z.2.2.2), z.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hC31, hC32, hC33] at hC3
  linarith
end SumsDifferences
