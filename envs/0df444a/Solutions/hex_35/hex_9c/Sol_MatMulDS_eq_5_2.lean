-- Prove2me | solution 1 for MatMulDS.eq_5_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:18:34.691539+00:00
-- url     : https://prove2.me/submissions/6fd4491f-d2ea-4baf-9cbe-7fc4bfe0649f

import Mathlib
import Definitions.hex_5f.hex_fd.Def_MatMulDS_fiveTensor

set_option autoImplicit false

open Polynomial

open MatMulDS

namespace P2M_359cb9ab

/-! Values of the encoding/decoding tables, by `rfl`. -/

@[simp] lemma U_0_00 : fiveData.U 0 (0, 0) = 1 := rfl
@[simp] lemma U_0_01 : fiveData.U 0 (0, 1) = 0 := rfl
@[simp] lemma U_0_10 : fiveData.U 0 (1, 0) = 0 := rfl
@[simp] lemma U_0_11 : fiveData.U 0 (1, 1) = 0 := rfl
@[simp] lemma U_0_20 : fiveData.U 0 (2, 0) = X ^ 2 := rfl
@[simp] lemma U_0_21 : fiveData.U 0 (2, 1) = 0 := rfl
@[simp] lemma U_1_00 : fiveData.U 1 (0, 0) = 0 := rfl
@[simp] lemma U_1_01 : fiveData.U 1 (0, 1) = 0 := rfl
@[simp] lemma U_1_10 : fiveData.U 1 (1, 0) = 1 := rfl
@[simp] lemma U_1_11 : fiveData.U 1 (1, 1) = 0 := rfl
@[simp] lemma U_1_20 : fiveData.U 1 (2, 0) = 0 := rfl
@[simp] lemma U_1_21 : fiveData.U 1 (2, 1) = 0 := rfl
@[simp] lemma U_2_00 : fiveData.U 2 (0, 0) = 1 := rfl
@[simp] lemma U_2_01 : fiveData.U 2 (0, 1) = 0 := rfl
@[simp] lemma U_2_10 : fiveData.U 2 (1, 0) = 0 := rfl
@[simp] lemma U_2_11 : fiveData.U 2 (1, 1) = 0 := rfl
@[simp] lemma U_2_20 : fiveData.U 2 (2, 0) = 0 := rfl
@[simp] lemma U_2_21 : fiveData.U 2 (2, 1) = -X := rfl
@[simp] lemma U_3_00 : fiveData.U 3 (0, 0) = 0 := rfl
@[simp] lemma U_3_01 : fiveData.U 3 (0, 1) = 0 := rfl
@[simp] lemma U_3_10 : fiveData.U 3 (1, 0) = 1 := rfl
@[simp] lemma U_3_11 : fiveData.U 3 (1, 1) = 0 := rfl
@[simp] lemma U_3_20 : fiveData.U 3 (2, 0) = 0 := rfl
@[simp] lemma U_3_21 : fiveData.U 3 (2, 1) = X := rfl
@[simp] lemma U_4_00 : fiveData.U 4 (0, 0) = -1 := rfl
@[simp] lemma U_4_01 : fiveData.U 4 (0, 1) = 0 := rfl
@[simp] lemma U_4_10 : fiveData.U 4 (1, 0) = -1 := rfl
@[simp] lemma U_4_11 : fiveData.U 4 (1, 1) = 0 := rfl
@[simp] lemma U_4_20 : fiveData.U 4 (2, 0) = 0 := rfl
@[simp] lemma U_4_21 : fiveData.U 4 (2, 1) = 0 := rfl
@[simp] lemma V_0_00 : fiveData.V 0 (0, 0) = 1 := rfl
@[simp] lemma V_0_01 : fiveData.V 0 (0, 1) = 0 := rfl
@[simp] lemma V_0_10 : fiveData.V 0 (1, 0) = 0 := rfl
@[simp] lemma V_0_11 : fiveData.V 0 (1, 1) = 0 := rfl
@[simp] lemma V_1_00 : fiveData.V 1 (0, 0) = 1 := rfl
@[simp] lemma V_1_01 : fiveData.V 1 (0, 1) = 0 := rfl
@[simp] lemma V_1_10 : fiveData.V 1 (1, 0) = -X := rfl
@[simp] lemma V_1_11 : fiveData.V 1 (1, 1) = 0 := rfl
@[simp] lemma V_2_00 : fiveData.V 2 (0, 0) = 0 := rfl
@[simp] lemma V_2_01 : fiveData.V 2 (0, 1) = 1 := rfl
@[simp] lemma V_2_10 : fiveData.V 2 (1, 0) = 0 := rfl
@[simp] lemma V_2_11 : fiveData.V 2 (1, 1) = 0 := rfl
@[simp] lemma V_3_00 : fiveData.V 3 (0, 0) = 0 := rfl
@[simp] lemma V_3_01 : fiveData.V 3 (0, 1) = 1 := rfl
@[simp] lemma V_3_10 : fiveData.V 3 (1, 0) = X := rfl
@[simp] lemma V_3_11 : fiveData.V 3 (1, 1) = 0 := rfl
@[simp] lemma V_4_00 : fiveData.V 4 (0, 0) = 1 := rfl
@[simp] lemma V_4_01 : fiveData.V 4 (0, 1) = 1 := rfl
@[simp] lemma V_4_10 : fiveData.V 4 (1, 0) = 0 := rfl
@[simp] lemma V_4_11 : fiveData.V 4 (1, 1) = 0 := rfl
@[simp] lemma C_00_0 : fiveData.C (0, 0) 0 = X ^ 2 := rfl
@[simp] lemma C_00_1 : fiveData.C (0, 0) 1 = 0 := rfl
@[simp] lemma C_00_2 : fiveData.C (0, 0) 2 = 0 := rfl
@[simp] lemma C_00_3 : fiveData.C (0, 0) 3 = 0 := rfl
@[simp] lemma C_00_4 : fiveData.C (0, 0) 4 = 0 := rfl
@[simp] lemma C_01_0 : fiveData.C (0, 1) 0 = 0 := rfl
@[simp] lemma C_01_1 : fiveData.C (0, 1) 1 = 0 := rfl
@[simp] lemma C_01_2 : fiveData.C (0, 1) 2 = X ^ 2 := rfl
@[simp] lemma C_01_3 : fiveData.C (0, 1) 3 = 0 := rfl
@[simp] lemma C_01_4 : fiveData.C (0, 1) 4 = 0 := rfl
@[simp] lemma C_10_0 : fiveData.C (1, 0) 0 = 0 := rfl
@[simp] lemma C_10_1 : fiveData.C (1, 0) 1 = X ^ 2 := rfl
@[simp] lemma C_10_2 : fiveData.C (1, 0) 2 = 0 := rfl
@[simp] lemma C_10_3 : fiveData.C (1, 0) 3 = 0 := rfl
@[simp] lemma C_10_4 : fiveData.C (1, 0) 4 = 0 := rfl
@[simp] lemma C_11_0 : fiveData.C (1, 1) 0 = 0 := rfl
@[simp] lemma C_11_1 : fiveData.C (1, 1) 1 = 0 := rfl
@[simp] lemma C_11_2 : fiveData.C (1, 1) 2 = 0 := rfl
@[simp] lemma C_11_3 : fiveData.C (1, 1) 3 = X ^ 2 := rfl
@[simp] lemma C_11_4 : fiveData.C (1, 1) 4 = 0 := rfl
@[simp] lemma C_20_0 : fiveData.C (2, 0) 0 = 1 := rfl
@[simp] lemma C_20_1 : fiveData.C (2, 0) 1 = 1 := rfl
@[simp] lemma C_20_2 : fiveData.C (2, 0) 2 = 1 := rfl
@[simp] lemma C_20_3 : fiveData.C (2, 0) 3 = 1 := rfl
@[simp] lemma C_20_4 : fiveData.C (2, 0) 4 = 1 := rfl
@[simp] lemma C_21_0 : fiveData.C (2, 1) 0 = 0 := rfl
@[simp] lemma C_21_1 : fiveData.C (2, 1) 1 = 0 := rfl
@[simp] lemma C_21_2 : fiveData.C (2, 1) 2 = 0 := rfl
@[simp] lemma C_21_3 : fiveData.C (2, 1) 3 = 0 := rfl
@[simp] lemma C_21_4 : fiveData.C (2, 1) 4 = 0 := rfl
@[simp] lemma rho_00 : fivePrivateFn (0, 0) = 0 := rfl
@[simp] lemma rho_01 : fivePrivateFn (0, 1) = 2 := rfl
@[simp] lemma rho_10 : fivePrivateFn (1, 0) = 1 := rfl
@[simp] lemma rho_11 : fivePrivateFn (1, 1) = 3 := rfl
@[simp] lemma rho_20 : fivePrivateFn (2, 0) = 4 := rfl
@[simp] lemma rho_21 : fivePrivateFn (2, 1) = 4 := rfl

lemma outputs_eq : fiveTensor.outputs = {(0,0),(1,0),(0,1),(1,1),(2,0)} := by decide
lemma leftVars_eq : fiveTensor.leftVars = {(0,0),(1,0),(2,0),(2,1)} := by decide
lemma rightVars_eq : fiveTensor.rightVars = {(0,0),(0,1),(1,0)} := by decide

lemma hp5 : ∀ p : Fin 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
lemma hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
lemma ha6 : ∀ a : Fin 3 × Fin 2,
    a = (0,0) ∨ a = (0,1) ∨ a = (1,0) ∨ a = (1,1) ∨ a = (2,0) ∨ a = (2,1) := by decide
lemma hb4 : ∀ b : Fin 2 × Fin 2, b = (0,0) ∨ b = (0,1) ∨ b = (1,0) ∨ b = (1,1) := by decide

instance instDecInc (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) (o : Fin 3 × Fin 2) :
    Decidable (fiveTensor.Incident a b o) :=
  inferInstanceAs (Decidable (∃ β, a.1 ∈ fiveTensor.rows β ∧ a.2 ∈ fiveTensor.mids β ∧ b.1 = a.2 ∧
    b.2 ∈ fiveTensor.cols β ∧ o = (a.1, b.2)))

lemma h_eq : fiveData.h = 2 := rfl

/-- The identity (5.2) with an explicit `ε³` remainder. -/
lemma eq52 (R : Type) [CommRing R] (ε x1 x2 p1 p2 y1 y2 q z0 z11 z21 z12 z22 : R) : ∃ G : R,
      (x1 + ε ^ 2 * p1) * y1 * (z0 + ε ^ 2 * z11) + x2 * (y1 - ε * q) * (z0 + ε ^ 2 * z21) +
        (x1 - ε * p2) * y2 * (z0 + ε ^ 2 * z12) + (x2 + ε * p2) * (y2 + ε * q) * (z0 + ε ^ 2 * z22) +
        (-x1 - x2) * (y1 + y2) * z0 =
      ε ^ 2 * (x1 * y1 * z11 + x2 * y1 * z21 + x1 * y2 * z12 + x2 * y2 * z22 +
        (p1 * y1 + p2 * q) * z0) + ε ^ 3 * G :=
  ⟨-x2 * q * z21 - p2 * y2 * z12 + x2 * q * z22 + p2 * y2 * z22 + ε * (p1 * y1 * z11 + p2 * q * z22),
    by ring⟩

lemma computes1 : ∀ o ∈ fiveTensor.outputs, ∃ e : ℕ, ∀ p, fiveData.C o p = 0 ∨ fiveData.C o p = X ^ e := by
  intro o ho
  refine ⟨if o = (2,0) then 0 else 2, fun p => ?_⟩
  rw [outputs_eq] at ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases hp5 p with rfl | rfl | rfl | rfl | rfl <;> simp

lemma comp_00 : ∀ a ∈ fiveTensor.leftVars, ∀ b ∈ fiveTensor.rightVars,
    (X : ℚ[X]) ^ (fiveData.h + 1) ∣
      (∑ p, fiveData.C (0, 0) p * fiveData.U p a * fiveData.V p b) -
        X ^ fiveData.h * @ite _ (fiveTensor.Incident a b (0, 0)) (Classical.propDecidable _) 1 0 := by
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals first
    | (refine ⟨X, ?_⟩; ring1)
    | (refine ⟨1, ?_⟩; ring1)
    | (refine ⟨0, ?_⟩; ring1)

lemma comp_10 : ∀ a ∈ fiveTensor.leftVars, ∀ b ∈ fiveTensor.rightVars,
    (X : ℚ[X]) ^ (fiveData.h + 1) ∣
      (∑ p, fiveData.C (1, 0) p * fiveData.U p a * fiveData.V p b) -
        X ^ fiveData.h * @ite _ (fiveTensor.Incident a b (1, 0)) (Classical.propDecidable _) 1 0 := by
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals first
    | (refine ⟨X, ?_⟩; ring1)
    | (refine ⟨1, ?_⟩; ring1)
    | (refine ⟨0, ?_⟩; ring1)

lemma comp_01 : ∀ a ∈ fiveTensor.leftVars, ∀ b ∈ fiveTensor.rightVars,
    (X : ℚ[X]) ^ (fiveData.h + 1) ∣
      (∑ p, fiveData.C (0, 1) p * fiveData.U p a * fiveData.V p b) -
        X ^ fiveData.h * @ite _ (fiveTensor.Incident a b (0, 1)) (Classical.propDecidable _) 1 0 := by
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals first
    | (refine ⟨X, ?_⟩; ring1)
    | (refine ⟨1, ?_⟩; ring1)
    | (refine ⟨0, ?_⟩; ring1)

lemma comp_11 : ∀ a ∈ fiveTensor.leftVars, ∀ b ∈ fiveTensor.rightVars,
    (X : ℚ[X]) ^ (fiveData.h + 1) ∣
      (∑ p, fiveData.C (1, 1) p * fiveData.U p a * fiveData.V p b) -
        X ^ fiveData.h * @ite _ (fiveTensor.Incident a b (1, 1)) (Classical.propDecidable _) 1 0 := by
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals first
    | (refine ⟨X, ?_⟩; ring1)
    | (refine ⟨1, ?_⟩; ring1)
    | (refine ⟨0, ?_⟩; ring1)

lemma comp_20 : ∀ a ∈ fiveTensor.leftVars, ∀ b ∈ fiveTensor.rightVars,
    (X : ℚ[X]) ^ (fiveData.h + 1) ∣
      (∑ p, fiveData.C (2, 0) p * fiveData.U p a * fiveData.V p b) -
        X ^ fiveData.h * @ite _ (fiveTensor.Incident a b (2, 0)) (Classical.propDecidable _) 1 0 := by
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals first
    | (refine ⟨X, ?_⟩; ring1)
    | (refine ⟨1, ?_⟩; ring1)
    | (refine ⟨0, ?_⟩; ring1)

lemma computes : fiveData.Computes fiveTensor := by
  refine ⟨computes1, ?_⟩
  intro o ho
  rw [outputs_eq] at ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  exacts [comp_00, comp_10, comp_01, comp_11, comp_20]

lemma C20 : ∀ p, fiveData.C (2, 0) p = 1 := by
  intro p
  rcases hp5 p with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma Cblock0 : ∀ (o : Fin 2 × Fin 2) (p : Fin 5),
      fiveData.C ((o.1 : Fin 2).castSucc, o.2) p =
        if p = fivePrivateFn ((o.1 : Fin 2).castSucc, o.2) then X ^ 2 else 0 := by
  intro o p
  rcases o with ⟨i, j⟩
  rcases hf2 i with rfl | rfl <;> rcases hf2 j with rfl | rfl <;>
    rcases hp5 p with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma F1c : ∀ (o : Fin 2 × Fin 2) (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2),
      (X : ℚ[X]) ∣ fiveData.U (fivePrivateFn ((o.1 : Fin 2).castSucc, o.2)) a *
          fiveData.V (fivePrivateFn ((o.1 : Fin 2).castSucc, o.2)) b -
        if a = ((o.1 : Fin 2).castSucc, 0) ∧ b = (0, o.2) then 1 else 0 := by
  intro o a b
  rcases o with ⟨i, j⟩
  rcases hf2 i with rfl | rfl <;> rcases hf2 j with rfl | rfl <;>
    rcases ha6 a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb4 b with rfl | rfl | rfl | rfl <;> simp

lemma central : fiveData.IsCentralOutput fiveTensor (2, 0) := by
  refine ⟨C20, ?_⟩
  intro a ha b hb
  rw [leftVars_eq] at ha
  rw [rightVars_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [h_eq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; simp [Fin.sum_univ_five])
    | (rw [if_neg (by decide)]; simp [Fin.sum_univ_five])
  all_goals ring1

lemma privMap : fiveData.IsPrivateMap fiveTensor fivePrivate := by
  refine ⟨?_, ?_⟩
  · rintro ⟨o, ho⟩ ⟨o', ho'⟩ h
    apply Subtype.ext
    simp only [fivePrivate] at h
    rw [outputs_eq] at ho ho'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho ho'
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases ho' with rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rintro ⟨o, ho⟩
    simp only [IdentityData.Prel, Finset.mem_filter, Finset.mem_univ, true_and, fivePrivate]
    rw [outputs_eq] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp

lemma bij : IsBijective fiveTensor (Fin 5) := by
  unfold IsBijective
  rw [outputs_eq]
  rfl

lemma F4a : ∀ o : fiveTensor.Out, (4 : Fin 5) ∈ fiveData.Prel o.1 → o.1 = (2, 0) := by
  rintro ⟨o, ho⟩ h4
  simp only [IdentityData.Prel, Finset.mem_filter, Finset.mem_univ, true_and] at h4
  rw [outputs_eq] at ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp_all

lemma key_block : ∀ (β : Fin 2) (o : Fin 3 × Fin 2), o ∈ fiveTensor.blockOutputs β →
    (fivePrivateFn o = 4 ↔ β = 1) := by decide

lemma compat : fiveData.IsCompatible fiveTensor fivePrivate fiveWeight := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold fiveWeight
    split_ifs <;> norm_num
  · rintro ⟨o, ho⟩ p hp
    simp only [IdentityData.Prel, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [fivePrivate, fiveWeight]
    rw [outputs_eq] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases hp5 p with rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rintro β ⟨o, ho⟩ ⟨o', ho'⟩ h1 h2
    have e1 := key_block β o h1
    have e2 := key_block β o' h2
    simp only [fivePrivate, fiveWeight, e1, e2]

lemma strict : fiveData.IsStrict fiveTensor fivePrivate fiveWeight := by
  refine ⟨?_, ?_⟩
  · intro p
    unfold fiveWeight
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · rintro ⟨o, ho⟩ p hp hne
    simp only [IdentityData.Prel, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [fivePrivate] at hne
    simp only [fivePrivate, fiveWeight]
    rw [outputs_eq] at ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> rcases hp5 p with rfl | rfl | rfl | rfl | rfl <;>
      simp_all

end P2M_359cb9ab

open P2M_359cb9ab in
theorem solution :
    -- (5.2)
    (∀ (R : Type) [CommRing R] (ε x1 x2 p1 p2 y1 y2 q z0 z11 z21 z12 z22 : R), ∃ G : R,
      (x1 + ε ^ 2 * p1) * y1 * (z0 + ε ^ 2 * z11) + x2 * (y1 - ε * q) * (z0 + ε ^ 2 * z21) +
        (x1 - ε * p2) * y2 * (z0 + ε ^ 2 * z12) + (x2 + ε * p2) * (y2 + ε * q) * (z0 + ε ^ 2 * z22) +
        (-x1 - x2) * (y1 + y2) * z0 =
      ε ^ 2 * (x1 * y1 * z11 + x2 * y1 * z21 + x1 * y2 * z12 + x2 * y2 * z22 +
        (p1 * y1 + p2 * q) * z0) + ε ^ 3 * G) ∧
    fiveData.Computes fiveTensor ∧ fiveData.h = 2 ∧
    -- (F1) decoding
    (∀ p, fiveData.C (2, 0) p = 1) ∧
    (∀ (o : Fin 2 × Fin 2) (p : Fin 5),
      fiveData.C ((o.1 : Fin 2).castSucc, o.2) p =
        if p = fivePrivateFn ((o.1 : Fin 2).castSucc, o.2) then X ^ 2 else 0) ∧
    (∀ (o : Fin 2 × Fin 2) (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2),
      (X : ℚ[X]) ∣ fiveData.U (fivePrivateFn ((o.1 : Fin 2).castSucc, o.2)) a *
          fiveData.V (fivePrivateFn ((o.1 : Fin 2).castSucc, o.2)) b -
        if a = ((o.1 : Fin 2).castSucc, 0) ∧ b = (0, o.2) then 1 else 0) ∧
    fiveData.IsCentralOutput fiveTensor (2, 0) ∧
    -- (F2) two blocks
    fiveTensor.blockOutputs 0 = {(0, 0), (1, 0), (0, 1), (1, 1)} ∧
    fiveTensor.mids 0 = {0} ∧
    fiveTensor.blockOutputs 1 = {(2, 0)} ∧
    fiveTensor.mids 1 = {0, 1} ∧
    Disjoint (fiveTensor.rows 0 ×ˢ fiveTensor.mids 0) (fiveTensor.rows 1 ×ˢ fiveTensor.mids 1) ∧
    ((0, 0) : Fin 2 × Fin 2) ∈ fiveTensor.mids 0 ×ˢ fiveTensor.cols 0 ∧
    ((0, 0) : Fin 2 × Fin 2) ∈ fiveTensor.mids 1 ×ˢ fiveTensor.cols 1 ∧
    -- (F3) private products
    fiveData.IsPrivateMap fiveTensor fivePrivate ∧ IsBijective fiveTensor (Fin 5) ∧
    -- (F4) a weight
    (∀ o : fiveTensor.Out, (4 : Fin 5) ∈ fiveData.Prel o.1 → o.1 = (2, 0)) ∧
    fiveData.IsCompatible fiveTensor fivePrivate fiveWeight ∧
    fiveData.IsStrict fiveTensor fivePrivate fiveWeight :=
  ⟨eq52, computes, h_eq, C20, Cblock0, F1c, central, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, privMap, bij, F4a, compat, strict⟩

