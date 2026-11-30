-- Prove2me | solution 1 for FoundationsML.MultiClass.erc_abs_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:21:32.801803+00:00
-- url     : https://prove2.me/submissions/1e74074d-f21c-4835-9643-4dc797413b2c

import Theorems.hex_4d.hex_30.Thm_FoundationsML_SVM_talagrands_lemma_v2
import Theorems.hex_42.hex_40.Thm_FoundationsML_MultiClass_erc_add_le
import Theorems.hex_73.hex_ca.Thm_FoundationsML_MultiClass_erc_sign_flip_eq

open FoundationsML.MultiClass

theorem solution {X : Type*} {m : ℕ} (F1 F2 : Set (X → ℝ))
    (hF1 : F1.Nonempty) (hF2 : F2.Nonempty) (M : ℝ)
    (hb1 : ∀ f ∈ F1, ∀ x, |f x| ≤ M) (hb2 : ∀ g ∈ F2, ∀ x, |g x| ≤ M) (S : Fin m → X) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : X → ℝ => fun x => |f x - g x|) F1 F2) S
      ≤ EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S := by
  set NF2 : Set (X → ℝ) := (fun g : X → ℝ => fun x => -g x) '' F2 with hNF2
  set Dd : Set (X → ℝ) := Set.image2 (fun f g : X → ℝ => fun x => f x + g x) F1 NF2 with hDd
  have hDb : ∀ h ∈ Dd, ∀ x, h x ∈ Set.Icc (-(M + M)) (M + M) := by
    rintro _ ⟨f, hf, _, ⟨g, hg, rfl⟩, rfl⟩ x
    have h1 := abs_le.1 (hb1 f hf x)
    have h2 := abs_le.1 (hb2 g hg x)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the |f - g| class is the image of Dd under pointwise abs
  have himg : Set.image2 (fun f g : X → ℝ => fun x => |f x - g x|) F1 F2
      = (fun h : X → ℝ => fun x => |h x|) '' Dd := by
    rw [hDd, hNF2, Set.image_image2, Set.image2_image_right]
    rfl
  have hT := FoundationsML.SVM.talagrands_lemma_v2 Dd ⟨_, _, hDb⟩ S (fun _ t => |t|) 1 zero_le_one
    (fun _ x y => by rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub x y)
  have hL : EmpiricalRademacherComplexity
      (Set.image2 (fun f g : X → ℝ => fun x => |f x - g x|) F1 F2) S
      ≤ EmpiricalRademacherComplexity Dd S := by
    rw [himg]
    unfold EmpiricalRademacherComplexity
    simp_rw [Set.image_image]
    rw [one_mul] at hT
    exact hT
  have hNb : ∀ g ∈ NF2, ∀ i, |g (S i)| ≤ M := by
    rintro _ ⟨g, hg, rfl⟩ i; simpa [abs_neg] using hb2 g hg (S i)
  have hadd := erc_add_le F1 NF2 hF1 (hF2.image _) S M (fun f hf i => hb1 f hf _) hNb
  have hflip : EmpiricalRademacherComplexity NF2 S = EmpiricalRademacherComplexity F2 S := by
    rw [← erc_sign_flip_eq F2 S (fun _ => -1) (fun _ => Or.inr rfl)]
    unfold EmpiricalRademacherComplexity
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hNF2, Set.image_image]
    congr 1
    funext g
    simp only [mul_neg, mul_one, neg_mul]
  calc _ ≤ EmpiricalRademacherComplexity Dd S := hL
    _ ≤ _ := hadd
    _ = _ := by rw [hflip]
