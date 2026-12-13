-- Prove2me | Definitions.hex_0e.hex_9f.Def_VSubmissionRecordKeyTwo
-- name    : VSubmissionRecordKeyTwo
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:31:41.125863+00:00
-- url     : https://prove2.me/theorems/0e9f6760-7633-5828-be17-34f0eb58f711
-- title:
--   Van der Waerden module Submission.Record.KeyTwo
-- statement:
--   Module `Submission.Record.KeyTwo` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_cd.hex_9f.Def_VSubmissionOAICombinatoricsProgressionColoringKeyMultiplicity
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Tighten the pinned literal-key packing result from four to two.
The affinity and separation argument is adapted from OpenAI's
`KeyMultiplicity.lean` (Apache-2.0; see `sources/openai-profile/LICENSE`).
-/
namespace OAI.QuantitativeVanDerWaerden
noncomputable section
universe uIndex uBox

theorem same_geometricKey_card_le_two {ι : Type uIndex} {Box : Type uBox} {D : ℕ}
    (s : Finset ι) (t : ι → ℝ) (box : ι → Box) (point : ι → Vec D)
    (key : Box × ℤ) (hkey : ∀ i ∈ s, geometricKey box point i = key)
    (hsep : (s : Set ι).Pairwise fun i j => 1 ≤ distSq (point i) (point j))
    (A B : Vec D) (haffine : ∀ i ∈ s, point i = fun d => A d + t i * B d) :
    s.card ≤ 2 := by
  apply affine_norm_band_card_le_two s t A B (key.2 : ℝ)
  · intro i hi j hj hij
    rw [← haffine i hi, ← haffine j hj]
    exact hsep hi hj hij
  · intro i hi
    have hb := geometricKey_band box point (hkey i hi)
    rwa [haffine i hi] at hb

theorem yGeometricKey_fiber_card_le_two {Box : Type uBox} [DecidableEq Box]
    {q D dilation k : ℕ} {H : ℝ} (hq : 0 < q)
    (hunit : Nat.Coprime dilation (q ^ D))
    (box : CyclicGroup q D → Box)
    (hbox : ∀ n n', box n = box n' → ∀ i,
      |yRep q D dilation n i - yRep q D dilation n' i| ≤ 2 * H)
    (hH : 0 ≤ H) (hsmall : 2 * (k : ℝ) * H < 1)
    (a d : CyclicGroup q D)
    (hinj : Function.Injective (fun j : Fin k => a + (j.val : CyclicGroup q D) * d))
    (key : Box × ℤ) :
    ((Finset.range k).filter fun j : ℕ =>
      yGeometricKey q D dilation box (a + (j : CyclicGroup q D) * d) = key).card ≤ 2 := by
  classical
  let J := (Finset.range k).filter fun j : ℕ =>
    yGeometricKey q D dilation box (a + (j : CyclicGroup q D) * d) = key
  let z : ℕ → Vec D := fun j => yRep q D dilation (a + (j : CyclicGroup q D) * d)
  have hJ : ∀ j ∈ J, j < k := fun j hj =>
    Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hkey : ∀ j ∈ J,
      yGeometricKey q D dilation box (a + (j : CyclicGroup q D) * d) = key :=
    fun j hj => (Finset.mem_filter.mp hj).2
  have hb : ∀ i ∈ J, ∀ j ∈ J, ∀ c, |z j c - z i c| ≤ 2 * H := by
    intro i hi j hj c
    have hi' : box (a + (i : CyclicGroup q D) * d) = key.1 :=
      congrArg Prod.fst (hkey i hi)
    have hj' : box (a + (j : CyclicGroup q D) * d) = key.1 :=
      congrArg Prod.fst (hkey j hj)
    exact hbox _ _ (hj'.trans hi'.symm) c
  have hint : ∀ i ∈ J, ∀ j ∈ J, ∀ l ∈ J, i < j → j < l → ∀ c,
      ∃ m : ℤ, ((l : ℝ) - j) * (z j c - z i c) -
        ((j : ℝ) - i) * (z l c - z j c) = (m : ℝ) := by
    intro i hi j hj l hl hij hjl c
    apply triple_integral_of_integer_errors
      (A := yRep q D dilation a c) (B := yRep q D dilation d c)
    intro n
    simpa only [z, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
  obtain ⟨A, B, hAB⟩ := exists_affine_of_small_box_vector J z hJ hH hsmall hb hint
  have hsep : (J : Set ℕ).Pairwise fun i j =>
      1 ≤ distSq (scaledYRep q D dilation (a + (i : CyclicGroup q D) * d))
        (scaledYRep q D dilation (a + (j : CyclicGroup q D) * d)) := by
    intro i hi j hj hij
    have hne : a + (i : CyclicGroup q D) * d ≠ a + (j : CyclicGroup q D) * d := by
      intro heq
      have hfin : (⟨i, hJ i hi⟩ : Fin k) = ⟨j, hJ j hj⟩ := hinj heq
      exact hij (congrArg Fin.val hfin)
    exact yRep_squared_separation hq hunit hne
  change J.card ≤ 2
  apply same_geometricKey_card_le_two J (fun j => (j : ℝ))
    (fun j => box (a + (j : CyclicGroup q D) * d))
    (fun j => scaledYRep q D dilation (a + (j : CyclicGroup q D) * d)) key
    hkey hsep (fun c => (q : ℝ) * A c) (fun c => (q : ℝ) * B c)
  intro j hj
  funext c
  change (q : ℝ) * z j c = (q : ℝ) * A c + (j : ℝ) * ((q : ℝ) * B c)
  rw [hAB j hj c]
  ring

theorem perturbationKey_fiber_card_le_two (mesh : AdaptiveMesh)
    {P e D dilation k : ℕ} (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (a d : CyclicGroup (P ^ e) D) (hd : d ≠ 0)
    (key : (Fin D → mesh.Label) × ℤ) :
    ((Finset.range k).filter fun j : ℕ =>
      perturbationKey mesh (P ^ e) D dilation
        (a + (j : CyclicGroup (P ^ e) D) * d) = key).card ≤ 2 := by
  apply yGeometricKey_fiber_card_le_two (pow_pos hP.pos e) hunit
    (secondBox mesh (P ^ e) D dilation) ?_ mesh.H_pos.le hsmall a d
    (prime_power_ap_injective_pow hP hk a d hd) key
  intro n n' h i
  exact secondBox_same_distance mesh (P ^ e) D dilation h i

/-- The same literal-key bound on the finite index type used by the
Bernoulli perturbation. This is only the bijection between `Fin k` and
`range k`; the geometric argument is reused unchanged. -/
theorem perturbationKey_fin_fiber_card_le_two (mesh : AdaptiveMesh)
    {P e D dilation k : ℕ} (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (a d : CyclicGroup (P ^ e) D) (hd : d ≠ 0)
    (key : (Fin D → mesh.Label) × ℤ) :
    (Finset.univ.filter fun j : Fin k =>
      perturbationKey mesh (P ^ e) D dilation
        (a + (j.val : CyclicGroup (P ^ e) D) * d) = key).card ≤ 2 := by
  classical
  have hcard :
      (Finset.univ.filter fun j : Fin k =>
        perturbationKey mesh (P ^ e) D dilation
          (a + (j.val : CyclicGroup (P ^ e) D) * d) = key).card =
      ((Finset.range k).filter fun j : ℕ =>
        perturbationKey mesh (P ^ e) D dilation
          (a + (j : CyclicGroup (P ^ e) D) * d) = key).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · intro i hi j hj hij
      exact Fin.ext hij
    · intro j hj
      refine ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  rw [hcard]
  exact perturbationKey_fiber_card_le_two mesh hP hk hunit hsmall a d hd key

end
end OAI.QuantitativeVanDerWaerden


