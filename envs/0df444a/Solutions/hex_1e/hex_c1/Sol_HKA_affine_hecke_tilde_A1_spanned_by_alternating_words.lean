-- Prove2me | solution 1 for HKA.affine_hecke_tilde_A1_spanned_by_alternating_words
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T11:46:21.150775+00:00
-- url     : https://prove2.me/submissions/c5777ca4-3963-4a8f-9457-86c438aac2d1

import Mathlib
import Definitions.hex_b6.hex_73.Def_HKA_AffineHeckeTildeA1

namespace HKA

variable (K : Type) [CommRing K] (q : Kˣ)

local notation "mkH" => Ideal.Quotient.mk (AffineHeckeTildeA1Relations K q)

lemma hka_smul (c : K) (a : FreeAlgebra K (Fin 2)) : mkH (c • a) = c • mkH a := by
  rw [Algebra.smul_def, map_mul]
  rfl

lemma hka_sq (i : Fin 2) :
    mkH (FreeAlgebra.ι K i) * mkH (FreeAlgebra.ι K i) =
      ((q : K) - 1) • mkH (FreeAlgebra.ι K i) + (q : K) • (1 : AffineHeckeTildeA1 K q) := by
  have hmem : FreeAlgebra.ι K i * FreeAlgebra.ι K i - ((q : K) - 1) • FreeAlgebra.ι K i
      - (q : K) • 1 ∈ AffineHeckeTildeA1Relations K q := by
    apply Ideal.subset_span
    refine ⟨_, ?_, 1, (mul_one _).symm⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  rw [map_sub, map_sub, map_mul, hka_smul, hka_smul, map_one] at h0
  rw [← sub_eq_zero, ← h0]; abel

lemma hka_smul' (c : K) (y : AffineHeckeTildeA1 K q) :
    c • y = mkH (algebraMap K (FreeAlgebra K (Fin 2)) c) * y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← hka_smul, Algebra.smul_def, map_mul]

lemma hka_comm (c : K) (y : AffineHeckeTildeA1 K q) :
    y * mkH (algebraMap K (FreeAlgebra K (Fin 2)) c) = mkH (algebraMap K (FreeAlgebra K (Fin 2)) c) * y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, Algebra.commutes]

/-- The span of the alternating words. -/
noncomputable def hkaS : Submodule K (AffineHeckeTildeA1 K q) :=
  Submodule.span K (Set.range (fun p : ℕ × Bool => altWord K q p.1 p.2))

lemma hka_word_mem (n : ℕ) (b : Bool) : altWord K q n b ∈ hkaS K q :=
  Submodule.subset_span ⟨(n, b), rfl⟩

lemma hka_T (b : Bool) : (if b then Ttilde0 K q else Ttilde1 K q) =
    mkH (FreeAlgebra.ι K (if b then 0 else 1)) := by cases b <;> rfl

lemma hka_step (b : Bool) (n : ℕ) (b' : Bool) :
    (if b then Ttilde0 K q else Ttilde1 K q) * altWord K q n b' ∈ hkaS K q := by
  cases n with
  | zero =>
    have : (if b then Ttilde0 K q else Ttilde1 K q) * altWord K q 0 b' = altWord K q 1 b := by
      simp [altWord]
    rw [this]; exact hka_word_mem K q 1 b
  | succ n =>
    by_cases hb : b' = b
    · subst hb
      have e : (if b' then Ttilde0 K q else Ttilde1 K q) * altWord K q (n + 1) b' =
          ((q : K) - 1) • altWord K q (n + 1) b' + (q : K) • altWord K q n (!b') := by
        simp only [altWord]
        rw [← mul_assoc, hka_T, hka_sq, add_mul, hka_smul', hka_smul', hka_smul', hka_smul',
          mul_one, mul_assoc]
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hka_word_mem K q _ _))
        (Submodule.smul_mem _ _ (hka_word_mem K q _ _))
    · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      have : (if b then Ttilde0 K q else Ttilde1 K q) * altWord K q (n + 1) (!b) =
          altWord K q (n + 2) b := by simp [altWord]
      rw [this]; exact hka_word_mem K q _ _

lemma hka_left (b : Bool) (y : AffineHeckeTildeA1 K q) (hy : y ∈ hkaS K q) :
    (if b then Ttilde0 K q else Ttilde1 K q) * y ∈ hkaS K q := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨n, b'⟩, rfl⟩ := hx; exact hka_step K q b n b'
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [hka_smul', ← mul_assoc, hka_comm, mul_assoc, ← hka_smul']
    exact Submodule.smul_mem _ _ hx

theorem hka_span (x : AffineHeckeTildeA1 K q) :
    x ∈ Submodule.span K (Set.range (fun p : ℕ × Bool => altWord K q p.1 p.2)) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices h : ∀ y ∈ hkaS K q, mkH a * y ∈ hkaS K q by
    have h1 := h 1 (hka_word_mem K q 0 true)
    rw [mul_one] at h1
    exact h1
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro y hy; rw [← hka_smul']; exact Submodule.smul_mem _ _ hy
  | grade1 i =>
    intro y hy
    fin_cases i
    · exact hka_left K q true y hy
    · exact hka_left K q false y hy
  | mul a b ha hb =>
    intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
  | add a b ha hb =>
    intro y hy; rw [map_add, add_mul]; exact Submodule.add_mem _ (ha y hy) (hb y hy)

end HKA

theorem solution (K : Type) [CommRing K] (q : Kˣ) (x : HKA.AffineHeckeTildeA1 K q) :
    x ∈ Submodule.span K (Set.range (fun p : ℕ × Bool => HKA.altWord K q p.1 p.2)) :=
  HKA.hka_span K q x
