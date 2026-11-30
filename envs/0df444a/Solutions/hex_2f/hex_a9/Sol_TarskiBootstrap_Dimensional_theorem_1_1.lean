-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:37.499501+00:00
-- url     : https://prove2.me/submissions/8736fb0a-ca69-40b5-b91e-5ef77289b046

import Theorems.hex_a5.hex_0c.Thm_TarskiBootstrap_Dimensional_lemma_3_3
import Theorems.hex_78.hex_5b.Thm_TarskiBootstrap_Dimensional_lemma_3_4
import Theorems.hex_3d.hex_5a.Thm_TarskiBootstrap_Dimensional_lemma_3_5
import Theorems.hex_1f.hex_b9.Thm_TarskiBootstrap_Dimensional_lemma_3_7
import Theorems.hex_ab.hex_ce.Thm_TarskiBootstrap_Dimensional_perron_unit_vector
import Theorems.hex_89.hex_01.Thm_TarskiBootstrap_Dimensional_norm_submatrix_equiv

open scoped Matrix

open TarskiBootstrap.Dimensional

open scoped Classical

lemma TB_fixedPoint_spec {X : Type*} [Nonempty X] (f : X → X) (h : ∃ x, f x = x) :
    f (fixedPoint f) = fixedPoint f := by
  unfold fixedPoint
  rw [dif_pos h]
  exact h.choose_spec

lemma TB_fixedPoint_eq {X : Type*} [Nonempty X] (f : X → X) (h : ∃! x, f x = x) (y : X)
    (hy : f y = y) : fixedPoint f = y :=
  h.unique (TB_fixedPoint_spec f h.exists) hy

lemma TB_norm_empty {ι : Type*} [Fintype ι] {_i : DecidableEq ι} [IsEmpty ι] (M : Matrix ι ι ℝ) :
    ‖@Matrix.toEuclideanCLM ℝ ι _ _ _i M‖ = 0 := by
  have : Subsingleton (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := inferInstance
  rw [Subsingleton.elim (@Matrix.toEuclideanCLM ℝ ι _ _ _i M) 0, norm_zero]

lemma TB_norm_inst {ι : Type*} [Fintype ι] (i1 i2 : DecidableEq ι) (M : Matrix ι ι ℝ) :
    ‖@Matrix.toEuclideanCLM ℝ ι _ _ i1 M‖ = ‖@Matrix.toEuclideanCLM ℝ ι _ _ i2 M‖ := by
  cases Subsingleton.elim i1 i2; rfl

theorem solution {n k : ℕ+}
    (F : Set (Grid n k → Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (hA : IsAntichain (· ≤ ·) (possibleAnswers F))
    (lam δ : ℝ) (hδ : 0 < δ)
    (hwitness : ∃ Γ₀ : Matrix F F ℝ,
      NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀ ∧
      SpectralWitness (fun f : F => f.val) Γ₀ lam δ) (t : ℕ+) :
    (∀ g : chainFamily t (possibleAnswers F) F,
      Monotone g.val ∧ ∃! x, g.val x = x) ∧
    IsAntichain (· ≤ ·) (possibleAnswers (chainFamily t (possibleAnswers F) F)) ∧
    ∃ Γ' : Matrix (chainFamily t (possibleAnswers F) F)
                   (chainFamily t (possibleAnswers F) F) ℝ,
      NonnegativeAdversary
        (fun g : chainFamily t (possibleAnswers F) F => fixedPoint g.val) Γ' ∧
      SpectralWitness
        (fun g : chainFamily t (possibleAnswers F) F => g.val)
        Γ' ((t : ℝ) * lam) ((5 + 2 * Real.sqrt 2) * δ) := by
  obtain ⟨Γ₀, hΓ₀, hw⟩ := hwitness
  have h33 := lemma_3_3 t F (possibleAnswers F) hF hA subset_rfl
  obtain ⟨hinj, hmono, hfix⟩ := h33
  -- fixed point of a chained instance
  have hfixC : ∀ f : Fin (t : ℕ) → F,
      fixedPoint (chainOnFamily t (possibleAnswers F) F f) = fun i => fixedPoint (f i).val := by
    intro f
    have hu : ∃! x, chainOnFamily t (possibleAnswers F) F f x = x :=
      ⟨fun i => fixedPoint (f i).val, (hfix f _).2 rfl, fun y hy => (hfix f y).1 hy⟩
    exact TB_fixedPoint_eq _ hu _ ((hfix f _).2 rfl)
  have hpre : ∀ g : chainFamily t (possibleAnswers F) F,
      chainOnFamily t (possibleAnswers F) F (chainPreimage t (possibleAnswers F) F g) = g.val :=
    fun g => Classical.choose_spec g.property
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [← hpre g]
    set f := chainPreimage t (possibleAnswers F) F g
    exact ⟨hmono f, ⟨fun i => fixedPoint (f i).val, (hfix f _).2 rfl,
      fun y hy => (hfix f y).1 hy⟩⟩
  · rintro a ⟨g, rfl⟩ b ⟨h, rfl⟩ hne hle
    apply hne
    obtain ⟨f₁, hf₁⟩ := g.property
    obtain ⟨f₂, hf₂⟩ := h.property
    have e1 : fixedPoint g.val = fun i => fixedPoint (f₁ i).val := by rw [← hf₁]; exact hfixC f₁
    have e2 : fixedPoint h.val = fun i => fixedPoint (f₂ i).val := by rw [← hf₂]; exact hfixC f₂
    simp only at hle ⊢
    rw [e1, e2] at hle ⊢
    funext i
    by_contra hi
    exact hA ⟨f₁ i, rfl⟩ ⟨f₂ i, rfl⟩ hi (hle i)
  · -- the bijection between tuples and the image family
    let e : chainFamily t (possibleAnswers F) F ≃ (Fin (t : ℕ) → F) :=
      { toFun := chainPreimage t (possibleAnswers F) F
        invFun := fun f => ⟨chainOnFamily t (possibleAnswers F) F f, Set.mem_range_self f⟩
        left_inv := fun g => Subtype.ext (hpre g)
        right_inv := fun f => hinj (hpre _) }
    by_cases hne : Nonempty F
    · obtain ⟨v, hvnonneg, hvunit, hveigen⟩ :=
        perron_unit_vector Γ₀ hΓ₀.2.1 hΓ₀.1
      refine ⟨imageAdversary t (possibleAnswers F) F Γ₀ v, ?_, ?_⟩
      · exact (lemma_3_4 t F hF hA Γ₀ lam δ hδ hΓ₀ hw v hvnonneg hvunit hveigen).2.2
      · have himg : imageAdversary t (possibleAnswers F) F Γ₀ v =
            (tensorAdversary t Γ₀ v).submatrix e e := rfl
        refine ⟨?_, ?_⟩
        · have h1 := lemma_3_5 t F hF hA Γ₀ lam δ hδ hΓ₀ hw v hvnonneg hvunit hveigen
          have h2 := norm_submatrix_equiv (tensorAdversary t Γ₀ v) e
          rw [himg]
          convert h1 using 1
          rw [TB_norm_inst _ (fun a b => Subtype.instDecidableEq a b), h2]
        · intro x
          have hmask : imageAdversary t (possibleAnswers F) F Γ₀ v ⊙
              queryMask (fun g : chainFamily t (possibleAnswers F) F => g.val) x =
              (tensorAdversary t Γ₀ v ⊙
                queryMask (chainOnFamily t (possibleAnswers F) F) x).submatrix e e := by
            ext g h
            simp only [Matrix.hadamard_apply, Matrix.submatrix_apply, himg, queryMask, e,
              Equiv.coe_fn_mk, hpre]
            congr 1; split_ifs <;> rfl
          have h1 := lemma_3_7 t F hF hA Γ₀ lam δ hδ hΓ₀ hw v hvnonneg hvunit hveigen x
          have h2 := norm_submatrix_equiv (tensorAdversary t Γ₀ v ⊙
                queryMask (chainOnFamily t (possibleAnswers F) F) x) e
          rw [hmask]
          convert h1 using 1
          rw [TB_norm_inst _ (fun a b => Subtype.instDecidableEq a b), h2]
    · rw [not_nonempty_iff] at hne
      have : IsEmpty (Fin (t : ℕ) → F) := by
        have : Nonempty (Fin (t : ℕ)) := ⟨⟨0, t.pos⟩⟩
        infer_instance
      have : IsEmpty (chainFamily t (possibleAnswers F) F) := e.isEmpty
      refine ⟨0, ⟨fun f => isEmptyElim f, Matrix.isSymm_zero, fun f => isEmptyElim f⟩, ?_, ?_⟩
      · rw [TB_norm_empty]
        have h1 := hw.1
        rw [TB_norm_empty] at h1
        have : (0:ℝ) ≤ (t : ℝ) := by positivity
        nlinarith
      · intro x
        rw [TB_norm_empty]
        have : 0 ≤ 5 + 2 * Real.sqrt 2 := by positivity
        positivity
