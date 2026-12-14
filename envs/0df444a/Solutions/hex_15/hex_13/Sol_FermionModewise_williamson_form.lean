-- Prove2me | solution 1 for FermionModewise.williamson_form
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:22:17.322078+00:00
-- url     : https://prove2.me/submissions/cb39d5da-c2ae-4978-8f7f-0bb2516f8c4a

import Mathlib
import Definitions.hex_b6.hex_c7.Def_FermionModewise_williamson

open Matrix

open FermionModewise

namespace P2M_1513e1d5

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma split_step (T : E →ₗ[ℝ] E) (hT : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y))
    (V : Submodule ℝ E) (hV : ∀ x ∈ V, T x ∈ V) (h2 : 2 ≤ finrank ℝ V) :
    ∃ e f : E, ∃ l : ℝ, e ∈ V ∧ f ∈ V ∧ ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧ 0 ≤ l ∧
      T e = l • f ∧ T f = -l • e := by
  by_cases hz : ∀ x ∈ V, T x = 0
  · let b := stdOrthonormalBasis ℝ V
    let i0 : Fin (finrank ℝ V) := ⟨0, by omega⟩
    let i1 : Fin (finrank ℝ V) := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    refine ⟨(b i0 : E), (b i1 : E), 0, (b i0).2, (b i1).2, ?_, ?_, ?_, le_refl _, ?_, ?_⟩
    · exact b.orthonormal.1 i0
    · exact b.orthonormal.1 i1
    · have := b.orthonormal.2 hne
      simpa using this
    · rw [hz _ (b i0).2]; simp
    · rw [hz _ (b i1).2]; simp
  · push Not at hz
    obtain ⟨x, hxV, hTx⟩ := hz
    set S : E →ₗ[ℝ] E := T ∘ₗ T with hSdef
    have hS : S.IsSymmetric := by
      intro u w
      simp only [S, LinearMap.comp_apply]
      rw [hT, hT u (T w), neg_neg]
    have hSV : ∀ y ∈ V, S y ∈ V := fun y hy => hV _ (hV y hy)
    have hS' := hS.restrict_invariant hSV
    set b := hS'.eigenvectorBasis (n := finrank ℝ V) rfl with hb
    set ev := hS'.eigenvalues (n := finrank ℝ V) rfl with hev
    have hSb : ∀ i, S (b i : E) = ev i • (b i : E) := by
      intro i
      have := hS'.apply_eigenvectorBasis (n := finrank ℝ V) rfl i
      have := congrArg Subtype.val this
      simp only [LinearMap.restrict_apply, Submodule.coe_smul] at this
      exact this
    have hex : ∃ i, ev i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : S x = 0 := by
        have hrep := hS'.eigenvectorBasis_apply_self_apply (n := finrank ℝ V) rfl ⟨x, hxV⟩
        have : (S.restrict hSV) ⟨x, hxV⟩ = 0 := by
          apply b.repr.injective
          ext i
          rw [hrep i]
          simp [← hev, hall i]
        have := congrArg Subtype.val this
        simpa using this
      apply hTx
      have : inner ℝ (T x) (T x) = 0 := by
        rw [hT x (T x)]
        have : T (T x) = 0 := h0
        rw [this, inner_zero_right, neg_zero]
      exact inner_self_eq_zero.mp this
    obtain ⟨i, hi⟩ := hex
    set v : E := (b i : E) with hv
    have hvV : v ∈ V := (b i).2
    have hv1 : ‖v‖ = 1 := b.orthonormal.1 i
    have hSv : T (T v) = ev i • v := hSb i
    have hvv : inner ℝ v v = 1 := by
      rw [real_inner_self_eq_norm_sq, hv1]; norm_num
    have hTvTv : inner ℝ (T v) (T v) = -ev i := by
      rw [hT v (T v), hSv, inner_smul_right, hvv, mul_one]
    have hneg : ev i < 0 := by
      have := real_inner_self_nonneg (x := T v)
      rw [hTvTv] at this
      exact lt_of_le_of_ne (by linarith) hi
    set σ := Real.sqrt (-ev i) with hσ
    have hσpos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
    have hσsq : σ * σ = -ev i := Real.mul_self_sqrt (by linarith)
    have hnTv : ‖T v‖ = σ := by
      have h1 : ‖T v‖ ^ 2 = σ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hTvTv, sq, hσsq]
      have := norm_nonneg (T v)
      nlinarith [sq_nonneg (‖T v‖ - σ), sq_nonneg (‖T v‖ + σ)]
    have hvTv : inner ℝ v (T v) = 0 := by
      have h := hT v v
      rw [real_inner_comm] at h
      linarith
    refine ⟨v, σ⁻¹ • T v, σ, hvV, V.smul_mem _ (hV v hvV), hv1, ?_, ?_, hσpos.le, ?_, ?_⟩
    · rw [norm_smul, hnTv, Real.norm_eq_abs, abs_inv, abs_of_pos hσpos, inv_mul_cancel₀ hσpos.ne']
    · rw [inner_smul_right, hvTv, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hσpos.ne', one_smul]
    · rw [map_smul, hSv, smul_smul]
      congr 1
      field_simp
      linarith


lemma main_ind (T : E →ₗ[ℝ] E) (hT : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y)) :
    ∀ d : ℕ, ∀ V : Submodule ℝ E, (∀ x ∈ V, T x ∈ V) → finrank ℝ V = 2 * d →
    ∃ e f : Fin d → E, ∃ l : Fin d → ℝ,
      (∀ i, e i ∈ V) ∧ (∀ i, f i ∈ V) ∧ (∀ i, ‖e i‖ = 1) ∧ (∀ i, ‖f i‖ = 1) ∧
      (∀ i j, inner ℝ (e i) (f j) = 0) ∧ (∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0) ∧
      (∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0) ∧ (∀ i, 0 ≤ l i) ∧
      (∀ i, T (e i) = l i • f i) ∧ (∀ i, T (f i) = -l i • e i) := by
  intro d
  induction d with
  | zero =>
    intro V _ _
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    simp
  | succ d ih =>
    intro V hV hd
    obtain ⟨e₀, f₀, l₀, he₀V, hf₀V, he₀, hf₀, hef₀, hl₀, hTe₀, hTf₀⟩ :=
      split_step T hT V hV (by omega)
    set U : Submodule ℝ E := Submodule.span ℝ {e₀, f₀} with hU
    set W : Submodule ℝ E := Uᗮ ⊓ V with hW
    have hUV : U ≤ V := by
      rw [hU, Submodule.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact he₀V
      · exact hf₀V
    have hli : LinearIndependent ℝ ![e₀, f₀] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 : inner ℝ e₀ (s • e₀ + t • f₀) = 0 := by rw [hst, inner_zero_right]
      have h2 : inner ℝ f₀ (s • e₀ + t • f₀) = 0 := by rw [hst, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hef₀,
        real_inner_self_eq_norm_sq, he₀] at h1
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, hef₀,
        real_inner_self_eq_norm_sq, hf₀] at h2
      constructor
      · simpa using h1
      · simpa using h2
    have hU2 : finrank ℝ U = 2 := by
      have := finrank_span_eq_card hli
      have hr : Set.range ![e₀, f₀] = {e₀, f₀} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h) <;> simp [← h]
        · rintro (h | h) <;> simp [h]
      rw [hr] at this
      rw [hU, this]
      simp
    have hWd : finrank ℝ W = 2 * d := by
      have := Submodule.finrank_add_inf_finrank_orthogonal hUV
      rw [hU2, hd] at this
      rw [hW]
      omega
    have memW : ∀ w, w ∈ W ↔ w ∈ V ∧ inner ℝ e₀ w = 0 ∧ inner ℝ f₀ w = 0 := by
      intro w
      rw [hW, Submodule.mem_inf, Submodule.mem_orthogonal]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1 e₀ (Submodule.subset_span (by simp)),
          h1 f₀ (Submodule.subset_span (by simp))⟩
      · rintro ⟨h2, h3, h4⟩
        refine ⟨?_, h2⟩
        intro u hu
        rw [hU, Submodule.mem_span_pair] at hu
        obtain ⟨a, c, rfl⟩ := hu
        rw [inner_add_left, inner_smul_left, inner_smul_left, h3, h4]
        simp
    have hWT : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      rw [memW] at hw ⊢
      obtain ⟨h2, h3, h4⟩ := hw
      refine ⟨hV w h2, ?_, ?_⟩
      · rw [real_inner_comm, hT, real_inner_comm, hTe₀, real_inner_smul_left, h4]; simp
      · rw [real_inner_comm, hT, real_inner_comm, hTf₀, real_inner_smul_left, h3]; simp
    obtain ⟨e', f', l', he'W, hf'W, he', hf', hef', hee', hff', hl', hTe', hTf'⟩ :=
      ih W hWT hWd
    have he'0 : ∀ i, inner ℝ e₀ (e' i) = 0 ∧ inner ℝ f₀ (e' i) = 0 := fun i =>
      ((memW _).mp (he'W i)).2
    have hf'0 : ∀ i, inner ℝ e₀ (f' i) = 0 ∧ inner ℝ f₀ (f' i) = 0 := fun i =>
      ((memW _).mp (hf'W i)).2
    refine ⟨Fin.cons e₀ e', Fin.cons f₀ f', Fin.cons l₀ l', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using he₀V
      · simpa using ((memW _).mp (he'W i)).1
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hf₀V
      · simpa using ((memW _).mp (hf'W i)).1
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using he₀
      · simpa using he' i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hf₀
      · simpa using hf' i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hef₀
      · simpa using (hf'0 j).1
      · simpa [real_inner_comm] using (he'0 i).2
      · simpa using hef' i j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simpa using (he'0 j).1
      · simpa [real_inner_comm] using (he'0 i).1
      · exact by simpa using hee' i j (fun h => hij (by rw [h]))
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simpa using (hf'0 j).2
      · simpa [real_inner_comm] using (hf'0 i).2
      · exact by simpa using hff' i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hl₀
      · simpa using hl' i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hTe₀
      · simpa using hTe' i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hTf₀
      · simpa using hTf' i

end P2M_1513e1d5

open P2M_1513e1d5

theorem solution {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hM : Mᵀ = -M) :
    ∃ O ∈ Matrix.orthogonalGroup (μ × Fin 2) ℝ, ∃ lam : μ → ℝ, (∀ i, 0 ≤ lam i) ∧
      O * M * Oᵀ = williamson lam := by
  set T : EuclideanSpace ℝ (μ × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (μ × Fin 2) :=
    Matrix.toEuclideanLin M with hTdef
  have hT : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y) := by
    intro x y
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    rw [conjTranspose_eq_transpose_of_trivial, hM] at h
    rw [← LinearMap.adjoint_inner_right, ← h]
    simp [T]
  have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (μ × Fin 2))) =
      2 * Fintype.card μ := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm]
  obtain ⟨e, f, l, -, -, he, hf, hef, hee, hff, hl, hTe, hTf⟩ :=
    main_ind T hT (Fintype.card μ) ⊤ (fun _ _ => Submodule.mem_top) hfin
  set σ := Fintype.equivFin μ with hσ
  set o : μ × Fin 2 → EuclideanSpace ℝ (μ × Fin 2) :=
    fun p => if p.2 = 0 then e (σ p.1) else f (σ p.1) with ho
  have ho0 : ∀ i, o (i, 0) = e (σ i) := fun i => by simp [o]
  have ho1 : ∀ i, o (i, 1) = f (σ i) := fun i => by simp [o]
  have horth : ∀ p q, inner ℝ (o p) (o q) = if p = q then 1 else 0 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b
      · simp only [Fin.zero_eta, ho0, if_true]
        rw [real_inner_self_eq_norm_sq, he]; norm_num
      · simp only [Fin.zero_eta, Fin.mk_one, ho0, ho1]
        rw [hef]; simp
      · simp only [Fin.zero_eta, Fin.mk_one, ho0, ho1]
        rw [real_inner_comm, hef]; simp
      · simp only [Fin.mk_one, ho1, if_true]
        rw [real_inner_self_eq_norm_sq, hf]; norm_num
    · have hσij : σ i ≠ σ j := fun h => hij (σ.injective h)
      have hne : ((i, a) : μ × Fin 2) ≠ (j, b) := fun h => hij (congrArg Prod.fst h)
      rw [if_neg hne]
      fin_cases a <;> fin_cases b
      · simp only [Fin.zero_eta, ho0]; exact hee _ _ hσij
      · simp only [Fin.zero_eta, Fin.mk_one, ho0, ho1]; exact hef _ _
      · simp only [Fin.zero_eta, Fin.mk_one, ho0, ho1]; rw [real_inner_comm]; exact hef _ _
      · simp only [Fin.mk_one, ho1]; exact hff _ _ hσij
  have hTo0 : ∀ j, T (o (j, 0)) = l (σ j) • o (j, 1) := fun j => by rw [ho0, ho1, hTe]
  have hTo1 : ∀ j, T (o (j, 1)) = -l (σ j) • o (j, 0) := fun j => by rw [ho0, ho1, hTf]
  set O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ := Matrix.of fun p r => o p r with hO
  have hOO : ∀ p q, (O * Oᵀ) p q = inner ℝ (o p) (o q) := by
    intro p q
    simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [mul_comm]
  have hOMO : ∀ p q, (O * M * Oᵀ) p q = inner ℝ (o p) (T (o q)) := by
    intro p q
    simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply]
    simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    ring
  refine ⟨O, ?_, fun i => l (σ i), fun i => hl _, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext p q
    rw [hOO, horth, Matrix.one_apply]
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [hOMO]
    simp only [williamson, Matrix.of_apply]
    fin_cases b
    · simp only [Fin.zero_eta]
      rw [hTo0, inner_smul_right, horth]
      by_cases hij : i = j
      · subst hij
        fin_cases a <;> simp [J2]
      · have hne : ∀ c : Fin 2, ((i, a) : μ × Fin 2) ≠ (j, c) :=
          fun c h => hij (congrArg Prod.fst h)
        simp [hij, hne]
    · simp only [Fin.mk_one]
      rw [hTo1, inner_smul_right, horth]
      by_cases hij : i = j
      · subst hij
        fin_cases a <;> simp [J2]
      · have hne : ∀ c : Fin 2, ((i, a) : μ × Fin 2) ≠ (j, c) :=
          fun c h => hij (congrArg Prod.fst h)
        simp [hij, hne]
