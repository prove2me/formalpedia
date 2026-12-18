-- Prove2me | solution 1 for AntiSymCheap.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:42.327249+00:00
-- url     : https://prove2.me/submissions/90481c3f-67a2-456f-b6ac-967eee01eb98

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 11

arXiv:2610.06737v1, Lemma 11, p. 17.
-/

noncomputable section

open scoped Matrix BigOperators

open AntiSymCheap
open QAlgorithms QAlgorithms.Schur

private lemma rowPerm_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val) :
    rowPermutations μ = {1} := by
  ext π
  simp only [rowPermutations, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hπ
    ext i
    have h1 := hπ i
    have h2 : ((cellNumbering μ).symm (π i)).val.2 = ((cellNumbering μ).symm i).val.2 := by
      rw [h _ ((cellNumbering μ).symm (π i)).2, h _ ((cellNumbering μ).symm i).2]
    have h3 : (cellNumbering μ).symm (π i) = (cellNumbering μ).symm i :=
      Subtype.ext (Prod.ext h1 h2)
    have h4 := (cellNumbering μ).symm.injective h3
    simp [h4]
  · rintro rfl
    intro i
    rfl

private lemma colPerm_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val) :
    columnPermutations μ = Finset.univ := by
  ext π
  simp only [columnPermutations, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro i
  rw [h _ ((cellNumbering μ).symm (π i)).2, h _ ((cellNumbering μ).symm i).2]

private def sgnV' (m : ℕ) : Equiv.Perm (Fin m) → ℂ :=
  fun g => (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℂ)

private lemma sgnV_mul' {m : ℕ} (g h : Equiv.Perm (Fin m)) :
    sgnV' m (g * h) = sgnV' m g * sgnV' m h := by
  simp [sgnV', Equiv.Perm.sign_mul]

private lemma sgnV_inv' {m : ℕ} (g : Equiv.Perm (Fin m)) : sgnV' m g⁻¹ = sgnV' m g := by
  simp [sgnV']

private lemma sgnV_sq' {m : ℕ} (g : Equiv.Perm (Fin m)) : sgnV' m g * sgnV' m g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [sgnV', h]

private lemma young_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val) :
    youngRightOperator μ = Matrix.of fun g k => sgnV' m g * sgnV' m k := by
  ext g k
  simp only [youngRightOperator, Matrix.of_apply, rowPerm_oneCol' μ h, colPerm_oneCol' μ h,
    Finset.sum_singleton, mul_one]
  rw [Finset.sum_eq_single (k⁻¹ * g)]
  · rw [if_pos (by group)]
    have : sgnV' m (k⁻¹ * g) = sgnV' m g * sgnV' m k := by
      rw [sgnV_mul', sgnV_inv', mul_comm]
    rw [← this]
    rfl
  · intro b _ hb
    rw [if_neg]
    intro hg
    apply hb
    rw [hg]
    group
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma specht_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val) :
    spechtSpace μ = (ℂ ∙ (WithLp.toLp 2 (sgnV' m) : EuclideanSpace ℂ (Equiv.Perm (Fin m)))) := by
  unfold spechtSpace
  rw [young_oneCol' μ h]
  apply le_antisymm
  · rintro w ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ k, sgnV' m k * x k, ?_⟩
    ext g
    simp only [Matrix.toEuclideanLin_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.of_apply, PiLp.toLp_apply]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨WithLp.toLp 2 (Pi.single 1 1), ?_⟩
    ext g
    simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      PiLp.toLp_apply]
    rw [Finset.sum_eq_single 1]
    · simp [sgnV']
    · intro b _ hb
      simp [hb]
    · intro hm
      exact absurd (Finset.mem_univ _) hm

private lemma sgnV_ne_zero' (m : ℕ) :
    (WithLp.toLp 2 (sgnV' m) : EuclideanSpace ℂ (Equiv.Perm (Fin m))) ≠ 0 := by
  intro h0
  have := congrArg (fun v : EuclideanSpace ℂ (Equiv.Perm (Fin m)) => v 1) h0
  simp [sgnV'] at this

private lemma finrank_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val) :
    Module.finrank ℂ (spechtSpace μ) = 1 := by
  rw [specht_oneCol' μ h]
  exact finrank_span_singleton (sgnV_ne_zero' m)

private lemma normsq_sgnV' (m : ℕ) :
    ‖(WithLp.toLp 2 (sgnV' m) : EuclideanSpace ℂ (Equiv.Perm (Fin m)))‖ ^ 2 = (m.factorial : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have : ∀ g : Equiv.Perm (Fin m), ‖(WithLp.toLp 2 (sgnV' m) : EuclideanSpace ℂ (Equiv.Perm (Fin m))) g‖ ^ 2 = 1 := by
    intro g
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [sgnV', hg]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma spechtProj_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val)
    (g k : Equiv.Perm (Fin m)) :
    spechtProjection μ g k = sgnV' m g * sgnV' m k / (m.factorial : ℂ) := by
  unfold spechtProjection
  have key : ∀ (K K' : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin m))))
      [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
      ∀ w, K.starProjection w = K'.starProjection w := by
    intro K K' _ _ hKK' w
    subst hKK'
    rfl
  rw [Matrix.of_apply, key _ _ (specht_oneCol' μ h), Submodule.starProjection_singleton,
    normsq_sgnV', inner_smul_right]
  simp only [ket, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, mul_one, PiLp.toLp_apply]
  have hc : (starRingEnd ℂ) (sgnV' m k) = sgnV' m k := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign k) with hk | hk <;> simp [sgnV', hk]
  rw [hc]
  push_cast
  ring

private lemma spechtChar_oneCol' {m : ℕ} (μ : Partition m m) (h : IsOneColumn μ.val)
    (π : Equiv.Perm (Fin m)) : spechtCharacter μ π = sgnV' m π := by
  unfold spechtCharacter
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, leftRegular, Matrix.of_apply]
  rw [Finset.sum_congr rfl (g := fun g => spechtProjection μ (π⁻¹ * g) g) ?_]
  swap
  · intro g _
    rw [Finset.sum_eq_single (π⁻¹ * g)]
    · rw [if_pos (by group), one_mul]
    · intro b _ hb
      rw [if_neg (fun hg => hb (by rw [hg]; group)), zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  simp only [spechtProj_oneCol' μ h, sgnV_mul', sgnV_inv']
  have : ∀ g : Equiv.Perm (Fin m), sgnV' m π * sgnV' m g * sgnV' m g / (m.factorial : ℂ) =
      sgnV' m π / (m.factorial : ℂ) := by
    intro g
    rw [mul_assoc, sgnV_sq', mul_one]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  field_simp

private lemma mem_fix' {n : ℕ} {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ fixingOutside S ↔ ∀ i, i ∉ S → σ i = i := by
  simp [fixingOutside]

private lemma card_fix' {n : ℕ} (S : Finset (Fin n)) :
    (fixingOutside S).card = S.card.factorial := by
  classical
  have hset : fixingOutside S = Finset.univ.map
      ⟨(Equiv.Perm.ofSubtype : Equiv.Perm {x // x ∈ S} → Equiv.Perm (Fin n)),
        Equiv.Perm.ofSubtype_injective⟩ := by
    ext σ
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rw [mem_fix']
    constructor
    · intro h
      have h1 : ∀ x, σ x ∈ S ↔ x ∈ S := by
        intro x
        by_cases hx : x ∈ S
        · simp only [hx, iff_true]
          by_contra hσx
          have e : σ x = x := σ.injective (h (σ x) hσx)
          rw [e] at hσx
          exact hσx hx
        · simp [h x hx, hx]
      refine ⟨σ.subtypePerm h1, ?_⟩
      exact Equiv.Perm.ofSubtype_subtypePerm h1
        (fun x hx => by
          by_contra hxS
          exact hx (h x hxS))
    · rintro ⟨f, rfl⟩ i hi
      exact Equiv.Perm.ofSubtype_apply_of_not_mem f hi
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]

private lemma embed_inj' {n : ℕ} (S : Finset (Fin n)) : Function.Injective (embedPerm S) := by
  intro a b hab
  apply Equiv.Perm.extendDomainHom_injective (S.orderIsoOfFin rfl).toEquiv
  simpa [Equiv.Perm.extendDomainHom_apply, embedPerm] using hab

private lemma fix_eq_map' {n : ℕ} (S : Finset (Fin n)) :
    fixingOutside S = Finset.univ.map ⟨embedPerm S, embed_inj' S⟩ := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro σ hσ
    rw [Finset.mem_map] at hσ
    obtain ⟨τ, _, rfl⟩ := hσ
    rw [mem_fix']
    intro i hi
    exact Equiv.Perm.extendDomain_apply_not_subtype τ (S.orderIsoOfFin rfl).toEquiv hi
  · rw [card_fix', Finset.card_map, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma subsetIso_oneCol' (d : ℕ) {n : ℕ} (S : Finset (Fin n))
    (μ : Partition S.card S.card) (h : IsOneColumn μ.val) :
    subsetIsoProj d S μ = antiProjOn d S := by
  unfold subsetIsoProj antiProjOn
  rw [finrank_oneCol' μ h, fix_eq_map' S, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, spechtChar_oneCol' μ h, sgnV_inv']
  rw [Nat.cast_one, one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  simp [sgnV', signC, embedPerm, Equiv.Perm.sign_extendDomain]

private def oneColDiag (m : ℕ) : YoungDiagram where
  cells := (Finset.range m) ×ˢ {0}
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
      Finset.coe_singleton, Set.mem_singleton_iff] at hb ⊢
    obtain ⟨hb1, hb2⟩ := hb
    have h1 := hab.1
    have h2 := hab.2
    refine ⟨lt_of_le_of_lt h1 hb1, ?_⟩
    rw [hb2] at h2
    exact Nat.le_zero.1 h2

private lemma oneColDiag_mem (m : ℕ) (c : ℕ × ℕ) : c ∈ oneColDiag m ↔ c.1 < m ∧ c.2 = 0 := by
  show c ∈ (Finset.range m) ×ˢ ({0} : Finset ℕ) ↔ _
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_singleton]

private def oneColPart (m : ℕ) : Partition m m :=
  ⟨oneColDiag m, by
    constructor
    · show ((Finset.range m) ×ˢ ({0} : Finset ℕ)).card = m
      simp
    · by_contra hlt
      push Not at hlt
      have : (m, 0) ∈ oneColDiag m := YoungDiagram.mem_iff_lt_colLen.2 hlt
      rw [oneColDiag_mem] at this
      exact lt_irrefl _ this.1⟩

private lemma oneColPart_isOneColumn (m : ℕ) : IsOneColumn (oneColPart m).val := by
  intro b hb
  have : b ∈ oneColDiag m := hb
  rw [oneColDiag_mem] at this
  exact this.2

/-- Lemma 11 (p. 17): for every `|ψ⟩` on `n` qudits and every subset `S` of qudits,
`Π^S_anti|ψ⟩ = |ψ⟩` if and only if the qudits of `|ψ⟩` in `S` are in the
`(1, 1, …, 1)`-isotypic component. -/
theorem solution (d n : ℕ) (S : Finset (Fin n)) (ψ : Vec d n) :
    antiProjOn d S *ᵥ ψ = ψ ↔ InColumnIsotypic d S ψ  := by
  constructor
  · intro hψ
    refine ⟨oneColPart S.card, oneColPart_isOneColumn S.card, ?_⟩
    rw [subsetIso_oneCol' d S _ (oneColPart_isOneColumn S.card)]
    exact hψ
  · rintro ⟨μ, hμ, hψ⟩
    rw [← subsetIso_oneCol' d S μ hμ]
    exact hψ
