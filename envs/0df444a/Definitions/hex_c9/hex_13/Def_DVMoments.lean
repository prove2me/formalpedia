-- Prove2me | Definitions.hex_c9.hex_13.Def_DVMoments
-- name    : DVMoments
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:04:19.788475+00:00
-- url     : https://prove2.me/theorems/c913d8c2-e51d-543f-ab0e-b9f54d1e62de
-- title:
--   Word expansions and the moment tail
-- statement:
--   Weighted words encode the terms in a trace moment. A graph on the positions records admissible matchings. Disjoint minors control the words that admit few matching patterns, and the resulting sum bounds the radial tail.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.MatchingReadout, Delayed.Proof.MaximalWord, Delayed.Proof.WordGraph, Delayed.Proof.GraphMatching.

import Definitions.hex_56.hex_db.Def_DVCounting
import Definitions.hex_e7.hex_22.Def_DVFrequency
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Preorder.Finite

section

/- Delayed.Proof.MatchingReadout -/
/-!
# Recovering a weighted matching from alternating pairings

Compare two matchings with the same opening positions, weights and
set of closing positions. At the first different closing position,
two rows are open in both matchings but close in the opposite order.
Their pairing changes by twice the product of their weights.
-/

set_option autoImplicit false
open Nonadditivity.Enumerator
open scoped Matrix

namespace Delayed.Proof

variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J] [Field K]

omit [Fintype J] in
/-- The first position where two assignments disagree. -/
theorem different_closings (f g : I → J) (hf : Function.Injective f)
    (hg : Function.Injective g) (hs : Set.range f = Set.range g) (h : f ≠ g) :
    ∃ i j, f i = g j ∧ f i < g i ∧ g j < f j := by
  classical
  let s := Finset.univ.filter fun i => f i ≠ g i
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s f hne
  have hne' := (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := (show f i ∈ Set.range g from hs ▸ Set.mem_range_self i)
  have hj' : f j ≠ f i := fun he => hne' ((congrArg g (hf he)).symm.trans hj).symm
  have hji : g j < f j := by
    rw [hj]
    exact lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hj]; exact hj'⟩)) hj'.symm
  refine ⟨i, j, hj.symm, ?_, hji⟩
  obtain ⟨l, hl⟩ := (show g i ∈ Set.range f from hs.symm ▸ Set.mem_range_self i)
  have hl' : f l ≠ g l := by
    intro he
    have hli := hg (he.symm.trans hl)
    exact hne' ((congrArg f hli).symm.trans hl)
  exact lt_of_le_of_ne ((hmin l (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hl'⟩)).trans_eq hl) hne'

/-- Rows are indexed by their openings. -/
def matchingRows (o f : I → J) (b : I → K) : Matrix I J K :=
  Matrix.of fun i j => (if o i = j then 1 else 0) + (if f i = j then b i else 0)

omit [Fintype I] in
private theorem matching_entry (o f : I → J) (b : I → K) (i j : I) :
    (matchingRows o f b * wordFormMatrix J K * (matchingRows o f b)ᵀ) i j =
      wordFormMatrix J K (o i) (o j) + b i * wordFormMatrix J K (f i) (o j) +
      (wordFormMatrix J K (o i) (f j) + b i * wordFormMatrix J K (f i) (f j)) * b j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, matchingRows, add_mul, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite]

theorem matching_readout (h₂ : (2 : K) ≠ 0) (o f g : I → J) (b : I → K)
    (hb : ∀ i, b i ≠ 0) (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : Set.range f = Set.range g) (ho : ∀ i, o i < f i) (ho' : ∀ i, o i < g i)
    (he : matchingRows o f b * wordFormMatrix J K * (matchingRows o f b)ᵀ =
      matchingRows o g b * wordFormMatrix J K * (matchingRows o g b)ᵀ) : f = g := by
  by_contra hn
  obtain ⟨i, j, hij, hi, hj⟩ := different_closings f g hf hg hs hn
  have e := congrArg (fun M : Matrix I I K => M i j) he
  rw [matching_entry, matching_entry] at e
  have h₁ := (ho' j).trans_eq hij.symm
  have h₂' := (ho i).trans_eq hij
  have h₃ := hij.trans_lt hj
  have h₄ := hij.symm.trans_lt hi
  have h₅ := h₁.trans hi
  have h₆ := (ho i).trans h₃
  simp only [wordFormMatrix, Matrix.of_apply, h₁.not_gt, h₁, h₂', h₃, h₄, h₄.not_gt,
    h₅.not_gt, h₅, h₆, if_false, if_true] at e
  exact (mul_ne_zero (mul_ne_zero h₂ (hb i)) (hb j)) (by linear_combination e)

end Delayed.Proof

end

section

/- Delayed.Proof.MaximalWord -/
/-!
# Completing an isotropic space of zero-sum words

In length `2*k` every such space extends to one of dimension `k`.
For a maximal extension of dimension `r`, the zero-sum equation
and the pairings with the extension give at most `r + 1` constraints.
-/

open Nonadditivity.Enumerator Submodule

namespace Delayed.Proof

variable {K : Type*} [Field K] {k : ℕ}

private theorem word_isAlt :
    (wordFormMatrix (Fin (2 * k)) K).toBilin'.IsAlt := by
  intro x
  rw [wordFormMatrix_eval]
  simp [mul_comm]

/-- A maximal zero-sum isotropic space contains every zero-sum word
orthogonal to it. This forces the space to have half the ambient dimension. -/
theorem maximal_word (M : Submodule K (Fin (2 * k) → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix (Fin (2 * k)) K).toBilin' x y = 0) :
    ∃ L : Submodule K (Fin (2 * k) → K), M ≤ L ∧ Module.finrank K L = k ∧
      (∀ x ∈ L, ∑ i, x i = 0) ∧
      (∀ x ∈ L, ∀ y ∈ L, (wordFormMatrix (Fin (2 * k)) K).toBilin' x y = 0) := by
  let B := (wordFormMatrix (Fin (2 * k)) K).toBilin'
  let family := {L : Submodule K (Fin (2 * k) → K) | M ≤ L ∧
    (∀ x ∈ L, ∑ i, x i = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, B x y = 0)}
  have upper (L) (hL : L ∈ family) : Module.finrank K L ≤ k := by
    have h := isotropic_word_dimension L hL.2.1 hL.2.2
    rw [Fintype.card_fin] at h
    omega
  have fin : ((fun L : Submodule K (Fin (2 * k) → K) => Module.finrank K L) '' family).Finite := by
    apply (Set.finite_Iic k).subset
    rintro _ ⟨L, hL, rfl⟩
    exact upper L hL
  obtain ⟨L, hL, hmax⟩ := Set.Finite.exists_maximalFor' _ family fin
    ⟨M, le_rfl, hclosed, hisotropic⟩
  refine ⟨L, hL.1, le_antisymm (upper L hL) ?_, hL.2⟩
  let S : (Fin (2 * k) → K) →ₗ[K] K :=
    { toFun := fun x => ∑ i, x i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  let F := S.prod (L.dualRestrict.comp B)
  have hker : LinearMap.ker F ≤ L := by
    intro x hx
    have hz : ∑ i, x i = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have hp (y) (hy : y ∈ L) : B x y = 0 :=
      congrArg (fun z : K × Module.Dual K L => z.2 ⟨y, hy⟩) (LinearMap.mem_ker.mp hx)
    let T := L ⊔ K ∙ x
    have hT : T ∈ family := by
      refine ⟨hL.1.trans le_sup_left, ?_, ?_⟩
      · intro v hv
        obtain ⟨y, hy, u, hu, rfl⟩ := mem_sup.mp hv
        obtain ⟨s, rfl⟩ := mem_span_singleton.mp hu
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hL.2.1 y hy, hz]
      · intro v hv w hw
        obtain ⟨y, hy, u, hu, rfl⟩ := mem_sup.mp hv
        obtain ⟨s, rfl⟩ := mem_span_singleton.mp hu
        obtain ⟨z, hz, u, hu, rfl⟩ := mem_sup.mp hw
        obtain ⟨t, rfl⟩ := mem_span_singleton.mp hu
        have ha : B.IsAlt := word_isAlt
        have hyx : B y x = 0 := ha.isRefl x y (hp y hy)
        simp [hL.2.2 y hy z hz, hp z hz, hyx, ha x]
    have he : L = T := Submodule.eq_of_le_of_finrank_le le_sup_left
      (hmax hT (Submodule.finrank_mono le_sup_left))
    exact he.ge ((le_sup_right : K ∙ x ≤ T) (mem_span_singleton_self x))
  have hr := (LinearMap.range F).finrank_le
  rw [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq] at hr
  have hd := F.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  have hk := Submodule.finrank_mono hker
  omega

end Delayed.Proof

end

section

/- Delayed.Proof.WordGraph -/
/-!
# Graph coordinates of a maximal word space

The two disjoint information sets give linear isomorphisms onto
the same coordinate space. Their transition matrix parametrizes
all words. The original positions remain available for computing
the alternating form.
-/

set_option autoImplicit false
open Nonadditivity.Enumerator Finset
open scoped Matrix

namespace Delayed.Proof

variable {K : Type} [Field K] {k : ℕ}

private theorem word_projection (M : Submodule K (Fin (2*k) → K))
    (hd : Module.finrank K M = k) (B : Finset (Fin (2*k)))
    (hb : Function.Bijective (fun (x : M) (i : B) => x.val i)) :
    ∃ (f : Fin k → Fin (2*k)) (e : M ≃ₗ[K] (Fin k → K)),
      Function.Injective f ∧ (∀ i, f i ∈ B) ∧ (∀ x i, e x i = x.val (f i)) := by
  let P : M →ₗ[K] (B → K) := {
    toFun := fun x i => x.val i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let E := LinearEquiv.ofBijective P hb
  have he : B.card = k := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using! E.finrank_eq.symm.trans hd
  let v := B.orderIsoOfFin he
  let U : M →ₗ[K] (Fin k → K) := {
    toFun := fun x i => E x (v i)
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }
  have hu : Function.Bijective U := (v.toEquiv.arrowCongr (Equiv.refl K)).symm.bijective.comp
    E.bijective
  exact ⟨_, LinearEquiv.ofBijective U hu, Subtype.val_injective.comp v.injective,
    fun i => (v i).property, fun _ _ => rfl⟩

theorem word_graph (M : Submodule K (Fin (2*k) → K))
    (hd : Module.finrank K M = k) (hc : ∀ x ∈ M, ∑ i, x i = 0)
    (hi : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix (Fin (2*k)) K).toBilin' x y = 0) :
    ∃ (l r : Fin k → Fin (2*k)) (e : (Fin k → K) ≃ₗ[K] M) (A : Matrix (Fin k) (Fin k) K),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      Function.Bijective A.mulVec ∧ (∀ x i, (e x).val (l i) = x i) ∧
      (∀ x i, (e x).val (r i) = (A *ᵥ x) i) := by
  obtain ⟨L, R, hdis, _, hL, hR⟩ := isotropic_word_information_sets M hc hi
  obtain ⟨l, E, hl, hl', he⟩ := word_projection M hd L hL
  obtain ⟨r, F, hr, hr', hf⟩ := word_projection M hd R hR
  let U := E.symm.trans F
  let A := LinearMap.toMatrix' U.toLinearMap
  have hu (x : Fin k → K) : A *ᵥ x = U x := LinearMap.toMatrix'_mulVec _ _
  refine ⟨l, r, E.symm, A, hl, hr, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact disjoint_left.mp hdis (hl' i) (h.symm ▸ hr' j)
  · rw [show A.mulVec = ⇑U from funext hu]
    exact U.bijective
  · intro x i
    rw [← he, E.apply_symm_apply]
  · intro x i
    rw [hu, ← hf]
    rfl

theorem coord_partition (l r : Fin k → Fin (2*k)) (hl : Function.Injective l)
    (hr : Function.Injective r) (h : ∀ i j, l i ≠ r j) :
    Function.Bijective (Sum.elim l r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [two_mul]⟩
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (hl he)
  · exact (h i j he).elim
  · exact (h j i he.symm).elim
  · exact congrArg Sum.inr (hr he)

end Delayed.Proof

end

section

/- Delayed.Proof.GraphMatching -/
/-!
# From a monomial approximation to matched word positions

Use the input coordinate assigned to each output row as the index
of a basis vector. Then the error on the word matrix is a row
permutation of the transposed error on the transition matrix,
extended by zeros at the input positions.
-/

set_option autoImplicit false
open Submodule
open scoped Matrix

namespace Delayed.Proof

variable {K : Type} [Field K] {k : ℕ}

theorem graph_matching (M : Submodule K (Fin (2*k) → K))
    (l r : Fin k → Fin (2*k)) (e : (Fin k → K) ≃ₗ[K] M) (A : Matrix (Fin k) (Fin k) K)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (he : ∀ x i, (e x).val (l i) = x i) (hf : ∀ x i, (e x).val (r i) = (A *ᵥ x) i)
    (σ : Fin k ≃ Fin k) (b : Fin k → K) :
    ∃ G : Matrix (Fin k) (Fin (2*k)) K, span K (Set.range G.row) = M ∧
      (matchingRows (l ∘ σ) r b - G).rank ≤
        (Matrix.of (fun i => b i • Pi.single (σ i) 1) - A).rank := by
  let G := Matrix.of fun i => (e (Pi.single (σ i) 1)).val
  let N : Matrix (Fin k) (Fin k) K := Matrix.of (fun i => b i • Pi.single (σ i) 1)
  let C : Matrix (Fin k) (Fin (2*k)) K := Matrix.of fun i j => if r i = j then 1 else 0
  let F := (N - A)ᵀ.submatrix σ id
  refine ⟨G, ?_, ?_⟩
  · let basis := ((Pi.basisFun K (Fin k)).map e).reindex σ.symm
    have eq : G.row = M.subtype ∘ basis := by
      funext i
      simp [G, basis, Matrix.row, Pi.basisFun_apply]
      rfl
    rw [eq, Set.range_comp, ← map_span, basis.span_eq, map_subtype_top]
  have diff : matchingRows (l ∘ σ) r b - G = F * C := by
    ext i j
    obtain ⟨a | a, rfl⟩ := (coord_partition l r hl hr hd).2 j
    · simp [matchingRows, G, he, hl.eq_iff, Pi.single_apply, Matrix.mul_apply, C, hd, eq_comm]
    · have neq (t) : r a ≠ l t := (hd t a).symm
      simp [matchingRows, G, hf, neq, hr.eq_iff, Matrix.mul_apply, C, F, N, Pi.single_apply,
        σ.injective.eq_iff, Matrix.mulVec_single, eq_comm]
      split <;> simp_all
  rw [diff]
  exact (Matrix.rank_mul_le_left F C).trans (((N-A)ᵀ.rank_submatrix_le σ id).trans_eq
    (N-A).rank_transpose)

end Delayed.Proof

end

section

/- Delayed.Proof.ZeroWeight -/
/-!
# Two generating functions for the number of zero coordinates

On the selected rows S the tilt doubles the weight of a zero.
Its mean is bounded using the simultaneous zero probabilities
on subsets. The inverse tilt factors under a product law.
-/

set_option autoImplicit false
open Finset

namespace Delayed.Proof

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [Zero K] [DecidableEq K]

noncomputable def zeroWeight (S : Finset I) (x : I → K) : ℝ :=
  ∏ i ∈ S, (1 + if x i = 0 then (1 : ℝ) else 0)

omit [Fintype I] [DecidableEq I] [Fintype K] in
theorem zeroWeight_pos (S : Finset I) (x : I → K) : 0 < zeroWeight S x :=
  prod_pos fun _ _ => by split <;> norm_num

theorem zeroWeight_mean {k : ℕ} (F : (Fin k → K) → Fin k → K) (S : Finset (Fin k)) (μ : K → ℝ) (r : ℝ)
    (h : ∀ J ⊆ S, (∑ x : Fin k → K, if ∀ i ∈ J, F x i = 0 then ∏ l, μ (x l) else 0) ≤
      r ^ J.card) :
    (∑ x : Fin k → K, (∏ l, μ (x l)) * zeroWeight S (F x)) ≤ (1+r)^S.card := by
  unfold zeroWeight
  simp_rw [prod_one_add, prod_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm, ← prod_const (s := S), prod_one_add]
  apply sum_le_sum
  intro J hJ
  rw [prod_const]
  exact h J (mem_powerset.mp hJ)

theorem zeroWeight_inverse (S : Finset I) (μ : K → ℝ) (hμ : ∑ z, μ z = 1) :
    (∑ x : I → K, (∏ l, μ (x l)) / zeroWeight S x) = (1-μ 0/2)^S.card := by
  let f (i : I) (z : K) := μ z / (if i ∈ S then 1 + (if z = 0 then (1 : ℝ) else 0) else 1)
  have site (i : I) : ∑ z, f i z = if i ∈ S then 1-μ 0/2 else 1 := by
    by_cases hi : i ∈ S
    · have eq (z : K) : f i z = μ z - if z = 0 then μ 0/2 else 0 := by
        by_cases hz : z = 0
        · subst z
          simp [f, hi]
          ring
        · simp [f, hi, hz]
      simp_rw [eq]
      rw [sum_sub_distrib, hμ, if_pos hi]
      simp
    · simp [f, hi, hμ]
  have fact (x : I → K) : (∏ l, μ (x l)) / zeroWeight S x = ∏ i, f i (x i) := by
    unfold zeroWeight f
    rw [prod_div_distrib, prod_ite_mem_eq]
  simp_rw [fact]
  rw [← Fintype.prod_sum]
  simp_rw [site]
  rw [prod_ite_mem_eq, prod_const]

end Delayed.Proof

end

section

/- Delayed.Proof.TiltLoss -/
/-!
# Loss in the Hamming enumerator from two disjoint minors

Insert opposite powers of the zero weight before Cauchy–Schwarz.
The two marginal bounds give an elementary rational loss per row.
-/

set_option autoImplicit false
open Finset

namespace Delayed.Proof

variable {K : Type} [Fintype K] [DecidableEq K] [Zero K] {k : ℕ}

theorem tilt_loss (F : (Fin k → K) → Fin k → K) (hF : Function.Bijective F)
    (S : Finset (Fin k)) (g μ : K → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hg : ∀ z, g z ^ 2 = H * μ z) (hn : ∀ z, 0 ≤ μ z) (hμ : ∑ z, μ z = 1)
    (hm : 49/100 ≤ μ 0)
    (hc : ∀ J ⊆ S, (∑ x : Fin k → K, if ∀ i ∈ J, F x i = 0 then ∏ l, μ (x l) else 0) ≤
      (27/100 : ℝ) ^ J.card) :
    (∑ x : Fin k → K, (∏ i, g (x i)) * ∏ i, g (F x i)) ≤ H^k * (49/50 : ℝ)^S.card := by
  let a (x : Fin k → K) := ∏ i, g (x i)
  let z (x : Fin k → K) := Real.sqrt (zeroWeight S (F x))
  have az (x : Fin k → K) : 0 < z x := Real.sqrt_pos.mpr (zeroWeight_pos _ _)
  have zz (x : Fin k → K) : z x ^ 2 = zeroWeight S (F x) :=
    Real.sq_sqrt (zeroWeight_pos _ _).le
  have aa (x : Fin k → K) : a x ^ 2 = H^k * ∏ l, μ (x l) := by
    unfold a
    rw [← prod_pow]
    simp only [hg, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  let f x := a x * z x
  let h x := a (F x) / z x
  have hf : (∑ x, f x ^ 2) ≤ H^k * (127/100 : ℝ)^S.card := by
    have eq (x) : f x ^ 2 = H^k * ((∏ l, μ (x l)) * zeroWeight S (F x)) := by
      unfold f
      rw [mul_pow, zz, aa, mul_assoc]
    simp_rw [eq]
    rw [← mul_sum, show (127/100 : ℝ) = 1+27/100 by norm_num]
    exact mul_le_mul_of_nonneg_left (zeroWeight_mean F S μ _ hc) (by positivity)
  have hh : (∑ x, h x ^ 2) ≤ H^k * (151/200 : ℝ)^S.card := by
    let v (y : Fin k → K) := (∏ l, μ (y l)) / zeroWeight S y
    have eq (x) : h x ^ 2 = H^k * v (F x) := by
      unfold h v
      rw [div_pow, zz, aa, mul_div_assoc]
    simp_rw [eq]
    rw [← mul_sum, show (∑ x, v (F x)) = ∑ y, v y from (Equiv.ofBijective F hF).sum_comp v]
    unfold v
    rw [zeroWeight_inverse S μ hμ]
    have hle : μ 0 ≤ 1 := by
      rw [← hμ]
      exact single_le_sum (f := μ) (fun z _ => hn z) (mem_univ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hle])
      (by linarith only [hm]) _) (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq univ f h
  have eq (x) : f x * h x = a x * a (F x) := by
    unfold f h
    field_simp [(az x).ne']
  simp_rw [eq] at cs
  apply le_of_sq_le_sq _ (by positivity)
  apply cs.trans
  apply (mul_le_mul hf hh (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans
  rw [mul_mul_mul_comm, ← sq, ← mul_pow, mul_pow (H ^ k), ← pow_mul (49/50 : ℝ), Nat.mul_comm S.card, pow_mul (49/50 : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    (sq_nonneg _)

end Delayed.Proof

end

section

/- Delayed.Proof.WordLaw -/
/-!
# The one-coordinate law in the doubled moment

The same H normalizes the squared weights and appears in the
collision estimate. For the square-root interval the law has
an atom of mass at least 0.49 and collision probability at most 0.27.
-/

set_option autoImplicit false
open Nonadditivity Finset

namespace Delayed.Proof

variable {K : Type} [Zero K] [DecidableEq K]

noncomputable def symbolWeight (w : ℝ) (x : K) : ℝ := if x = 0 then 1 else w

theorem prod_symbolWeight {I : Type} [Fintype I] (w : ℝ) (x : I → K) :
    (∏ i, symbolWeight w (x i)) = w ^ (univ.filter (fun i => x i ≠ 0)).card := by
  rw [← prod_const, prod_filter]
  exact prod_congr rfl fun i _ => by simp [symbolWeight]

variable [Fintype K]

theorem sum_symbolWeight (w : ℝ) (n : ℕ) :
    (∑ z : K, symbolWeight w z ^ n) = 1 + ((Fintype.card K : ℝ)-1) * w^n := by
  have he (x : K) : symbolWeight w x ^ n = w^n + if x = 0 then 1-w^n else 0 := by
    by_cases hx : x = 0 <;> simp [symbolWeight, hx]
  simp_rw [he]
  rw [sum_add_distrib]
  simp
  ring

theorem word_law (K : Type) [Zero K] [DecidableEq K] [Fintype K] (w : ℝ)
    (hp : 40000 ≤ Fintype.card K)
    (hl : 0.99 ≤ ((Fintype.card K : ℝ)-1)*w^2)
    (hu : ((Fintype.card K : ℝ)-1)*w^2 ≤ 1.02) :
    let H := 1+((Fintype.card K : ℝ)-1)*w^2
    ∃ μ : K → ℝ, (∀ z, symbolWeight w z ^ 2 = H*μ z) ∧
      (∀ z, 0 ≤ μ z) ∧ (∑ z, μ z = 1) ∧ 49/100 ≤ μ 0 ∧ ∑ z, μ z ^ 2 ≤ 27/100 := by
  intro H
  have hH : 1.99 ≤ H := by unfold H; linarith
  have hpos : 0 < H := by linarith
  let μ (z : K) := symbolWeight w z ^ 2 / H
  refine ⟨μ, fun z => (mul_div_cancel₀ _ hpos.ne').symm,
    fun z => div_nonneg (sq_nonneg _) hpos.le, ?_, ?_, ?_⟩
  · unfold μ
    rw [← sum_div, sum_symbolWeight]
    exact div_self hpos.ne'
  · rw [le_div_iff₀ hpos]
    simp only [symbolWeight, if_true, one_pow]
    unfold H
    linarith
  · have hp' : (40000 : ℝ) ≤ Fintype.card K := by exact_mod_cast hp
    have hw : w^2 ≤ 1/100 := by
      nlinarith only [hu, mul_le_mul_of_nonneg_right hp' (sq_nonneg w)]
    have hfour := mul_le_mul hu hw (sq_nonneg w) (by norm_num)
    unfold μ
    simp_rw [div_pow, ← pow_mul]
    rw [← sum_div, sum_symbolWeight, div_le_iff₀ (by positivity)]
    nlinarith only [hfour, pow_le_pow_left₀ (by norm_num) hH 2]

theorem moment_weight_lower {p : ℕ} (Q : QualitativeParameters.Bounds p) (hp : 40000 ≤ p) :
    0.99 ≤ Q.k * Q.u ^ 2 := by
  have hp' : (40000 : ℝ) ≤ p := by exact_mod_cast hp
  have hr : Q.root ^ 2 ≤ p := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
  have ht : 200 * Q.root ≤ p := by
    nlinarith only [hr, hp', sq_nonneg (Q.root - 200)]
  have h : 0.99 * (Q.root^2 * Q.k) ≤ ((p:ℝ)-Q.root)^2 := by
    have hk : Q.k ≤ (p : ℝ) := by rw [Q.k_eq]; linarith
    have e : (199/200 : ℝ)*p ≤ (p:ℝ) - Q.root := by linarith
    nlinarith only [mul_le_mul hr hk Q.kpos.le (Nat.cast_nonneg p),
      pow_le_pow_left₀ (by positivity) e 2, sq_nonneg (p:ℝ)]
  rw [Q.u_eq, ← Q.k_eq, div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀
    (mul_pos (pow_pos Q.root_pos _) (pow_pos Q.kpos _))]
  nlinarith only [mul_le_mul_of_nonneg_left h Q.kpos.le]

end Delayed.Proof

end

section

/- Delayed.Proof.JointMinor -/
/-!
# A common parameter for the weight loss and the matching error

Apply both estimates to the same pair of invertible minors. The
maximality condition is needed only for the approximation estimate.
-/

set_option autoImplicit false
open Finset
open scoped Matrix

namespace Delayed.Proof

theorem joint_minor {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) (ha : Function.Bijective A.mulVec) (w : ℝ)
    (hp : 40000 ≤ Fintype.card K)
    (hl : 0.99 ≤ ((Fintype.card K : ℝ)-1)*w^2)
    (hu : ((Fintype.card K : ℝ)-1)*w^2 ≤ 1.02) :
    let H := 1 + ((Fintype.card K : ℝ)-1)*w^2
    ∃ (t : ℕ) (σ : Fin k ≃ Fin k) (b : Fin k → K), t ≤ k ∧
      (∀ i, b i ≠ 0) ∧ (Matrix.of (fun i => b i • Pi.single (σ i) 1) - A).rank ≤ 6*t ∧
      (∑ x : Fin k → K, (∏ i, symbolWeight w (x i)) * ∏ i, symbolWeight w ((A *ᵥ x) i))
        ≤ H^k * (49/50 : ℝ)^t := by
  intro H
  obtain ⟨S, B, D, hd, _, _, hb, hc, L, hL, h⟩ := double_minor A
  obtain ⟨σ, b, hpos, hr⟩ := near_monomial A ha L h
  obtain ⟨μ, hw, hn, ht, hm, hs⟩ := word_law K w hp hl hu
  refine ⟨S.card, σ, b, by simpa using! card_le_univ S, hpos, by omega, ?_⟩
  refine tilt_loss A.mulVec ha S (symbolWeight w) μ H (by unfold H; linarith)
    hw hn ht hm ?_
  intro J hj
  exact (minor_collision A S B D hd hb hc μ hn ht J hj).trans
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) hs _)

end Delayed.Proof

end

section

/- Delayed.Proof.MatchingCount -/
/-!
# Recording a matching near an isotropic matrix

Write M for the matching and G for the isotropic matrix. Factor
M − G = A B through u coordinates. In addition to these factors
we only need B Λ Mᵀ to recover the matching pairings. This gives
4ku field entries when the word has length 2k. The row sums of
A B determine the weights because G has zero row sums.
-/

set_option autoImplicit false
open Nonadditivity.Enumerator
open scoped Matrix

namespace Delayed.Proof

variable {I J K : Type} [Fintype J] [LinearOrder J] [Field K]

omit [Fintype J] in
private theorem word_skew : (wordFormMatrix J K)ᵀ = -wordFormMatrix J K := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [wordFormMatrix, h, h.not_gt]
  · simp [wordFormMatrix, h]
  · simp [wordFormMatrix, h, h.not_gt]

/-- Recover the pairings from the error D and its pairings with M. -/
theorem matching_gram (G M D : Matrix I J K) (h : M - G = D)
    (hi : G * wordFormMatrix J K * Gᵀ = 0) :
    let L := wordFormMatrix J K
    let H := D * L * Mᵀ
    M * L * Mᵀ = H - Hᵀ - D * L * Dᵀ := by
  intro L H
  have ht : Hᵀ = -(M * L * Dᵀ) := by
    unfold H L
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, word_skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [ht, sub_neg_eq_add]
  unfold H L
  subst D
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hi]
  abel

variable [Fintype I] [DecidableEq I] [Fintype K]

/-- For a fixed set of openings and a fixed set of closings, count any
family of distinct isotropic matrices admitting such approximations. -/
theorem matching_count {T : Type} [Fintype T] (u : ℕ) (h₂ : (2 : K) ≠ 0)
    (o : I → J) (f : T → I → J) (b : T → I → K) (G : T → Matrix I J K)
    (hb : ∀ t i, b t i ≠ 0) (hf : ∀ t, Function.Injective (f t))
    (hs : ∀ t t', Set.range (f t) = Set.range (f t')) (ho : ∀ t i, o i < f t i)
    (hg : Function.Injective G) (hi : ∀ t, G t * wordFormMatrix J K * (G t)ᵀ = 0)
    (hz : ∀ t i, ∑ j, G t i j = 0)
    (hr : ∀ t, (matchingRows o (f t) (b t) - G t).rank ≤ u) :
    Fintype.card T ≤ Fintype.card K ^
      (u * (Fintype.card J + 2 * Fintype.card I)) := by
  let L := wordFormMatrix J K
  let M (t : T) := matchingRows o (f t) (b t)
  choose A B h using fun t => low_rank_factor (M t - G t) (hr t)
  let C (t : T) := B t * L * (M t)ᵀ
  let code (t : T) := (A t, B t, C t)
  have weights (t : T) (i : I) : 1 + b t i = ∑ j, (A t * B t) i j := by
    rw [← h t]
    simp [M, matchingRows, Finset.sum_sub_distrib, hz, Finset.sum_add_distrib]
  have recov (t : T) : M t * L * (M t)ᵀ =
      A t * C t - (A t * C t)ᵀ - (A t * B t) * L * (A t * B t)ᵀ := by
    simpa only [L, C, Matrix.mul_assoc] using! matching_gram (G t) (M t) _ (h t) (hi t)
  have inj : Function.Injective code := by
    intro s t e
    simp only [code, Prod.mk.injEq] at e
    obtain ⟨ea, ed, ec⟩ := e
    have eb : b s = b t := by
      funext i
      suffices he : 1 + b s i = 1 + b t i from add_left_cancel he
      rw [weights, weights, ea, ed]
    have eq : M s * L * (M s)ᵀ = M t * L * (M t)ᵀ := by
      rw [recov, recov, ea, ed, ec]
    unfold M at eq
    rw [eb] at eq
    have ef := matching_readout h₂ o _ _ (b t) (hb t) (hf s) (hf t) (hs s t) (ho s) (ho t) eq
    have hh := h s
    unfold M at hh
    rw [eb, ef, ea, ed] at hh
    exact hg (sub_right_inj.mp (hh.trans (h t).symm))
  refine (Fintype.card_le_of_injective code inj).trans_eq ?_
  change Fintype.card ((I → Fin u → K) × (Fin u → J → K) × (Fin u → I → K)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  ring

end Delayed.Proof

end

section

/- Delayed.Proof.MatchingPatterns -/
/-!
# Summing the matching count over opening patterns

The positions in a pattern are labeled in increasing order. Thus
counting subsets of the word positions suffices, with no factorial.
-/

set_option autoImplicit false
open Nonadditivity.Enumerator
open scoped Matrix

namespace Delayed.Proof

theorem matching_patterns {K T : Type} [Field K] [Fintype K] [Fintype T] {k : ℕ}
    (t : ℕ) (h₂ : (2 : K) ≠ 0)
    (O : T → Finset (Fin (2*k))) (hO : ∀ x, (O x).card = k)
    (f : T → Fin k → Fin (2*k)) (b : T → Fin k → K) (G : T → Matrix (Fin k) (Fin (2*k)) K)
    (hb : ∀ x i, b x i ≠ 0) (hf : ∀ x, Function.Injective (f x))
    (hs : ∀ x, Set.range (f x) = (↑(O x) : Set (Fin (2*k)))ᶜ)
    (ho : ∀ x i, (O x).orderEmbOfFin (hO x) i < f x i)
    (hg : Function.Injective G)
    (hi : ∀ x, G x * wordFormMatrix (Fin (2*k)) K * (G x)ᵀ = 0)
    (hz : ∀ x i, ∑ j, G x i j = 0)
    (hr : ∀ x, (matchingRows ((O x).orderEmbOfFin (hO x)) (f x) (b x) - G x).rank ≤ 6*t) :
    Fintype.card T ≤ 4^k * Fintype.card K ^ (24*k*t) := by
  classical
  have bound (S : Finset (Fin (2*k))) :
      Fintype.card {x // O x = S} ≤ Fintype.card K ^ (24*k*t) := by
    by_cases hc : S.card = k
    · have he (x : {x // O x = S}) :
          (O x.val).orderEmbOfFin (hO x.val) = S.orderEmbOfFin hc := by
        obtain ⟨x, rfl⟩ := x
        rfl
      have h := matching_count (T := {x // O x = S}) (6*t) h₂ (S.orderEmbOfFin hc)
        (fun x => f x.val) (fun x => b x.val) (fun x => G x.val) (fun x => hb x.val)
        (fun x => hf x.val)
        (fun x y => by rw [hs, hs, x.property, y.property])
        (fun x i => by rw [← he x]; exact ho x.val i)
        (hg.comp Subtype.val_injective) (fun x => hi x.val) (fun x => hz x.val)
        (fun x => by rw [← he x]; exact hr x.val)
      simpa only [Fintype.card_fin, show 6*t * (2*k + 2*k) = 24*k*t by ring] using! h
    · haveI : IsEmpty {x // O x = S} :=
        ⟨fun x => hc ((congrArg Finset.card x.property).symm.trans (hO x.val))⟩
      simp
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv O), Fintype.card_sigma]
  apply (Finset.sum_le_sum (fun S _ => bound S)).trans_eq
  simp [Fintype.card_finset, pow_mul, show (2 : ℕ)^2 = 4 by decide]

end Delayed.Proof

end

section

/- Delayed.Proof.NormalizeMatching -/
/-!
# Ordering and normalizing a matching

Order the rows by the earlier endpoint of each pair and make that entry
one. The same row operations preserve the row space of the given matrix
and the rank of its difference from the matching.
-/

open Submodule

namespace Delayed.Proof

variable {k : ℕ} {K : Type} [Field K]

private theorem span_rescaled_rows {I J : Type} (A B : Matrix I J K)
    (τ : I → I) (ht : Function.Surjective τ) (s : I → K) (hs : ∀ i, s i ≠ 0)
    (h : ∀ i, B i = s i • A (τ i)) :
    span K (Set.range B.row) = span K (Set.range A.row) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Matrix.row_apply', h]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self (τ i)))
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := ht i
    have hj := Submodule.smul_mem (span K (Set.range B.row)) (s j)⁻¹
      (subset_span (Set.mem_range_self j))
    rwa [Matrix.row_apply', h, inv_smul_smul₀ (hs j)] at hj

private theorem sort_openings (o z : Fin k → Fin (2*k)) (ho : Function.Injective o)
    (hz : Function.Injective z) (hd : ∀ i j, o i ≠ z j) :
    ∃ (O : Finset (Fin (2*k))) (hO : O.card = k) (τ : Fin k → Fin k),
      Function.Bijective τ ∧ (∀ i, o (τ i) = O.orderEmbOfFin hO i) ∧
      Set.range z = (↑O : Set (Fin (2*k)))ᶜ := by
  let O := Finset.univ.image o
  let Z := Finset.univ.image z
  have hO : O.card = k := by simp [O, Finset.card_image_of_injective _ ho]
  have hZ : Z.card = k := by simp [Z, Finset.card_image_of_injective _ hz]
  have hd' : Disjoint O Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    exact hd i j hj.symm
  have hc : Oᶜ = Z := Finset.compl_eq_of_disjoint_of_card_add_eq hd'
    (by rw [hO, hZ, Finset.card_univ, Fintype.card_fin, two_mul])
  have ex (i : Fin k) : ∃ j, o j = O.orderEmbOfFin hO i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (O.orderEmbOfFin_mem hO i)
    exact ⟨j, hj⟩
  choose τ ht using ex
  have hi : Function.Injective τ := by
    intro i j hij
    apply (O.orderEmbOfFin hO).injective
    rw [← ht, ← ht, hij]
  refine ⟨O, hO, τ, ⟨hi, Finite.surjective_of_injective hi⟩, ht, ?_⟩
  rw [← Finset.coe_compl, hc]
  simp [Z]

theorem normalize_matching (l r : Fin k → Fin (2*k)) (hl : Function.Injective l)
    (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (b : Fin k → K) (hb : ∀ i, b i ≠ 0) (G : Matrix (Fin k) (Fin (2*k)) K)
    (u : ℕ) (he : (matchingRows l r b - G).rank ≤ u) :
    ∃ (O : Finset (Fin (2*k))) (hO : O.card = k) (f : Fin k → Fin (2*k))
      (c : Fin k → K) (N : Matrix (Fin k) (Fin (2*k)) K),
      (∀ i, c i ≠ 0) ∧ Function.Injective f ∧ Set.range f = (↑O : Set (Fin (2*k)))ᶜ ∧
      (∀ i, O.orderEmbOfFin hO i < f i) ∧
      span K (Set.range N.row) = span K (Set.range G.row) ∧
      (matchingRows (O.orderEmbOfFin hO) f c - N).rank ≤ u := by
  let o (i) := if l i < r i then l i else r i
  let z (i) := if l i < r i then r i else l i
  have ho : Function.Injective o := by
    intro i j e
    unfold o at e
    split_ifs at e
    · exact hl e
    · exact (hd _ _ e).elim
    · exact (hd _ _ e.symm).elim
    · exact hr e
  have hz : Function.Injective z := by
    intro i j e
    unfold z at e
    split_ifs at e
    · exact hr e
    · exact (hd _ _ e.symm).elim
    · exact (hd _ _ e).elim
    · exact hl e
  have hd' (i j) : o i ≠ z j := by
    intro e
    unfold o z at e
    split_ifs at e
    · exact hd _ _ e
    · obtain rfl := hl e
      contradiction
    · obtain rfl := hr e
      contradiction
    · exact hd _ _ e.symm
  obtain ⟨O, hO, τ, ht, ht', hc⟩ := sort_openings o z ho hz hd'
  let f := z ∘ τ
  let s (i) := if l (τ i) < r (τ i) then (1 : K) else (b (τ i))⁻¹
  let c (i) := if l (τ i) < r (τ i) then b (τ i) else (b (τ i))⁻¹
  let N : Matrix (Fin k) (Fin (2*k)) K := Matrix.of fun i => s i • G (τ i)
  have hs (i) : s i ≠ 0 := by unfold s; split <;> simp [hb]
  refine ⟨O, hO, f, c, N, ?_, hz.comp ht.1, ?_, ?_,
    span_rescaled_rows G N τ ht.2 s hs (fun _ => rfl), ?_⟩
  · intro i
    unfold c
    split <;> simp [hb]
  · rw [← hc]
    exact Set.ext fun x => ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => by
      obtain ⟨i, rfl⟩ := ht.2 j
      exact ⟨i, hj⟩⟩
  · intro i
    rw [← ht']
    rcases lt_or_gt_of_ne (hd (τ i) (τ i)) with h | h
    · simp [o, f, z, h]
    · simp [o, f, z, h.not_gt, h]
  · have hm (i) : matchingRows (O.orderEmbOfFin hO) f c i = s i • matchingRows l r b (τ i) := by
      funext j
      by_cases hi : l (τ i) < r (τ i)
      · simp [matchingRows, ← ht' i, f, z, o, s, c, hi]
      · simp [matchingRows, ← ht' i, f, z, o, s, c, hi, mul_add, mul_ite, hb, add_comm]
    have hs' := span_rescaled_rows (matchingRows l r b - G)
      (matchingRows (O.orderEmbOfFin hO) f c - N) τ ht.2 s hs (by
        intro i
        change matchingRows (O.orderEmbOfFin hO) f c i - s i • G (τ i) =
          s i • (matchingRows l r b (τ i) - G (τ i))
        rw [hm, smul_sub])
    rw [Matrix.rank_eq_finrank_span_row, hs', ← Matrix.rank_eq_finrank_span_row]
    exact he

end Delayed.Proof

end

section

/- Delayed.Proof.WordCover -/
/-!
# A weighted cover by maximal isotropic word spaces

Extend the row span of each surviving array to dimension `b`. Within an
extension the rows can be summed independently. An array may belong to
several extensions, which only increases the sum for nonnegative weights.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity.Enumerator

/-- All dimension-`b` zero-sum isotropic spaces of length `2*b`. -/
def maximalWords (K : Type) [Field K] [Fintype K] (b : ℕ) :
    Finset (Submodule K (Fin (2*b) → K)) := by
  classical
  letI := Fintype.ofFinite (Submodule K (Fin (2*b) → K))
  exact univ.filter fun M => Module.finrank K M = b ∧
    (∀ x ∈ M, ∑ i, x i = 0) ∧
    (∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0)

variable {K : Type} [Field K] [Fintype K] {b : ℕ}

theorem mem_maximalWords (M : Submodule K (Fin (2*b) → K)) :
    M ∈ maximalWords K b ↔ Module.finrank K M = b ∧
      (∀ x ∈ M, ∑ i, x i = 0) ∧
      (∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0) := by
  classical
  simp only [maximalWords, mem_filter, mem_univ, true_and]

variable [DecidableEq K]

/-- The Hamming weight enumerator of one word space. -/
def wordEnumerator (M : Submodule K (Fin (2*b) → K)) (z : ℝ) : ℝ := by
  letI := Fintype.ofFinite M
  exact ∑ x : M, z ^ (univ.filter fun i => x.val i ≠ 0).card

theorem wordEnumerator_eq (M : Submodule K (Fin (2*b) → K)) [Fintype M] (z : ℝ) :
    wordEnumerator M z = ∑ x : M, z ^ (univ.filter fun i => x.val i ≠ 0).card := by
  unfold wordEnumerator
  exact sum_congr (Finset.ext (by simp)) (fun _ _ => rfl)

omit [DecidableEq K] in
private theorem word_cover {m : ℕ} (X : Fin m → Fin (2*b) → K)
    (hc : ∀ i, ∑ s, X i s = 0)
    (hi : ∀ i j, (wordFormMatrix (Fin (2*b)) K).toBilin' (X i) (X j) = 0) :
    ∃ M ∈ maximalWords K b, ∀ i, X i ∈ M := by
  let R := Submodule.span K (Set.range X)
  have hclosed : ∀ x ∈ R, ∑ i, x i = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hc i
    | zero => simp
    | add _ _ _ _ h g => simp [sum_add_distrib, h, g]
    | smul _ _ _ h => simp [← mul_sum, h]
  have hiso : ∀ x ∈ R, ∀ y ∈ R, (wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0 := by
    intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact hi i j
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ h g | add_right _ _ _ _ _ _ h g => simp [h, g]
    | smul_left _ _ _ _ _ h | smul_right _ _ _ _ _ h => simp [h]
  obtain ⟨M, hRM, hM⟩ := maximal_word R hclosed hiso
  exact ⟨M, (mem_maximalWords M).mpr hM, fun i => hRM (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- The surviving-array sum in `RandomForm.surviving_array_weight`, keeping
the individual enumerators of the maximal extensions. -/
theorem surviving_array_cover (m b : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
      ∑ M ∈ maximalWords K b, wordEnumerator M z ^ m := by
  classical
  let V := Fin (2*b) → K
  let w (x : V) := z ^ (univ.filter fun i => x i ≠ 0).card
  let f (M : Submodule K V) (x : V) := if x ∈ M then w x else 0
  have hn (M : Submodule K V) (X : Fin m → V) : 0 ≤ ∏ i, f M (X i) := by
    apply prod_nonneg
    intro i _
    unfold f w
    split <;> positivity
  calc
    _ ≤ ∑ X : Fin m → V, ∑ M ∈ maximalWords K b, ∏ i, f M (X i) := by
      apply sum_le_sum
      intro X _
      split_ifs with h
      · obtain ⟨M, hM, hx⟩ := word_cover X h.1 fun i j =>
          (wordFormMatrix_eval (X i) (X j)).trans (h.2 i j)
        have hle := single_le_sum (f := fun L => ∏ i, f L (X i)) (fun L _ => hn L X) hM
        simpa only [f, hx, if_true, w] using! hle
      · exact sum_nonneg fun M _ => hn M X
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      letI := Fintype.ofFinite M
      have hsum : (∑ x : V, f M x) = wordEnumerator M z := by
        rw [wordEnumerator_eq]
        unfold f
        rw [← sum_filter]
        exact sum_subtype _ (by simp) w
      rw [← Fintype.prod_sum (fun (_ : Fin m) x => f M x), hsum, prod_const, card_univ,
        Fintype.card_fin]

end Delayed.Proof

end
end

section

/- Delayed.Proof.WordTradeoff -/
/-!
# Weight and matching error for one word space

Start with the two information sets of the space. Use their
transition matrix once, for both the Hamming weight and the rank
bound. Reordering and rescaling the rows preserves their span.
-/

set_option autoImplicit false
open Finset Submodule Nonadditivity.Enumerator
open scoped Matrix

namespace Delayed.Proof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

theorem word_enumerator_graph (M : Submodule K (Fin (2*k) → K))
    (l r : Fin k → Fin (2*k)) (e : (Fin k → K) ≃ₗ[K] M) (A : Matrix (Fin k) (Fin k) K)
    (hl : Function.Injective l) (hr : Function.Injective r) (hd : ∀ i j, l i ≠ r j)
    (he : ∀ x i, (e x).val (l i) = x i) (hf : ∀ x i, (e x).val (r i) = (A *ᵥ x) i)
    (w : ℝ) :
    wordEnumerator M w =
      ∑ x : Fin k → K, (∏ i, symbolWeight w (x i)) * ∏ i, symbolWeight w ((A *ᵥ x) i) := by
  letI := Fintype.ofFinite M
  rw [wordEnumerator_eq, ← e.toEquiv.sum_comp]
  apply sum_congr rfl
  intro x _
  let g (j : Fin (2*k)) := symbolWeight w ((e x).val j)
  have eq : (∏ a, g (Sum.elim l r a)) = ∏ j, g j :=
    (Equiv.ofBijective _ (coord_partition l r hl hr hd)).prod_comp g
  rw [← prod_symbolWeight]
  change (∏ j, g j) = _
  rw [← eq, Fintype.prod_sum_type]
  simp only [g, Sum.elim_inl, Sum.elim_inr, he, hf]

theorem word_tradeoff (M : Submodule K (Fin (2*k) → K)) (hM : M ∈ maximalWords K k)
    (w : ℝ) (hp : 40000 ≤ Fintype.card K)
    (hl : 0.99 ≤ ((Fintype.card K : ℝ)-1)*w^2)
    (hu : ((Fintype.card K : ℝ)-1)*w^2 ≤ 1.02) :
    let H := 1 + ((Fintype.card K : ℝ)-1)*w^2
    ∃ (t : Fin (k+1)) (O : Finset (Fin (2*k))) (hO : O.card = k)
      (f : Fin k → Fin (2*k)) (b : Fin k → K) (G : Matrix (Fin k) (Fin (2*k)) K),
      (∀ i, b i ≠ 0) ∧ Function.Injective f ∧ Set.range f = (↑O : Set (Fin (2*k)))ᶜ ∧
      (∀ i, O.orderEmbOfFin hO i < f i) ∧ span K (Set.range G.row) = M ∧
      (matchingRows (O.orderEmbOfFin hO) f b - G).rank ≤ 6*t.val ∧
      wordEnumerator M w ≤ H^k * (49/50 : ℝ)^t.val := by
  intro H
  obtain ⟨dim, hc, hi⟩ := (mem_maximalWords M).mp hM
  obtain ⟨l, r, e, A, h₁, h₂, hd, ha, he, hf⟩ := word_graph M dim hc hi
  obtain ⟨t, σ, b, ht, hb, hnear, hweight⟩ := joint_minor A ha w hp hl hu
  obtain ⟨G, hs, hr⟩ := graph_matching M l r e A h₁ h₂ hd he hf σ b
  obtain ⟨O, hO, f, c, N, hpos, hinj, hclose, hopen, hspan, hn⟩ :=
    normalize_matching (l ∘ σ) r (h₁.comp σ.injective) h₂ (fun i j => hd (σ i) j)
      b hb G (6*t) (hr.trans hnear)
  refine ⟨⟨t, Nat.lt_succ_of_le ht⟩, O, hO, f, c, N, hpos, hinj, hclose, hopen,
    hspan.trans hs, hn, ?_⟩
  rw [word_enumerator_graph M l r e A h₁ h₂ hd he hf]
  exact hweight

end Delayed.Proof

end

section

/- Delayed.Proof.WordSum -/
/-!
# Weighted sum over the maximal spaces in the trace expansion

A normalized matrix determines its word space by its row span.
Apply the count at fixed t and then sum over t. The zero row sums
save a factor of p^k compared with recording the matching weights.
-/

set_option autoImplicit false
open Finset Submodule Nonadditivity.Enumerator
open scoped Matrix

namespace Delayed.Proof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

omit [DecidableEq K] in
private theorem word_rows (M : Submodule K (Fin (2*k) → K))
    (hM : M ∈ maximalWords K k) (G : Matrix (Fin k) (Fin (2*k)) K)
    (hg : span K (Set.range G.row) = M) :
    G * wordFormMatrix (Fin (2*k)) K * Gᵀ = 0 ∧ ∀ i, ∑ j, G i j = 0 := by
  have hm (i : Fin k) : G i ∈ M := by
    rw [← hg]
    exact subset_span ⟨i, rfl⟩
  obtain ⟨_, hc, hi⟩ := (mem_maximalWords M).mp hM
  refine ⟨?_, fun i => hc _ (hm i)⟩
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact (Matrix.toBilin'_apply' _ _ _).symm.trans (hi _ (hm i) _ (hm j))

theorem sum_word_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k : ℕ) (w : ℝ)
    (h₂ : (2:K) ≠ 0) (hw : 0 ≤ w) (hp : 40000 ≤ Fintype.card K)
    (hl : 0.99 ≤ ((Fintype.card K : ℝ)-1)*w^2)
    (hu : ((Fintype.card K : ℝ)-1)*w^2 ≤ 1.02)
    (ha : (Fintype.card K : ℝ)^(24*k) * (49/50 : ℝ)^m ≤ 1)
    (hs : (k+1)*4^k ≤ Fintype.card K ^ k) :
    (∑ M ∈ maximalWords K k, wordEnumerator M w ^ m) ≤
      (Fintype.card K : ℝ)^k * (1+((Fintype.card K : ℝ)-1)*w^2)^(k*m) := by
  classical
  let T := ↥(maximalWords K k)
  choose t O hO f b G h using fun x : T => word_tradeoff x.val x.property w hp hl hu
  have spanG (x : T) : span K (Set.range (G x).row) = x.val := (h x).2.2.2.2.1
  have inj : Function.Injective G := by
    intro x y hxy
    apply Subtype.ext
    rw [← spanG x, ← spanG y, hxy]
  have rows (x : T) := word_rows x.val x.property (G x) (spanG x)
  rw [← sum_attach]
  refine weighted_classes (Fintype.card K) m k _ (by linarith only [hl]) t
    (fun x : T => wordEnumerator x.val w) ?_ (fun x => (h x).2.2.2.2.2.2) ?_ ha hs
  · intro x
    letI := Fintype.ofFinite x.val
    rw [wordEnumerator_eq]
    exact sum_nonneg fun _ _ => by positivity
  intro j
  refine matching_patterns (T := {x // t x = j}) j.val h₂ (fun x => O x.val)
    (fun x => hO x.val) (fun x => f x.val) (fun x => b x.val) (fun x => G x.val)
    (fun x => (h x.val).1) (fun x => (h x.val).2.1) (fun x => (h x.val).2.2.1)
    (fun x => (h x.val).2.2.2.1) (inj.comp Subtype.val_injective)
    (fun x => (rows x.val).1) (fun x => (rows x.val).2) ?_
  intro x
  exact (h x.val).2.2.2.2.2.1.trans_eq (congrArg (fun a => 6 * a.val) x.property)

end Delayed.Proof

end

section

/- Delayed.Proof.WordTrace -/
/-!
# From the maximal word cover to a regular-norm estimate

Adapted from `RandomMoment.mean_regular_trace_bound` and
`RandomMoment.fraction_large_regular_norm` in `CapacityGap.RandomMoment`.
We retain the enumerator of each maximal space until after averaging.
The norm estimate accepts any bound on that normalized mean.
-/

open Nonadditivity Nonadditivity.RandomForm Nonadditivity.RandomMoment
  Nonadditivity.Enumerator Finset

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime]

private theorem all_word_pairings {m n : ℕ} (X : Fin m → Fin n → ZMod p) :
    (∀ e, rowPairing (fun s i => X i s) e = 0) ↔
      ∀ i j, (∑ s, ∑ t, if s < t then X i s * X j t - X i t * X j s else 0) = 0 := by
  let B := (wordFormMatrix (Fin n) (ZMod p)).toBilin'
  have ha : B.IsAlt := by
    intro x
    rw [wordFormMatrix_eval]
    simp [mul_comm]
  constructor
  · intro h i j
    have forward (u v : Fin m) (huv : u < v) : B (X u) (X v) = 0 :=
      (wordFormMatrix_eval (X u) (X v)).trans (h ⟨(u, v), huv⟩)
    rw [← wordFormMatrix_eval]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact forward i j hij
    · exact ha _
    · exact ha.isRefl _ _ (forward j i hji)
  · exact fun h e => h e.val.1 e.val.2

/-- Average each phase over the entries of the alternating form.
The surviving weight is written as a product over rows. -/
private theorem averaged_word_trace (m n : ℕ) (z : ℝ) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ n).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re =
      ∑ W : Fin n → Fin m → ZMod p,
        if (∑ s, W s = 0) ∧ (∀ e, rowPairing W e = 0) then
          ∏ i, z ^ (univ.filter (fun s => W s i ≠ 0)).card else 0 := by
  simp_rw [normalized_trace_expansion]
  rw [sum_comm, sum_div, Complex.re_sum]
  apply sum_congr rfl
  intro W _
  have transpose : (∏ s, z ^ (univ.filter (fun i => W s i ≠ 0)).card) =
      ∏ i, z ^ (univ.filter (fun s => W s i ≠ 0)).card := by
    simp_rw [← prod_symbolWeight]
    exact prod_comm
  by_cases h : ∑ s, W s = 0
  · simp only [h, if_true, true_and]
    rw [← mul_sum, mul_div_assoc, average_alternating_word_phase, ← transpose]
    split_ifs <;> simp [← Complex.ofReal_pow, ← Complex.ofReal_prod]
  · simp [h]

theorem mean_regular_trace_cover (m b : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤
      ∑ M ∈ maximalWords (ZMod p) b, wordEnumerator M z ^ m := by
  rw [averaged_word_trace, ← (Equiv.piComm (fun (_ : Fin m) (_ : Fin (2*b)) => ZMod p)).sum_comp]
  refine le_trans (le_of_eq ?_) (surviving_array_cover (K := ZMod p) m b z hz)
  apply sum_congr rfl
  intro X _
  have closed : (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ↔ ∀ i, ∑ s, X i s = 0 := by
    simp [funext_iff, Finset.sum_apply]
  simp only [Function.swap, Equiv.piComm, Equiv.coe_fn_mk, closed, all_word_pairings]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

open scoped Matrix.Norms.L2Operator

/-- A normalized mean bound incurs just the dimension of the regular
representation when converted to a fraction of exceptional forms. -/
theorem fraction_large_regular_norm_of_mean (m b : ℕ) (z T : ℝ) {C : ℝ} (hT : 0 < T)
    (hmean : ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤ C) :
    ((univ.filter (fun J : UpperPairs (Fin m) → ZMod p => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤ (p : ℝ)^m * C / T^(2*b) := by
  let F := UpperPairs (Fin m) → ZMod p
  let bad := univ.filter (fun J : F => T ≤ ‖radialOperator J z‖)
  have markov : (bad.card : ℝ) * T^(2*b) ≤ ∑ J : F, (radialOperator J z ^ (2*b)).trace.re := by
    calc
      _ = ∑ _J ∈ bad, T^(2*b) := by simp
      _ ≤ ∑ J ∈ bad, ‖radialOperator J z‖^(2*b) :=
        sum_le_sum fun J hj => pow_le_pow_left₀ hT.le (mem_filter.mp hj).2 _
      _ ≤ ∑ J : F, ‖radialOperator J z‖^(2*b) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ ≤ _ := sum_le_sum fun J _ =>
        HaarMomentTail.norm_pow_le_trace_even _ (radialOperator_hermitian J z) b
  have hF : (0 : ℝ) < Fintype.card F := by positivity
  have hD : (0 : ℝ) < Fintype.card (Fin m → ZMod p) := by positivity
  simp only [Complex.div_natCast_re, Complex.re_sum, ← Finset.sum_div] at hmean
  have ht := markov.trans ((div_le_iff₀ hD).mp ((div_le_iff₀ hF).mp hmean))
  rw [le_div_iff₀ (pow_pos hT _), div_mul_eq_mul_div, div_le_iff₀ hF]
  refine ht.trans_eq ?_
  have hd : (Fintype.card (Fin m → ZMod p) : ℝ) = (p : ℝ)^m := by simp [ZMod.card]
  rw [hd, mul_comm _ ((p : ℝ)^m), mul_assoc]

theorem fraction_large_regular_norm_cover (m b : ℕ) (z T : ℝ) (hz : 0 ≤ z) (hT : 0 < T) :
    ((univ.filter (fun J : UpperPairs (Fin m) → ZMod p => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
        (p : ℝ)^m * (∑ M ∈ maximalWords (ZMod p) b, wordEnumerator M z ^ m) / T^(2*b) :=
  fraction_large_regular_norm_of_mean m b z T hT (mean_regular_trace_cover m b z hz)

end Delayed.Proof

end

section

/- Delayed.Proof.RadialTail -/
/-!
# The uniform error in the doubled Weyl sum

The regular representation works for every alternating form, even
a singular one. Its norm tail bounds the exceptional fraction before
any conditioning on nonsingularity.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.RandomMoment Nonadditivity.DeterministicFrequency
open Nonadditivity.DeterministicCatalogue Finset
open scoped Classical Matrix.Norms.L2Operator

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime]

theorem radial_tail (big : 336 ≤ Real.log (p:ℝ)) (hp : 40000 ≤ p) (size : p^16 ≤ m)
    (Q : QualitativeParameters.Bounds p) :
    let e := 10000 * (Nat.clog 2 p)^2
    let H := 1 + Q.k * Q.u^2
    let T := (2:ℝ)^e * (Real.sqrt H)^m
    ((univ.filter (fun J : Forms p m => T ≤ ‖radialOperator J Q.u‖)).card:ℝ) /
      Fintype.card (Forms p m) ≤ ((p:ℝ)^m)⁻¹ := by
  intro e H T
  have hH : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg Q.kpos.le (sq_nonneg _))
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨k, _, _, ha, hs, he⟩ := moment_scale p m hp size
  have hz : ((Fintype.card (ZMod p)) : ℝ) - 1 = Q.k := by rw [ZMod.card, Q.k_eq]
  have hsum := sum_word_bound (ZMod p) m k Q.u (odd_characteristic big) Q.u_pos.le
    (by rwa [ZMod.card]) (by rw [hz]; exact moment_weight_lower Q hp)
    (by rw [hz]; exact Q.moment_weight) (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [hz, ZMod.card] at hsum
  have hpow : (p : ℝ)^k ≤ (p : ℝ)^(2*k) :=
    pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg hH.le (k*m)))
  refine (fraction_large_regular_norm_cover (p := p) m k Q.u T Q.u_pos.le hT).trans ?_
  apply le_trans _ (moment_tail p m k e H (Fact.out : p.Prime).pos hH he)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity))
    (pow_nonneg hT.le _)

end Delayed.Proof

end


