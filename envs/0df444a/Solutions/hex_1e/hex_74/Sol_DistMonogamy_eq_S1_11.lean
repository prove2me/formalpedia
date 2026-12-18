-- Prove2me | solution 1 for DistMonogamy.eq_S1_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:22:18.884689+00:00
-- url     : https://prove2.me/submissions/bdd8e471-5da0-4b52-9bfa-5f8d5598ed90

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta
import Theorems.hex_06.hex_bb.Thm_DistMonogamy_lemma_15
import Theorems.hex_f9.hex_b2.Thm_DistMonogamy_lemma_14

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped InnerProductSpace

namespace DistMonogamy
namespace C16

section Count

variable {n : ℕ}

/-- number of `k`-sets containing `U` and avoiding `S` (for `U ∩ S = ∅`) -/
lemma count_sets (k : ℕ) (S U : Finset (Fin n)) (hS : S.card = k) (hUS : Disjoint U S)
    (hUk : U.card ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun T => Disjoint S T ∧ U ⊆ T)).card = (n - k - U.card).choose (k - U.card) := by
  set R := (Finset.univ : Finset (Fin n)) \ (S ∪ U) with hR
  have hRcard : R.card = n - k - U.card := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint (Disjoint.symm hUS), hS]
    omega
  rw [← hRcard, ← Finset.card_powersetCard]
  symm
  apply Finset.card_bij (fun V _ => V ∪ U)
  · intro V hV
    rw [Finset.mem_powersetCard] at hV
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hVU : Disjoint V U := by
      rw [Finset.disjoint_left]
      intro x hx hxU
      have := hV.1 hx
      rw [hR, Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_union_right _ hxU)
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, Finset.subset_union_right⟩
    · rw [Finset.card_union_of_disjoint hVU, hV.2]
      omega
    · rw [Finset.disjoint_union_right]
      refine ⟨?_, Disjoint.symm hUS⟩
      rw [Finset.disjoint_right]
      intro x hx hxS
      have := hV.1 hx
      rw [hR, Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_union_left _ hxS)
  · intro V₁ hV₁ V₂ hV₂ h
    rw [Finset.mem_powersetCard] at hV₁ hV₂
    have hd : ∀ V, V ⊆ R → Disjoint V U := by
      intro V hV
      rw [Finset.disjoint_left]
      intro x hx hxU
      have := hV hx
      rw [hR, Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_union_right _ hxU)
    have e1 := Finset.union_sdiff_cancel_right (hd V₁ hV₁.1)
    have e2 := Finset.union_sdiff_cancel_right (hd V₂ hV₂.1)
    rw [← e1, ← e2, h]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T \ U, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [hR, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_union]
        rintro (hxS | hxU)
        · exact Finset.disjoint_left.mp hT.2.1 hxS hx.1
        · exact hx.2 hxU
      · rw [Finset.card_sdiff_of_subset hT.2.2, hT.1.2]
    · exact Finset.sdiff_union_of_subset hT.2.2

lemma choose_sub_le (a b j : ℕ) (hab : b ≤ a) : (a - j).choose (b - j) ≤ a.choose b := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ ih
    rcases Nat.eq_zero_or_pos (b - j) with h0 | hpos
    · have : b - (j + 1) = 0 := by omega
      rw [this, h0, Nat.choose_zero_right, Nat.choose_zero_right]
    · obtain ⟨r, hr⟩ : ∃ r, b - j = r + 1 := ⟨b - j - 1, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, a - j = m + 1 := ⟨a - j - 1, by omega⟩
      have h1 : a - (j + 1) = m := by omega
      have h2 : b - (j + 1) = r := by omega
      rw [h1, h2, hm, hr, Nat.choose_succ_succ]
      omega

end Count

section Spec

variable (n k : ℕ)

abbrev KV := {S : Finset (Fin n) // S.card = k}

noncomputable def wv (U : Finset (Fin n)) : EuclideanSpace ℝ (KV n k) :=
  WithLp.toLp 2 (fun S => if U ⊆ S.1 then (1 : ℝ) else 0)

lemma wv_apply (U : Finset (Fin n)) (S : KV n k) :
    (wv n k U).ofLp S = if U ⊆ S.1 then 1 else 0 := rfl

variable [DecidableRel (kneser n k).Adj]

noncomputable def T : EuclideanSpace ℝ (KV n k) →ₗ[ℝ] EuclideanSpace ℝ (KV n k) :=
  Matrix.toEuclideanLin ((kneser n k).adjMatrix ℝ)

lemma T_apply (x : EuclideanSpace ℝ (KV n k)) (S : KV n k) :
    (T n k x).ofLp S = ∑ S', ((kneser n k).adjMatrix ℝ) S S' * x.ofLp S' := rfl

lemma adj_iff (hk : 1 ≤ k) (S S' : KV n k) : (kneser n k).Adj S S' ↔ Disjoint S.1 S'.1 := by
  unfold kneser
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [Finset.disjoint_self_iff_empty] at h
    have := S.2
    rw [h, Finset.card_empty] at this
    omega

lemma sum_KV (f : Finset (Fin n) → ℝ) :
    ∑ S : KV n k, f S.1 = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), f S := by
  symm
  apply Finset.sum_subtype
  intro S
  simp [Finset.mem_powersetCard]

lemma T_wv_apply (hk : 1 ≤ k) (U : Finset (Fin n)) (hU : U.card ≤ k) (S : KV n k) :
    (T n k (wv n k U)).ofLp S =
      if Disjoint U S.1 then (((n - k - U.card).choose (k - U.card) : ℕ) : ℝ) else 0 := by
  rw [T_apply]
  simp only [wv_apply, SimpleGraph.adjMatrix_apply, adj_iff n k hk, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  have h := sum_KV n k (fun T => if U ⊆ T then (if Disjoint S.1 T then (1 : ℝ) else 0) else 0)
  rw [h]
  simp only [← ite_and]
  rw [Finset.sum_boole]
  have hfc : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      (fun T => U ⊆ T ∧ Disjoint S.1 T) = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
      (fun T => Disjoint S.1 T ∧ U ⊆ T) := Finset.filter_congr (fun _ _ => and_comm)
  rw [hfc]
  split_ifs with hd
  · rw [count_sets k S.1 U S.2 hd hU]
  · have : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun T => Disjoint S.1 T ∧ U ⊆ T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro T - ⟨h1, h2⟩
      exact hd (Finset.disjoint_of_subset_left h2 h1.symm)
    rw [this, Finset.card_empty, Nat.cast_zero]

end Spec

section Flag

variable (n k : ℕ) [DecidableRel (kneser n k).Adj]

lemma ie_sum (U S : Finset (Fin n)) :
    ∑ V ∈ U.powerset, (-1 : ℝ) ^ V.card * (if V ⊆ S then 1 else 0) =
      if Disjoint U S then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have h1 : U.powerset.filter (fun V => V ⊆ S) = (U ∩ S).powerset := by
    ext V
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_inter_iff]
  rw [h1]
  have h2 := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := U ∩ S))
  push_cast at h2
  rw [h2]
  by_cases h : Disjoint U S
  · rw [if_pos (Finset.disjoint_iff_inter_eq_empty.mp h), if_pos h]
  · rw [if_neg (fun h' => h (Finset.disjoint_iff_inter_eq_empty.mpr h')), if_neg h]

lemma T_wv (hk : 1 ≤ k) (U : Finset (Fin n)) (hU : U.card ≤ k) :
    T n k (wv n k U) = (((n - k - U.card).choose (k - U.card) : ℕ) : ℝ) •
      ∑ V ∈ U.powerset, ((-1 : ℝ) ^ V.card) • wv n k V := by
  ext S
  rw [T_wv_apply n k hk U hU S]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    wv_apply]
  rw [ie_sum]
  split_ifs <;> simp

/-- the span of the star vectors of the sets of size `< t` -/
noncomputable def Ulow (t : ℕ) : Submodule ℝ (EuclideanSpace ℝ (KV n k)) :=
  Submodule.span ℝ ((wv n k) '' {V | V.card < t})

lemma mem_Ulow {t : ℕ} (V : Finset (Fin n)) (h : V.card < t) : wv n k V ∈ Ulow n k t :=
  Submodule.subset_span ⟨V, h, rfl⟩

lemma Ulow_mono {t t' : ℕ} (h : t ≤ t') : Ulow n k t ≤ Ulow n k t' := by
  apply Submodule.span_mono
  rintro _ ⟨V, hV, rfl⟩
  exact ⟨V, lt_of_lt_of_le hV h, rfl⟩

lemma T_gen_mem (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ k + 1) (V : Finset (Fin n)) (hV : V.card < t) :
    T n k (wv n k V) ∈ Ulow n k t := by
  rw [T_wv n k hk V (by omega)]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro V' hV'
  apply Submodule.smul_mem
  apply mem_Ulow
  have := Finset.card_le_card (Finset.mem_powerset.mp hV')
  omega

lemma T_mem (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ k + 1) (x : EuclideanSpace ℝ (KV n k))
    (hx : x ∈ Ulow n k t) : T n k x ∈ Ulow n k t := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, hV, rfl⟩ := hy
    exact T_gen_mem n k hk ht V hV
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hy

/-- the eigenvalue on the `t`-th layer -/
noncomputable def theta' (t : ℕ) : ℝ := (-1 : ℝ) ^ t * (((n - k - t).choose (k - t) : ℕ) : ℝ)

lemma eig_step (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ k) (q : EuclideanSpace ℝ (KV n k))
    (hq : q ∈ Ulow n k (t + 1)) : T n k q - theta' n k t • q ∈ Ulow n k t := by
  induction hq using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, hV, rfl⟩ := hy
    rcases Nat.lt_or_ge V.card t with hlt | hge
    · exact Submodule.sub_mem _ (T_gen_mem n k hk (by omega) V hlt)
        (Submodule.smul_mem _ _ (mem_Ulow n k V hlt))
    · have hVt : V.card = t := by
        simp only [Set.mem_setOf_eq] at hV
        omega
      rw [T_wv n k hk V (by omega), ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self V)]
      have e : (((n - k - V.card).choose (k - V.card) : ℕ) : ℝ) •
          (((-1 : ℝ) ^ V.card) • wv n k V +
            ∑ x ∈ V.powerset.erase V, ((-1 : ℝ) ^ x.card) • wv n k x) - theta' n k t • wv n k V =
          (((n - k - V.card).choose (k - V.card) : ℕ) : ℝ) •
            ∑ x ∈ V.powerset.erase V, ((-1 : ℝ) ^ x.card) • wv n k x := by
        rw [smul_add, theta', hVt, smul_smul]
        abel_nf
        rw [mul_comm]
        abel
      rw [e]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro V' hV'
      apply Submodule.smul_mem
      apply mem_Ulow
      rw [Finset.mem_erase, Finset.mem_powerset] at hV'
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hV'.2, hV'.1⟩)
      omega
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, smul_add]
    have : T n k y + T n k z - (theta' n k t • y + theta' n k t • z) =
        (T n k y - theta' n k t • y) + (T n k z - theta' n k t • z) := by abel
    rw [this]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [map_smul, smul_comm]
    rw [← smul_sub]
    exact Submodule.smul_mem _ c hy

lemma theta_ge (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (t : ℕ) (ht : t ≤ k) :
    -(((n - k - 1).choose (k - 1) : ℕ) : ℝ) ≤ theta' n k t := by
  unfold theta'
  rcases Nat.even_or_odd t with he | ho
  · rw [he.neg_one_pow, one_mul]
    have h1 : (0 : ℝ) ≤ (((n - k - 1).choose (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (((n - k - t).choose (k - t) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [ho.neg_one_pow, neg_one_mul, neg_le_neg_iff]
    obtain ⟨j, rfl⟩ := ho
    have h := choose_sub_le (n - k - 1) (k - 1) (2 * j) (by omega)
    have e1 : n - k - 1 - 2 * j = n - k - (2 * j + 1) := by omega
    have e2 : k - 1 - 2 * j = k - (2 * j + 1) := by omega
    rw [e1, e2] at h
    exact_mod_cast h

lemma T_symm : (T n k).IsSymmetric := by
  unfold T
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  exact (kneser n k).isHermitian_adjMatrix (R := ℝ)

lemma quad_bound (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∀ t, t ≤ k + 1 → ∀ x ∈ Ulow n k t,
      -(((n - k - 1).choose (k - 1) : ℕ) : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, T n k x⟫_ℝ := by
  intro t
  induction t with
  | zero =>
    intro _ x hx
    have h0 : Ulow n k 0 = ⊥ := by
      unfold Ulow
      have : {V : Finset (Fin n) | V.card < 0} = ∅ := by
        ext V
        simp
      rw [this, Set.image_empty, Submodule.span_empty]
    rw [h0, Submodule.mem_bot] at hx
    subst hx
    simp
  | succ t ih =>
    intro ht x hx
    set s' := (((n - k - 1).choose (k - 1) : ℕ) : ℝ) with hs'
    set K := Ulow n k t with hK
    obtain ⟨p, hp, q, hq, rfl⟩ := K.exists_add_mem_mem_orthogonal x
    have hpU : p ∈ Ulow n k (t + 1) := Ulow_mono n k (Nat.le_succ t) hp
    have hqU : q ∈ Ulow n k (t + 1) := by
      have : q = (p + q) - p := by abel
      rw [this]
      exact Submodule.sub_mem _ hx hpU
    have hTq := eig_step n k hk (by omega) q hqU
    have hTp : T n k p ∈ K := T_mem n k hk (by omega) p hp
    have hsym := T_symm n k
    have h1 : ⟪q, T n k q⟫_ℝ = theta' n k t * ‖q‖ ^ 2 := by
      have e : T n k q = (T n k q - theta' n k t • q) + theta' n k t • q := by abel
      rw [e, inner_add_right, Submodule.inner_left_of_mem_orthogonal hTq hq, zero_add,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪p, T n k q⟫_ℝ = 0 := by
      rw [← hsym p q]
      exact Submodule.inner_right_of_mem_orthogonal hTp hq
    have h3 : ⟪q, T n k p⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hTp hq
    have h4 : ⟪p, q⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hp hq
    have hnorm : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      rw [sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_real h4
    have hih := ih (by omega) p hp
    have hth := theta_ge n k hk hkn t (by omega)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, hnorm]
    nlinarith [sq_nonneg ‖q‖]

lemma wv_single (S : KV n k) : wv n k S.1 = EuclideanSpace.single S 1 := by
  ext S'
  rw [wv_apply, EuclideanSpace.single_apply]
  by_cases h : S' = S
  · subst h
    simp
  · rw [if_neg h, if_neg]
    intro hsub
    apply h
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, S'.2])).symm

lemma Ulow_top : Ulow n k (k + 1) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [← (EuclideanSpace.basisFun (KV n k) ℝ).sum_repr x]
  apply Submodule.sum_mem
  intro S _
  apply Submodule.smul_mem
  rw [EuclideanSpace.basisFun_apply, ← wv_single]
  exact mem_Ulow n k S.1 (by rw [S.2]; omega)

lemma lambdaMin_ge (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    -(((n - k - 1).choose (k - 1) : ℕ) : ℝ) ≤ lambdaMin ((kneser n k).adjMatrix ℝ) := by
  have hA := (kneser n k).isHermitian_adjMatrix (R := ℝ)
  rw [lambdaMin, dif_pos hA]
  have hne : Nonempty (KV n k) := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨S, hS⟩⟩
  apply le_ciInf
  intro i
  set v := hA.eigenvectorBasis i
  have hv : T n k v = hA.eigenvalues i • v := by
    show WithLp.toLp 2 (((kneser n k).adjMatrix ℝ) *ᵥ v.ofLp) = _
    have := hA.mulVec_eigenvectorBasis i
    rw [this]
    rfl
  have hnv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hq := quad_bound n k hk hkn (k + 1) le_rfl v (by rw [Ulow_top]; trivial)
  rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq, hnv] at hq
  simpa using hq

end Flag

section Final

/-- Rayleigh lower bound `λ_min ‖a‖² ≤ aᵀ A a` for a real symmetric matrix. -/
lemma rayleigh {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) (hA : A.IsHermitian)
    (a : m → ℝ) : (⨅ i, hA.eigenvalues i) * (a ⬝ᵥ a) ≤ a ⬝ᵥ (A *ᵥ a) := by
  set b := hA.eigenvectorBasis
  set x : EuclideanSpace ℝ m := WithLp.toLp 2 a with hxdef
  set c : m → ℝ := fun i => inner ℝ (b i) x with hcdef
  have hax : a = ∑ i, c i • ⇑(b i) := by
    have h := congrArg WithLp.ofLp (b.sum_repr' x).symm
    simpa [c] using h
  have hc : ∀ i, a ⬝ᵥ ⇑(b i) = c i := by
    intro i
    simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hxdef]
  have hmul : A *ᵥ a = ∑ i, (c i * hA.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hax]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hAa : a ⬝ᵥ (A *ᵥ a) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    rw [hmul, dotProduct_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dotProduct_smul, hc, smul_eq_mul]
    ring
  have haa : a ⬝ᵥ a = ∑ i, c i ^ 2 := by
    have h := b.sum_inner_mul_inner x x
    have hxx : inner ℝ x x = a ⬝ᵥ a := by
      simp only [hxdef, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← hxx, ← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [c]
    rw [real_inner_comm x (b i)]
    ring
  rw [hAa, haa, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact ciInf_le (Finite.bddBelow_range _) i

variable (n k : ℕ) [DecidableRel (kneser n k).Adj]

lemma regular (hk : 1 ≤ k) : (kneser n k).IsRegularOfDegree ((n - k).choose k) := by
  intro S
  have h := (kneser n k).adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := S)
  have h2 : ((kneser n k).adjMatrix ℝ *ᵥ Function.const _ (1 : ℝ)) S =
      (T n k (wv n k ∅)).ofLp S := by
    rw [T_apply]
    simp [wv_apply, Matrix.mulVec, dotProduct]
  rw [h2, T_wv_apply n k hk ∅ (by simp) S] at h
  simp at h
  exact_mod_cast h.symm

lemma lambdaMin_neg (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    lambdaMin ((kneser n k).adjMatrix ℝ) < 0 := by
  have hA := (kneser n k).isHermitian_adjMatrix (R := ℝ)
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨T0, hT0s, hT0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)) \ S0)
    (n := k) (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hS0]; omega)
  have hdisj : Disjoint S0 T0 := by
    rw [Finset.disjoint_right]
    intro x hx hxS
    have := hT0s hx
    rw [Finset.mem_sdiff] at this
    exact this.2 hxS
  set S : KV n k := ⟨S0, hS0⟩
  set T' : KV n k := ⟨T0, hT0⟩
  have hST : S ≠ T' := by
    intro h
    have : S0 = T0 := congrArg Subtype.val h
    rw [this, Finset.disjoint_self_iff_empty] at hdisj
    rw [hdisj, Finset.card_empty] at hT0
    omega
  set x : KV n k → ℝ := Pi.single S 1 - Pi.single T' 1
  have hq := rayleigh _ hA x
  have hxx : x ⬝ᵥ x = 2 := by
    simp only [x, sub_dotProduct, dotProduct_sub, single_one_dotProduct, Pi.single_apply,
      if_pos rfl, if_neg hST, if_neg (Ne.symm hST)]
    norm_num
  have hadj : ∀ U V : KV n k, ((kneser n k).adjMatrix ℝ) U V =
      if Disjoint U.1 V.1 then 1 else 0 := by
    intro U V
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h : Disjoint U.1 V.1
    · rw [if_pos ((adj_iff n k hk U V).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((adj_iff n k hk U V).mp h')), if_neg h]
  have hSS : ¬ Disjoint S.1 S.1 := by
    rw [Finset.disjoint_self_iff_empty]
    intro h
    have := S.2
    rw [h, Finset.card_empty] at this
    omega
  have hTT : ¬ Disjoint T'.1 T'.1 := by
    rw [Finset.disjoint_self_iff_empty]
    intro h
    have := T'.2
    rw [h, Finset.card_empty] at this
    omega
  have hxAx : x ⬝ᵥ ((kneser n k).adjMatrix ℝ *ᵥ x) = -2 := by
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct, dotProduct_sub,
      single_one_dotProduct, Matrix.col_apply, hadj]
    rw [if_neg hSS, if_neg hTT, if_pos hdisj, if_pos hdisj.symm]
    norm_num
  rw [hxx, hxAx] at hq
  rw [lambdaMin, dif_pos hA]
  linarith

theorem main (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    theta (kneser n k) μ ≤ ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) := by
  set s := -lambdaMin ((kneser n k).adjMatrix ℝ) with hs
  set s' := (((n - k - 1).choose (k - 1) : ℕ) : ℝ) with hs'
  set D := (n - k).choose k with hD
  have hspos : 0 < s := by
    have := lambdaMin_neg n k hk hkn
    linarith
  have hss' : s ≤ s' := by
    have := lambdaMin_ge n k hk hkn
    linarith
  have h15 := DistMonogamy.lemma_15 (kneser n k) D (regular n k hk) hspos μ hμ0
  refine h15.trans ?_
  have hN : (Fintype.card (KV n k) : ℝ) = (n.choose k : ℝ) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [hN]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hDr : (D : ℝ) * k = s' * ((n : ℝ) - k) := by
    have h := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
    have e1 : n - k - 1 + 1 = n - k := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2] at h
    have h' : ((n - k : ℕ) : ℝ) * s' = (D : ℝ) * k := by
      rw [hs', hD]
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : k ≤ n)] at h'
    linarith
  have hNr : (n.choose k : ℝ) * k = ((n - 1).choose (k - 1) : ℝ) * n := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have e1 : n - 1 + 1 = n := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2] at h
    have h' : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * k := by
      exact_mod_cast h
    linarith
  have hs'pos : 0 < s' := by
    rw [hs']
    exact_mod_cast Nat.choose_pos (by omega)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
  -- monotonicity in `s`
  have hmono : (n.choose k : ℝ) / (D + s) * (s + μ * D) ≤
      (n.choose k : ℝ) / (D + s') * (s' + μ * D) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hN0 hD0) (mul_nonneg (sub_nonneg.mpr hss')
      (sub_nonneg.mpr hμ1))]
  refine hmono.trans (le_of_eq ?_)
  have hDe : (D : ℝ) = s' * ((n : ℝ) - k) / k := by
    field_simp
    linarith
  have hNe : (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) * n / k := by
    field_simp
    linarith
  rw [hDe, hNe]
  have hnk : (0 : ℝ) < (n : ℝ) - k + k := by linarith
  field_simp
  ring

end Final

end C16
end DistMonogamy

open DistMonogamy
/-- Eq. (S1.11), arXiv:2607.08591v2, p. 9: the exact value of the µ-approximate Lovász theta
function of the Kneser graph. Under the standing assumption `n ≥ 2k` of Section S1 (with
`k ≥ 1`), for all `µ ∈ [0,1]`, `ϑ_µ(KG_{n,k}) = C(n−1, k−1) (1 + µ (n−k)/k)`. -/
theorem solution (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    theta (kneser n k) μ = ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) := by
  classical
  exact le_antisymm (DistMonogamy.C16.main n k hk hkn μ hμ0 hμ1)
    (DistMonogamy.lemma_14 n k hk hkn μ hμ0 hμ1)
