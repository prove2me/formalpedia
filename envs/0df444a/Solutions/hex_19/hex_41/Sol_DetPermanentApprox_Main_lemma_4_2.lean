-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:13:54.47483+00:00
-- url     : https://prove2.me/submissions/230c3bf8-0471-46c3-9282-3514f463b9aa

import Mathlib
import Definitions.hex_d5.hex_ac.Def_DetPermanentApprox_Main_Numerical
import Definitions.hex_97.hex_e7.Def_DetPermanentApprox_Main_Analysis
import Theorems.hex_42.hex_9a.Thm_DetPermanentApprox_Main_lemma_2_3

open DetPermanentApprox.Main

namespace BOXAux

variable {n : ℕ}

/-- Edge sums of a field. -/
lemma fieldWeights_apply (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (e : Support A) :
    fieldWeights (supportGraph A) (supportWeights A) θ e =
      A e.val.1 e.val.2 * Real.exp (θ (Sum.inl e.val.1) + θ (Sum.inr e.val.2)) := by
  unfold fieldWeights supportGraph supportWeights
  simp only
  rw [Sym2.toFinset_mk_eq, Finset.sum_pair (by simp)]

lemma sum_vertex_eq (θ : Vertex n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ v, θ v = ∑ i, (θ (Sum.inl i) + θ (Sum.inr (σ i))) := by
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  exact (Equiv.sum_comp σ (fun j => θ (Sum.inr j))).symm

/-- Phi depends only on edge sums (given a perfect matching of the support). -/
lemma phi_congr (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, 0 < A i (σ i)) (θ θ' : Vertex n → ℝ)
    (h : ∀ i j, 0 < A i j → θ' (Sum.inl i) + θ' (Sum.inr j) = θ (Sum.inl i) + θ (Sum.inr j)) :
    Phi A t θ' = Phi A t θ := by
  unfold Phi dualObjective
  have hw : fieldWeights (supportGraph A) (supportWeights A) θ' =
      fieldWeights (supportGraph A) (supportWeights A) θ := by
    funext e
    rw [fieldWeights_apply, fieldWeights_apply, h _ _ e.property]
  rw [hw, sum_vertex_eq θ σ, sum_vertex_eq θ' σ]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => h i (σ i) (hσ i))

/-- Partition function as a sum of nonnegative terms; lower bound by one matching. -/
lemma Z_ge_of_matching (A : Matrix (Fin n) (Fin n) ℝ) (w : Support A → ℝ) (hw : ∀ e, 0 ≤ w e)
    (M : Finset (Support A))
    (hM : EdmondsMatching65.Polyhedron.IsMatching (supportGraph A) M) :
    ∏ e ∈ M, w e ≤ Z (supportGraph A) w := by
  unfold Z MaxEntOCRS.partitionFn
  have hnn : ∀ M' : Finset (Support A), 0 ≤ MaxEntOCRS.mdWeight (supportGraph A) w M' := by
    intro M'
    unfold MaxEntOCRS.mdWeight
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => hw e)
    · exact le_refl _
  have := Finset.single_le_sum (f := fun M' => MaxEntOCRS.mdWeight (supportGraph A) w M')
    (fun M' _ => hnn M') (Finset.mem_univ M)
  refine le_trans ?_ this
  unfold MaxEntOCRS.mdWeight
  rw [if_pos hM]

lemma Z_le (A : Matrix (Fin n) (Fin n) ℝ) (w : Support A → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∀ e, w e ≤ 1) :
    Z (supportGraph A) w ≤ 2 ^ (n ^ 2) := by
  unfold Z MaxEntOCRS.partitionFn
  have h1 : ∀ M' : Finset (Support A), MaxEntOCRS.mdWeight (supportGraph A) w M' ≤ 1 := by
    intro M'
    unfold MaxEntOCRS.mdWeight
    split_ifs
    · exact Finset.prod_le_one (fun e _ => hw0 e) (fun e _ => hw1 e)
    · norm_num
  calc ∑ M' : Finset (Support A), MaxEntOCRS.mdWeight (supportGraph A) w M'
      ≤ ∑ _M' : Finset (Support A), (1 : ℝ) := Finset.sum_le_sum (fun M' _ => h1 M')
    _ = 2 ^ (Fintype.card (Support A)) := by simp [Fintype.card_finset]
    _ ≤ 2 ^ (n ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        calc Fintype.card (Support A) ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
          _ = n ^ 2 := by simp [sq]

lemma Z_pos (A : Matrix (Fin n) (Fin n) ℝ) (w : Support A → ℝ) (hw : ∀ e, 0 ≤ w e) :
    0 < Z (supportGraph A) w := by
  have := Z_ge_of_matching A w hw ∅ (by intro e he; simp at he)
  simp at this
  linarith


/-- The edge of the support graph given by row `i` of a permutation with positive entries. -/
def permEdge (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, 0 < A i (σ i)) :
    Fin n ↪ Support A where
  toFun i := ⟨(i, σ i), hσ i⟩
  inj' := by
    intro i j h
    have := congrArg (fun e : Support A => e.val.1) h
    simpa using this

@[simp] lemma permEdge_val (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, 0 < A i (σ i)) (i : Fin n) : (permEdge A σ hσ i).val = (i, σ i) := rfl

lemma permEdge_matching (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, 0 < A i (σ i)) (S : Finset (Fin n)) :
    EdmondsMatching65.Polyhedron.IsMatching (supportGraph A) (S.map (permEdge A σ hσ)) := by
  intro e he f hf hef v hv hv'
  simp only [Finset.mem_map] at he hf
  obtain ⟨i, -, rfl⟩ := he
  obtain ⟨j, -, rfl⟩ := hf
  have hij : i ≠ j := fun h => hef (by rw [h])
  have hσij : σ i ≠ σ j := fun h => hij (σ.injective h)
  simp only [supportGraph, permEdge_val, Sym2.mem_iff] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp_all

/-- Coercivity (2.3) along one perfect matching. -/
lemma phi_coercive (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i j, 0 < A i j → -L ≤ Real.log (A i j))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, 0 < A i (σ i))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (θ : Vertex n → ℝ) (i0 : Fin n) :
    δ * |θ (Sum.inl i0) + θ (Sum.inr (σ i0))| - n * L ≤ Phi A (1 - δ) θ := by
  set b : Fin n → ℝ := fun i => θ (Sum.inl i) + θ (Sum.inr (σ i)) with hb
  set S := Finset.univ.filter (fun i => 0 < b i) with hS
  set w := fieldWeights (supportGraph A) (supportWeights A) θ with hw
  have hwnn : ∀ e, 0 ≤ w e := by
    intro e; rw [hw, fieldWeights_apply]; exact mul_nonneg (hA _ _) (Real.exp_pos _).le
  have hZ := Z_ge_of_matching A w hwnn _ (permEdge_matching A σ hσ S)
  rw [Finset.prod_map] at hZ
  have hterm : ∀ i, w (permEdge A σ hσ i) = A i (σ i) * Real.exp (b i) := by
    intro i; rw [hw, fieldWeights_apply]; rfl
  simp only [hterm] at hZ
  have hpos : ∀ i ∈ S, 0 < A i (σ i) * Real.exp (b i) := fun i _ => mul_pos (hσ i) (Real.exp_pos _)
  have hprodpos : 0 < ∏ i ∈ S, A i (σ i) * Real.exp (b i) := Finset.prod_pos hpos
  have hlogZ : ∑ i ∈ S, (Real.log (A i (σ i)) + b i) ≤ Real.log (Z (supportGraph A) w) := by
    have := Real.log_le_log hprodpos hZ
    rw [Real.log_prod (fun i hi => (hpos i hi).ne')] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.log_mul (hσ i).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1 : -(n * L) + ∑ i, max (b i) 0 ≤ ∑ i ∈ S, (Real.log (A i (σ i)) + b i) := by
    rw [Finset.sum_add_distrib]
    have hmax : ∑ i ∈ S, b i = ∑ i, max (b i) 0 := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with h
      · exact (max_eq_left h.le).symm
      · exact (max_eq_right (not_lt.mp h)).symm
    rw [hmax]
    have hL1 : ∑ i ∈ S, (-L) ≤ ∑ i ∈ S, Real.log (A i (σ i)) :=
      Finset.sum_le_sum (fun i _ => hL _ _ (hσ i))
    have hcard : (S.card : ℝ) ≤ n := by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at hL1
    nlinarith
  have hsumv : ∑ v, θ v = ∑ i, b i := sum_vertex_eq θ σ
  have hterm2 : ∀ i, δ * |b i| ≤ max (b i) 0 - (1 - δ) * b i := by
    intro i
    rcases le_or_gt 0 (b i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; linarith
    · rw [abs_of_neg h, max_eq_right h.le]; nlinarith
  have hsingle : δ * |b i0| ≤ ∑ i, (max (b i) 0 - (1 - δ) * b i) := by
    refine le_trans (hterm2 i0) ?_
    exact Finset.single_le_sum (f := fun i => max (b i) 0 - (1 - δ) * b i)
      (fun i _ => le_trans (mul_nonneg hδ0.le (abs_nonneg _)) (hterm2 i)) (Finset.mem_univ i0)
  have hPhi : Phi A (1 - δ) θ = Real.log (Z (supportGraph A) w) - (1 - δ) * ∑ i, b i := by
    unfold Phi dualObjective; rw [hsumv]
  rw [hPhi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsingle
  show δ * |b i0| - n * L ≤ _
  linarith


/-- Support graph of a matrix as a Mathlib simple graph on `Vertex n`. -/
def sg (A : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Vertex n) :=
  SimpleGraph.fromRel (fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ 0 < A i j)

noncomputable def root (A : Matrix (Fin n) (Fin n) ℝ) (x : Vertex n) : Vertex n :=
  Quot.out ((sg A).connectedComponentMk x)

lemma root_mk (A : Matrix (Fin n) (Fin n) ℝ) (x : Vertex n) :
    (sg A).connectedComponentMk (root A x) = (sg A).connectedComponentMk x := Quot.out_eq _

lemma root_reach (A : Matrix (Fin n) (Fin n) ℝ) (x : Vertex n) : (sg A).Reachable (root A x) x :=
  SimpleGraph.ConnectedComponent.exact (root_mk A x)

lemma root_eq_of_reach (A : Matrix (Fin n) (Fin n) ℝ) {x y : Vertex n} (h : (sg A).Reachable x y) :
    root A x = root A y := by
  unfold root; rw [SimpleGraph.ConnectedComponent.eq.mpr h]

def sgn : Vertex n → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

lemma sgn_mul_self (x : Vertex n) : sgn x * sgn x = 1 := by cases x <;> simp [sgn]

noncomputable def gauge (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (x : Vertex n) : ℝ :=
  θ x - sgn x * sgn (root A x) * θ (root A x)

lemma gauge_root (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (x : Vertex n) :
    gauge A θ (root A x) = 0 := by
  unfold gauge
  have : root A (root A x) = root A x := root_eq_of_reach A (root_reach A x)
  rw [this, sgn_mul_self]; ring

lemma gauge_edge (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (i j : Fin n) (h : 0 < A i j) :
    gauge A θ (Sum.inl i) + gauge A θ (Sum.inr j) = θ (Sum.inl i) + θ (Sum.inr j) := by
  have hadj : (sg A).Adj (Sum.inl i) (Sum.inr j) := by
    rw [sg, SimpleGraph.fromRel_adj]
    exact ⟨by simp, Or.inl ⟨i, j, rfl, rfl, h⟩⟩
  have hr := root_eq_of_reach A hadj.reachable
  unfold gauge; rw [hr]; simp [sgn]

lemma gauge_adj (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (H : ℝ)
    (hH : ∀ i j, 0 < A i j → |θ (Sum.inl i) + θ (Sum.inr j)| ≤ H) {a c : Vertex n}
    (h : (sg A).Adj a c) : |gauge A θ a + gauge A θ c| ≤ H := by
  rw [sg, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, j, rfl, rfl, hp⟩ | ⟨i, j, rfl, rfl, hp⟩
  · rw [gauge_edge A θ i j hp]; exact hH i j hp
  · rw [add_comm, gauge_edge A θ i j hp]; exact hH i j hp

lemma gauge_walk (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (H : ℝ)
    (hH : ∀ i j, 0 < A i j → |θ (Sum.inl i) + θ (Sum.inr j)| ≤ H) :
    ∀ {a b : Vertex n} (p : (sg A).Walk a b), |gauge A θ b| ≤ |gauge A θ a| + p.length * H := by
  intro a b p
  induction p with
  | nil => simp
  | @cons a c b hac p ih =>
    have h1 := gauge_adj A θ H hH hac
    have h2 : |gauge A θ c| ≤ |gauge A θ a| + |gauge A θ a + gauge A θ c| := by
      calc |gauge A θ c| = |(gauge A θ a + gauge A θ c) + (-gauge A θ a)| := by ring_nf
        _ ≤ |gauge A θ a + gauge A θ c| + |-gauge A θ a| := abs_add_le _ _
        _ = _ := by rw [abs_neg]; ring
    simp only [SimpleGraph.Walk.length_cons]; push_cast
    linarith

lemma gauge_bound (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (H : ℝ) (hH0 : 0 ≤ H)
    (hH : ∀ i j, 0 < A i j → |θ (Sum.inl i) + θ (Sum.inr j)| ≤ H) (x : Vertex n) :
    |gauge A θ x| ≤ 2 * n * H := by
  classical
  obtain ⟨p, hp, -⟩ := (root_reach A x).exists_path_of_dist
  have h1 := gauge_walk A θ H hH p
  rw [gauge_root, abs_zero, zero_add] at h1
  have h2 := hp.length_lt
  have hc : Fintype.card (Vertex n) = 2 * n := by simp; ring
  rw [hc] at h2
  have h3 : (p.length : ℝ) ≤ 2 * n := by exact_mod_cast h2.le
  nlinarith

end BOXAux

open BOXAux in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (p s : ℕ) (hs : 2 ≤ s) (hC : RoundedData C p) :
    ∃ θ : Vertex n → ℝ, IsMinimizer (Phi (realMatrix C) (targetMarginal s : ℝ)) θ ∧
      θ ∈ box n p s := by
  set A := realMatrix C with hAdef
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [hAdef, realMatrix]; exact_mod_cast (hC.1 i j).1
  have hA1 : ∀ i j, A i j ≤ 1 := fun i j => by
    simp only [hAdef, realMatrix]; exact_mod_cast (hC.1 i j).2
  have hper : 0 < A.permanent := lt_of_lt_of_le one_pos hC.2.2.1
  have hts : TotalSupport A := hC.2.2.2
  -- δ
  set δ : ℝ := (delta s : ℝ) with hδdef
  have hδq : delta s = 1 / (2 : ℚ) ^ s / 16 / (s + 1) := by
    simp [delta, eta, alpha]
  have hδ0 : 0 < δ := by
    rw [hδdef, hδq]; push_cast; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, hδq]; push_cast
    have h2 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ s ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    have h4 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ht : ((targetMarginal s : ℚ) : ℝ) = 1 - δ := by
    simp [targetMarginal, hδdef]
  rw [ht]
  -- minimizer from Lemma 2.3
  obtain ⟨θ0, hθ0⟩ := (DetPermanentApprox.Main.lemma_2_3 (by omega) A hA hper hts (1 - δ)
    (by linarith) (by linarith)).1
  -- log lower bound for entries
  set L : ℝ := p * Real.log 2 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hL : ∀ i j, 0 < A i j → -L ≤ Real.log (A i j) := by
    intro i j hij
    obtain ⟨k, hk⟩ := hC.2.1 i j
    have hAk : A i j = (k : ℝ) / 2 ^ p := by
      simp only [hAdef, realMatrix, hk]; push_cast; ring
    rw [hAk] at hij ⊢
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by
        have := hij; rw [div_pos_iff] at this
        rcases this with h | h
        · exact h.1
        · exact absurd h.2 (not_lt.mpr (by positivity))
      have : (1 : ℕ) ≤ k := by exact_mod_cast this
      exact_mod_cast this
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
    have : 0 ≤ Real.log k := Real.log_nonneg hk1
    rw [hLdef]; linarith
  -- Phi θ0 ≤ Phi 0 ≤ n² log 2
  have hPhi0 : Phi A (1 - δ) θ0 ≤ (n : ℝ) ^ 2 * Real.log 2 := by
    refine le_trans (hθ0 0) ?_
    unfold Phi dualObjective
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero]
    have hw0 : ∀ e, 0 ≤ fieldWeights (supportGraph A) (supportWeights A) 0 e := by
      intro e; rw [fieldWeights_apply]; simp [hA]
    have hw1 : ∀ e, fieldWeights (supportGraph A) (supportWeights A) 0 e ≤ 1 := by
      intro e; rw [fieldWeights_apply]; simp [hA1]
    have hz := Z_le A _ hw0 hw1
    have hzp := Z_pos A _ hw0
    calc Real.log (Z (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) 0))
        ≤ Real.log (2 ^ (n ^ 2)) := Real.log_le_log hzp hz
      _ = (n : ℝ) ^ 2 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  -- edge bound
  set H : ℝ := ((n : ℝ) ^ 2 + n * p) / δ with hHdef
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hH : ∀ i j, 0 < A i j → |θ0 (Sum.inl i) + θ0 (Sum.inr j)| ≤ H := by
    intro i j hij
    obtain ⟨σ, hσi, hσ⟩ := hts i j hij
    have hco := phi_coercive A hA L hL0 hL σ hσ δ hδ0 hδ1 θ0 i
    rw [hσi] at hco
    rw [hHdef, le_div_iff₀ hδ0]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have e1 : (n : ℝ) ^ 2 * Real.log 2 ≤ (n : ℝ) ^ 2 := by nlinarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
    have e2 : (n : ℝ) * L ≤ n * p := by
      rw [hLdef]
      have : (p : ℝ) * Real.log 2 ≤ p := by nlinarith
      exact mul_le_mul_of_nonneg_left this hn0
    nlinarith [abs_nonneg (θ0 (Sum.inl i) + θ0 (Sum.inr j))]
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  -- a perfect matching of the support
  obtain ⟨σ0, hσ0⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < A i (σ i) := by
    by_contra hcon
    push Not at hcon
    have : A.permanent = 0 := by
      unfold Matrix.permanent
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      obtain ⟨i, hi⟩ := hcon σ⁻¹
      have hz : A (σ (σ⁻¹ i)) (σ⁻¹ i) = 0 := by
        have h' : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
        rw [h']; exact le_antisymm hi (hA _ _)
      exact Finset.prod_eq_zero (Finset.mem_univ _) hz
    linarith
  refine ⟨gauge A θ0, ?_, ?_⟩
  · intro x
    rw [phi_congr A (1 - δ) σ0 hσ0 θ0 (gauge A θ0) (fun i j h => gauge_edge A θ0 i j h)]
    exact hθ0 x
  · intro v
    have hb := gauge_bound A θ0 H hH0 hH v
    refine le_trans hb (le_of_eq ?_)
    simp only [boxRadius, hHdef]
    push_cast
    rw [← hδdef]
    field_simp
