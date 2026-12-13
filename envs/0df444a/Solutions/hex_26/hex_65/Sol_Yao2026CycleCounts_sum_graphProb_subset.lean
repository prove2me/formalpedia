-- Prove2me | solution 1 for Yao2026CycleCounts.sum_graphProb_subset
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:46:20.400931+00:00
-- url     : https://prove2.me/submissions/7166a524-adf7-4881-b749-cf66e682e698

import Mathlib
import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
set_option autoImplicit false

open Finset Filter Topology

namespace Yao2026CycleCounts



/-- `ρ` is symmetric. -/
theorem rho_comm {N : ℕ} (u v : ZMod N) : rho u v = rho v u := by
  unfold rho
  exact min_comm _ _

/-- `ρ(u, v) = 0` exactly when `u = v`. -/
theorem rho_eq_zero_iff {N : ℕ} [NeZero N] (u v : ZMod N) : rho u v = 0 ↔ u = v := by
  unfold rho
  constructor
  · intro h
    rcases Nat.min_eq_zero_iff.mp h with h1 | h1
    · exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h1)
    · exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h1)).symm
  · rintro rfl
    simp

/-- `ρ` is translation invariant. -/
theorem rho_add_right {N : ℕ} (u v w : ZMod N) : rho (u + w) (v + w) = rho u v := by
  unfold rho
  congr 2 <;> ring_nf

/-- `2 ρ(u, v) ≤ N`. -/
theorem two_mul_rho_le {N : ℕ} [NeZero N] (u v : ZMod N) : 2 * rho u v ≤ N := by
  unfold rho
  by_cases h : u - v = 0
  · simp [h]
  · have hs : (u - v).val + (v - u).val = N := by
      have : NeZero (u - v) := ⟨h⟩
      have h2 := ZMod.val_neg_of_ne_zero (u - v)
      rw [neg_sub] at h2
      have hlt := ZMod.val_lt (u - v)
      omega
    omega



/-- `p(u, v) ≥ 0` for `c ≥ 0`. -/
theorem edgeProb_nonneg {N : ℕ} {c α : ℝ} (hc : 0 ≤ c) (u v : ZMod N) :
    0 ≤ edgeProb c α u v := by
  unfold edgeProb
  apply le_min _ zero_le_one
  apply div_nonneg hc
  apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `p(u, v) ≤ 1`. -/
theorem edgeProb_le_one {N : ℕ} (c α : ℝ) (u v : ZMod N) : edgeProb c α u v ≤ 1 :=
  min_le_right _ _

/-- `p` is symmetric. -/
theorem edgeProb_comm {N : ℕ} (c α : ℝ) (u v : ZMod N) :
    edgeProb c α u v = edgeProb c α v u := by
  unfold edgeProb
  rw [rho_comm]

/-- `p` is invariant under rotations of the circle. -/
theorem edgeProb_add_right {N : ℕ} (c α : ℝ) (u v w : ZMod N) :
    edgeProb c α (u + w) (v + w) = edgeProb c α u v := by
  unfold edgeProb
  rw [rho_add_right]

/-- For `α > 0` there are no loops: `p(u, u) = 0`. -/
theorem edgeProb_self {N : ℕ} {c α : ℝ} (hα : 0 < α) (u : ZMod N) : edgeProb c α u u = 0 := by
  unfold edgeProb rho
  simp [Real.zero_rpow hα.ne']

/-- The edge probability on an unordered pair. -/
theorem pEdge_mk {N : ℕ} (c α : ℝ) (u v : ZMod N) : pEdge c α s(u, v) = edgeProb c α u v := rfl

/-- When `c N^(α-1) ≤ 1` the cap `min {·, 1}` is inactive:
`p(u, v) = c N^(α-1) ρ(u, v)^(-α)` for `u ≠ v`. -/
theorem edgeProb_eq_of_cap {N : ℕ} [NeZero N] {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hcap : c * (N : ℝ) ^ (α - 1) ≤ 1) {u v : ZMod N} (huv : u ≠ v) :
    edgeProb c α u v = c * (N : ℝ) ^ (α - 1) * (rho u v : ℝ) ^ (-α) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr : (1 : ℝ) ≤ rho u v := by
    have : rho u v ≠ 0 := fun h => huv ((rho_eq_zero_iff u v).mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hr0 : (0 : ℝ) < rho u v := by linarith
  have key : c / ((N : ℝ) ^ (1 - α) * (rho u v : ℝ) ^ α)
      = c * (N : ℝ) ^ (α - 1) * (rho u v : ℝ) ^ (-α) := by
    rw [Real.rpow_neg hr0.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hN.le]
    field_simp
  unfold edgeProb
  rw [key, min_eq_left]
  have h1 : (rho u v : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have h2 : 0 ≤ c * (N : ℝ) ^ (α - 1) := mul_nonneg hc (Real.rpow_nonneg hN.le _)
  calc c * (N : ℝ) ^ (α - 1) * (rho u v : ℝ) ^ (-α) ≤ c * (N : ℝ) ^ (α - 1) * 1 := by
        gcongr
    _ ≤ 1 := by linarith



/-- For `t ⊆ S`, a product of `if e ∈ t then f e else g e` over `S` splits over `t` and `S \ t`. -/
theorem prod_ite_mem_split {β : Type*} [DecidableEq β] (S t : Finset β) (ht : t ⊆ S)
    (f g : β → ℝ) :
    (∏ e ∈ S, if e ∈ t then f e else g e) = (∏ e ∈ t, f e) * ∏ e ∈ S \ t, g e := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext e
  simp [Finset.mem_sdiff]

/-- The graph probabilities sum to one over all edge sets. -/
theorem sum_graphProb (N : ℕ) [NeZero N] (c α : ℝ) :
    ∑ E ∈ (offDiag N).powerset, graphProb N c α E = 1 := by
  have h := Finset.prod_add (fun e => pEdge c α e) (fun e => 1 - pEdge c α e) (offDiag N)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro E hE
  exact prod_ite_mem_split _ _ (Finset.mem_powerset.mp hE) _ _

/-- Independence of edges: the probability that a given set `C` of possible edges is present
is `∏_{e ∈ C} p_e`. -/
theorem sum_graphProb_subset_arch (N : ℕ) [NeZero N] (c α : ℝ) (C : Finset (Sym2 (ZMod N)))
    (hC : C ⊆ offDiag N) :
    ∑ E ∈ (offDiag N).powerset, (if C ⊆ E then graphProb N c α E else 0)
      = ∏ e ∈ C, pEdge c α e := by
  set S := offDiag N
  have h := Finset.prod_add (fun e => pEdge c α e)
    (fun e => if e ∈ C then 0 else 1 - pEdge c α e) S
  have lhs : (∏ e ∈ S, (pEdge c α e + if e ∈ C then 0 else 1 - pEdge c α e))
      = ∏ e ∈ C, pEdge c α e := by
    have : ∀ e, (pEdge c α e + if e ∈ C then 0 else 1 - pEdge c α e)
        = if e ∈ C then pEdge c α e else 1 := by
      intro e; split_ifs <;> ring
    simp only [this]
    rw [prod_ite_mem_split S C hC, Finset.prod_const_one, mul_one]
  rw [lhs] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro E hE
  have hES : E ⊆ S := Finset.mem_powerset.mp hE
  unfold graphProb
  rw [prod_ite_mem_split S E hES]
  split_ifs with hCE
  · congr 1
    apply Finset.prod_congr rfl
    intro e he
    have : e ∉ C := fun hc => (Finset.mem_sdiff.mp he).2 (hCE hc)
    simp [this]
  · obtain ⟨e, heC, heE⟩ := Finset.not_subset.mp hCE
    rw [Finset.prod_eq_zero (i := e) (Finset.mem_sdiff.mpr ⟨hC heC, heE⟩) (by simp [heC]),
      mul_zero]

open Classical in
/-- First-moment formula: `E[C_k] = Σ_{C k-cycle} ∏_{e ∈ C} p_e`, the sum running over the
`k`-cycles made of possible edges. -/
theorem expCycles_eq (N : ℕ) [NeZero N] (c α : ℝ) (k : ℕ) :
    expCycles N c α k = ∑ C ∈ (offDiag N).powerset with IsCycleEdges k C,
      ∏ e ∈ C, pEdge c α e := by
  unfold expCycles
  have hcount : ∀ E ∈ (offDiag N).powerset, (cycleCount k E : ℝ)
      = ∑ C ∈ (offDiag N).powerset with IsCycleEdges k C, if C ⊆ E then (1 : ℝ) else 0 := by
    intro E hE
    have hES : E ⊆ offDiag N := Finset.mem_powerset.mp hE
    rw [Finset.sum_boole, Finset.filter_filter]
    unfold cycleCount
    congr 2
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans hES, h2, h1⟩
    · rintro ⟨_, h2, h3⟩; exact ⟨h3, h2⟩
  rw [Finset.sum_congr rfl (fun E hE => by rw [hcount E hE])]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C hC
  have hCS : C ⊆ offDiag N := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  rw [← sum_graphProb_subset_arch N c α C hCS]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs <;> simp



/-- `a(0) = 2 ∫_0^{1/2} u^(-α) du = 2^α / (1 - α)` for `α < 1`. -/
theorem aInt_zero {α : ℝ} (hα1 : α < 1) : aInt α 0 = 2 ^ α / (1 - α) := by
  unfold aInt
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [integral_rpow (Or.inl (by linarith))]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1, Real.zero_rpow (by linarith), sub_zero]
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have h2 : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
  rw [h2, show α - 1 = -(1 - α) by ring, Real.rpow_neg (by norm_num)]
  have h3 : (0 : ℝ) < 2 ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp

/-- Remark 2.8: `c a(0) = λ = 2^α c / (1 - α)`. -/
theorem c_mul_aInt_zero {c α : ℝ} (hα1 : α < 1) : c * aInt α 0 = lam c α := by
  rw [aInt_zero hα1, lam]
  ring

/-- Corollary 2.2: `λ < 1` exactly when `c < c_crit = (1 - α) / 2^α`. -/
theorem lam_lt_one_iff {c α : ℝ} (hα1 : α < 1) : lam c α < 1 ↔ c < (1 - α) / 2 ^ α := by
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (0 : ℝ) < 1 - α := by linarith
  unfold lam
  rw [div_lt_one h1, lt_div_iff₀ h2]
  constructor <;> intro h <;> linarith

/-- `A_α > 0` for `0 < α < 1`. -/
theorem Aconst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < Aconst α := by
  unfold Aconst
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi * α / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith
  have hg : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hp : 0 < (2 * Real.pi) ^ (α - 1) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- The exponent `1 - k(1 - α)` of Theorem 2.4(iii) is positive exactly when `α > α_k`. -/
theorem exponent_pos_iff {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    0 < 1 - (k : ℝ) * (1 - α) ↔ alphaK k < α := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold alphaK
  constructor
  · intro h
    have : (k : ℝ) * (1 - α) < 1 := by linarith
    have : 1 - α < 1 / k := by rw [lt_div_iff₀ hk']; linarith
    linarith
  · intro h
    have : 1 - α < 1 / k := by linarith
    rw [lt_div_iff₀ hk'] at this
    linarith

/-- `α < 2/3` exactly when `α < α_k` for every `k ≥ 3` (the range of Theorem 2.7). -/
theorem lt_two_thirds_iff (α : ℝ) : α < 2 / 3 ↔ ∀ k : ℕ, 3 ≤ k → α < alphaK k := by
  constructor
  · intro h k hk
    unfold alphaK
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk'
    linarith
  · intro h
    have := h 3 le_rfl
    unfold alphaK at this
    norm_num at this
    linarith

/-- The inequality used in Section 3: `|x^k - y^k| ≤ k |x - y| max(|x|, |y|)^(k-1)`. -/
theorem abs_pow_sub_pow_le_max (x y : ℝ) (k : ℕ) :
    |x ^ k - y ^ k| ≤ k * |x - y| * max |x| |y| ^ (k - 1) := by
  rw [← geom_sum₂_mul, abs_mul]
  have hM : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
  have hsum : |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)| ≤ k * max |x| |y| ^ (k - 1) := by
    calc |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)|
        ≤ ∑ i ∈ Finset.range k, |x ^ i * y ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, max |x| |y| ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k - 1 := by
            have := Finset.mem_range.mp hi; omega
          rw [abs_mul, abs_pow, abs_pow]
          calc |x| ^ i * |y| ^ (k - 1 - i)
              ≤ max |x| |y| ^ i * max |x| |y| ^ (k - 1 - i) := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = max |x| |y| ^ (k - 1) := by
                rw [← pow_add]; congr 1; omega
      _ = k * max |x| |y| ^ (k - 1) := by simp
  calc |∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)| * |x - y|
      ≤ k * max |x| |y| ^ (k - 1) * |x - y| := by gcongr
    _ = k * |x - y| * max |x| |y| ^ (k - 1) := by ring

/-- Proof of Theorem 2.4(iii), lower bound: the weight of the cycle `0, 1, ..., k-1`,
counted with the factor `N/(2k)`, equals `c^k / (2k (k-1)^α) · N^(1 - k(1-α))` when the cap is
inactive. -/
theorem lower_bound_weight {N c α : ℝ} (hN : 0 < N) {k : ℕ} (hk : 2 ≤ k) :
    N / (2 * k) * (c * N ^ (α - 1)) ^ (k - 1) * (c * N ^ (α - 1) * ((k : ℝ) - 1) ^ (-α))
      = c ^ k / (2 * k * ((k : ℝ) - 1) ^ α) * N ^ (1 - k * (1 - α)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hexp : (1 : ℝ) - ((j + 1 : ℕ) : ℝ) * (1 - α) = 1 + (α - 1) * (j : ℝ) + (α - 1) := by
    push_cast; ring
  rw [hexp, Real.rpow_add hN, Real.rpow_add hN, Real.rpow_one, Real.rpow_mul hN.le,
    Real.rpow_natCast, Real.rpow_neg hk1.le, mul_pow, pow_succ c j]
  have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) - 1 := hk1
  have hpos : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) - 1) ^ α := Real.rpow_pos_of_pos this _
  field_simp

/-- Proof of Theorem 2.4(i): with `β = 1 - α` and `kβ > 1`, the exponents of the two walk
factors in the remainder bound satisfy `(1 - sβ)_+ + (1 - (k-s)β)_+ < 1` for `2 ≤ s ≤ k - 2`,
so `R_k = O(N^(-δ))` for some `δ > 0`. -/
theorem remainder_exponent_lt_one {β : ℝ} (hβ : 0 < β) {k s : ℕ} (hkβ : 1 < k * β)
    (hs : 2 ≤ s) (hsk : s + 2 ≤ k) :
    max (1 - s * β) 0 + max (1 - ((k : ℝ) - s) * β) 0 < 1 := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsk' : (s : ℝ) + 2 ≤ k := by exact_mod_cast hsk
  have h1 : 0 < (s : ℝ) * β := by positivity
  have h2 : 0 < ((k : ℝ) - s) * β := mul_pos (by linarith) hβ
  rcases le_total (1 - s * β) 0 with ha | ha <;>
    rcases le_total (1 - ((k : ℝ) - s) * β) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; norm_num
  · rw [max_eq_right ha, max_eq_left hb]; linarith
  · rw [max_eq_left ha, max_eq_right hb]; linarith
  · rw [max_eq_left ha, max_eq_left hb]
    have : (k : ℝ) * β = s * β + ((k : ℝ) - s) * β := by ring
    linarith

/-- Proposition 2.5 (the series part): for `μ > 0`, `Σ_k μ^k / (2k) < ∞` exactly when `μ < 1`. -/
theorem summable_pow_div_iff {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℕ => μ ^ k / (2 * k)) ↔ μ < 1 := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    apply Real.not_summable_natCast_inv
    have h2 : Summable (fun k : ℕ => 2 * (μ ^ k / (2 * k))) := h.mul_left 2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hp : 1 ≤ μ ^ k := one_le_pow₀ hge
      rw [show 2 * (μ ^ k / (2 * (k : ℝ))) = μ ^ k / k by field_simp]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hp hk'.le
  · intro h
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one hμ.le h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (1 : ℝ) ≤ 2 * k := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact div_le_self (by positivity) hk'

/-- Remark 2.8: `γ_k = (λ^k / (2k)) (1 + 2 Σ_{m ≥ 1} (a(m)/a(0))^k)`. -/
theorem gammaK_eq_lam {c α : ℝ} (hα1 : α < 1) (k : ℕ) :
    gammaK c α k = lam c α ^ k / (2 * k) *
      (1 + 2 * ∑' m : ℕ, (aInt α (m + 1) / aInt α 0) ^ k) := by
  have ha0 : 0 < aInt α 0 := by
    rw [aInt_zero hα1]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  have hak : 0 < aInt α 0 ^ k := pow_pos ha0 k
  rw [← c_mul_aInt_zero hα1, gammaK]
  simp only [div_pow]
  rw [tsum_div_const, mul_pow]
  field_simp



/-- The expected degree of vertex `0` in the random graph is `λ_N = Σ_v p(0, v)`
(Proposition 2.1, first line of the proof). -/
theorem expDegree_eq (N : ℕ) [NeZero N] (c : ℝ) {α : ℝ} (hα : 0 < α) :
    ∑ E ∈ (offDiag N).powerset, graphProb N c α E * degree 0 E = meanDegree N c α := by
  classical
  unfold meanDegree degree
  have hdeg : ∀ E : Finset (Sym2 (ZMod N)),
      ((univ.filter (fun w => s(0, w) ∈ E)).card : ℝ)
        = ∑ v : ZMod N, if s(0, v) ∈ E then (1 : ℝ) else 0 := by
    intro E
    rw [Finset.sum_boole]
  simp only [hdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · subst hv
    rw [edgeProb_self hα]
    apply Finset.sum_eq_zero
    intro E hE
    have hES := Finset.mem_powerset.mp hE
    have : s((0 : ZMod N), 0) ∉ E := by
      intro h
      have := Finset.mem_filter.mp (hES h)
      exact this.2 (Sym2.mk_isDiag_iff.mpr rfl)
    simp [this]
  · have hmem : s((0 : ZMod N), v) ∈ offDiag N := by
      unfold offDiag
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact fun h => hv h.symm
    have h := sum_graphProb_subset_arch N c α {s((0 : ZMod N), v)} (by simpa using hmem)
    rw [Finset.prod_singleton, pEdge_mk] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro E _
    simp only [Finset.singleton_subset_iff]
    split_ifs <;> simp
end Yao2026CycleCounts



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Yao2026CycleCounts in
theorem solution (N : ℕ) [NeZero N] (c α : ℝ) (C : Finset (Sym2 (ZMod N)))
    (hC : C ⊆ offDiag N) :
    ∑ E ∈ (offDiag N).powerset, (if C ⊆ E then graphProb N c α E else 0)
      = ∏ e ∈ C, pEdge c α e := by
  apply Yao2026CycleCounts.sum_graphProb_subset_arch <;> assumption
