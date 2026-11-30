-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:21:36.217662+00:00
-- url     : https://prove2.me/submissions/bf6c1089-2c47-4f15-9d4b-624c925d149c

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel
import Definitions.hex_ed.hex_cb.Def_TriFreeEst247_Main_DenseCSP
import Theorems.hex_b8.hex_6f.Thm_TestingEstimation_Dense_dense_csp_subsampling
import Theorems.hex_ca.hex_d7.Thm_TestingEstimation_Dense_Main_chebyshev_average

open scoped ENNReal Pointwise

noncomputable section

namespace FE

open TriFreeEst247.Main

def distEquiv (β : Type) :
    (Fin 3 ↪ β) ≃ {p : β × β × β // p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1} where
  toFun v := ⟨(v 0, v 1, v 2), v.injective.ne (by decide), v.injective.ne (by decide),
    v.injective.ne (by decide)⟩
  invFun p := ⟨![p.1.1, p.1.2.1, p.1.2.2], by
    obtain ⟨⟨a, b, c⟩, h1, h2, h3⟩ := p
    dsimp only at h1 h2 h3
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> (first | exact absurd h h1 | exact absurd h h2 | exact absurd h h3 | exact absurd h.symm h1 | exact absurd h.symm h2 | exact absurd h.symm h3)⟩
  left_inv v := by
    ext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem emb_sum {β : Type} [Fintype β] [DecidableEq β] (f : β → β → β → ℝ) :
    ∑ v : Fin 3 ↪ β, f (v 0) (v 1) (v 2) =
      ∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ c ≠ a then f a b c else 0 := by
  classical
  rw [← Fintype.sum_equiv (distEquiv β).symm (fun p => f p.1.1 p.1.2.1 p.1.2.2)
    (fun v => f (v 0) (v 1) (v 2)) (fun p => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun p : β × β × β => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1)) (by simp)
    (fun p : β × β × β => f p.1 p.2.1 p.2.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

def inst {n : ℕ} {A : Type} (Q : CSP n A) : TestingEstimation.Dense.DenseCSP n 3 A where
  payoff v ζ := Q (v 0) (v 1) (v 2) (ζ 0) (ζ 1) (ζ 2)

def SU {n : ℕ} {A : Type} (Q : CSP n A) (U : Finset (Fin n)) (σ : Fin n → A) : ℝ := by
  classical
  exact ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U,
        if distinct3 x y z then Q x y z (σ x) (σ y) (σ z) else 0

theorem sampledOpt_def {n : ℕ} {A : Type} [Fintype A] (Q : CSP n A) (U : Finset (Fin n)) :
    sampledOpt Q U = ((n : ℝ) / (U.card : ℝ))^3 / (falling3 n : ℝ) * sSup (Set.range (SU Q U)) := rfl

theorem cspValue_def {n : ℕ} {A : Type} (Q : CSP n A) (σ : Fin n → A) :
    cspValue Q σ = SU Q Finset.univ σ / (falling3 n : ℝ) := rfl

theorem SU_eq {n : ℕ} {A : Type} (Q : CSP n A) (U : Finset (Fin n)) (σ : Fin n → A) :
    SU Q U σ = (U.card : ℝ)^3 *
      TestingEstimation.Dense.cspScore (inst Q) U (fun x => σ x.val) := by
  classical
  have key : ∑ v : Fin 3 ↪ {x // x ∈ U}, (inst Q).payoff (v.trans ⟨Subtype.val, Subtype.val_injective⟩)
      (fun i => σ (v i).val) = SU Q U σ := by
    have := emb_sum (β := {x // x ∈ U})
      (fun a b c => Q a.val b.val c.val (σ a.val) (σ b.val) (σ c.val))
    simp only [inst]
    refine this.trans ?_
    unfold SU
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold distinct3
    simp only [ne_eq, Subtype.ext_iff]
    congr 1
  unfold TestingEstimation.Dense.cspScore
  rw [key]
  rcases Nat.eq_zero_or_pos U.card with h | h
  · have : U = ∅ := Finset.card_eq_zero.mp h
    subst this; simp [SU]
  · have : (U.card : ℝ) ≠ 0 := by positivity
    field_simp

theorem sSup_SU {n : ℕ} {A : Type} [Nonempty A] (Q : CSP n A) (U : Finset (Fin n)) :
    sSup (Set.range (SU Q U)) = (U.card : ℝ)^3 * TestingEstimation.Dense.cspValue (inst Q) U := by
  classical
  have hset : Set.range (SU Q U) =
      ((U.card : ℝ)^3) • Set.range (TestingEstimation.Dense.cspScore (inst Q) U) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, ⟨fun x => σ x.val, rfl⟩, (SU_eq Q U σ).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨fun x => if h : x ∈ U then z ⟨x, h⟩ else Classical.arbitrary A, ?_⟩
      rw [SU_eq]
      congr 2
      funext x
      simp [x.2]
  rw [hset, Real.sSup_smul_of_nonneg (by positivity)]
  rfl

theorem sampledOpt_eq {n : ℕ} {A : Type} [Fintype A] [Nonempty A] (Q : CSP n A)
    (U : Finset (Fin n)) (hU : U.card ≠ 0) :
    sampledOpt Q U = (n : ℝ)^3 / (falling3 n : ℝ) * TestingEstimation.Dense.cspValue (inst Q) U := by
  rw [sampledOpt_def, sSup_SU]
  have : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU
  field_simp

theorem cspOpt_eq {n : ℕ} {A : Type} [Fintype A] [Nonempty A] (Q : CSP n A) :
    cspOpt Q = (n : ℝ)^3 / (falling3 n : ℝ) * TestingEstimation.Dense.optimum (inst Q) := by
  classical
  have hset : Set.range (cspValue Q) = ((falling3 n : ℝ)⁻¹) • Set.range (SU Q Finset.univ) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, by rw [cspValue_def]; ring⟩
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, by rw [cspValue_def]; ring⟩
  unfold cspOpt
  rw [hset, Real.sSup_smul_of_nonneg (by positivity), sSup_SU]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold TestingEstimation.Dense.optimum
  ring

theorem sampledOpt_congr {n : ℕ} {A : Type} [Fintype A] (Q Q' : CSP n A) (U : Finset (Fin n))
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Q x y z = Q' x y z) : sampledOpt Q U = sampledOpt Q' U := by
  rw [sampledOpt_def, sampledOpt_def]
  congr 3
  funext σ
  unfold SU
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
    Finset.sum_congr rfl fun z hz => ?_
  rw [h x hx y hy z hz]

open QAlgorithms

def listTree {ι κ α : Type} [DecidableEq ι] (g : (ι → κ) → α) :
    List ι → (ι → κ) → DecisionTree ι κ α
  | [], acc => .leaf (g acc)
  | i :: L, acc => .node i (fun v => listTree g L (Function.update acc i v))

theorem listTree_eval {ι κ α : Type} [DecidableEq ι] (g : (ι → κ) → α) (L : List ι)
    (acc x : ι → κ) :
    (listTree g L acc).eval x = g (fun j => if j ∈ L then x j else acc j) := by
  induction L generalizing acc with
  | nil => simp [listTree, DecisionTree.eval]
  | cons i L ih =>
    simp only [listTree, DecisionTree.eval]
    rw [ih]
    congr 1
    funext j
    by_cases hj : j ∈ L
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hj, hji]

theorem listTree_queries {ι κ α : Type} [DecidableEq ι] (g : (ι → κ) → α) (L : List ι)
    (acc x : ι → κ) : (listTree g L acc).queries x = L.length := by
  induction L generalizing acc with
  | nil => simp [listTree, DecisionTree.queries]
  | cons i L ih =>
    simp only [listTree, DecisionTree.queries, ih, List.length_cons]
    omega

open Classical in
theorem outputProb_uniform {Ω ι κ α : Type} [Fintype Ω] [Nonempty Ω]
    (T : Ω → DecisionTree ι κ α) (x : ι → κ) (E : α → Prop) :
    outputProb ((PMF.uniformOfFintype Ω).map T) x E =
      ∑ ω, if E ((T ω).eval x) then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold outputProb
  rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Function.comp, PMF.uniformOfFintype_apply]
  by_cases h : E ((T ω).eval x) <;> simp [h]

theorem makesAtMost_uniform {Ω ι κ α : Type} [Fintype Ω] [Nonempty Ω]
    (T : Ω → DecisionTree ι κ α) (q : ℕ) (h : ∀ ω x, (T ω).queries x ≤ q) :
    RandMakesAtMost ((PMF.uniformOfFintype Ω).map T) q := by
  intro t ht x
  rw [PMF.support_map] at ht
  obtain ⟨ω, _, rfl⟩ := ht
  exact h ω x

open Classical in
theorem five_sixths {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    (h : (∑ ω, if P ω then (0:ℝ) else 1) / (Fintype.card Ω : ℝ) ≤ 1 / 6) :
    (5 / 6 : ℝ≥0∞) ≤ ∑ ω, if P ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ ω, (if P ω then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0) =
      ENNReal.ofReal ((∑ ω, if P ω then (1:ℝ) else 0) / Fintype.card Ω) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ENNReal.ofReal_div_of_pos hN]
    simp [div_eq_mul_inv]
  rw [hsum]
  have hsplit : (∑ ω, if P ω then (1:ℝ) else 0) + (∑ ω, if P ω then (0:ℝ) else 1) =
      Fintype.card Ω := by
    rw [← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P ω <;> simp [hp]
  have : (5/6 : ℝ) ≤ (∑ ω, if P ω then (1:ℝ) else 0) / Fintype.card Ω := by
    rw [le_div_iff₀ hN]
    rw [div_le_iff₀ hN] at h
    linarith
  calc (5 / 6 : ℝ≥0∞) = ENNReal.ofReal (5/6) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal this

theorem K_bounds (n : ℕ) (hn : 3 ≤ n) :
    0 ≤ (n : ℝ)^3 / (falling3 n : ℝ) ∧ (n : ℝ)^3 / (falling3 n : ℝ) ≤ 9 / 2 := by
  have hf : (falling3 n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    unfold falling3
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (falling3 n : ℝ) := by rw [hf]; apply mul_pos; apply mul_pos <;> linarith; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpos, hf]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) (by linarith : (0:ℝ) ≤ n), sq_nonneg ((n:ℝ) - 3)]

theorem payoffs_of_dense {n : ℕ} {A : Type} [Fintype A] (Q : CSP n A) (hQ : isDense Q) :
    TestingEstimation.Dense.PayoffsIn01 (inst Q) := by
  intro v ζ
  have hd : distinct3 (v 0) (v 1) (v 2) :=
    ⟨v.injective.ne (by decide), v.injective.ne (by decide), v.injective.ne (by decide)⟩
  exact (hQ.2.2 _ _ _ hd).1 _ _ _

theorem cspScore_bounds {n : ℕ} {A : Type} (I : TestingEstimation.Dense.DenseCSP n 3 A)
    (hI : TestingEstimation.Dense.PayoffsIn01 I) (U : Finset (Fin n)) (z : {x // x ∈ U} → A) :
    0 ≤ TestingEstimation.Dense.cspScore I U z ∧ TestingEstimation.Dense.cspScore I U z ≤ 1 := by
  unfold TestingEstimation.Dense.cspScore
  have h0 : 0 ≤ ∑ v : Fin 3 ↪ {u // u ∈ U},
      I.payoff (v.trans ⟨Subtype.val, Subtype.val_injective⟩) (fun i => z (v i)) :=
    Finset.sum_nonneg fun v _ => (hI _ _).1
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos U.card with h | h
  · simp [h]
  · have hc : (0:ℝ) < (U.card : ℝ)^3 := by positivity
    rw [div_le_one hc]
    calc _ ≤ ∑ v : Fin 3 ↪ {u // u ∈ U}, (1:ℝ) := Finset.sum_le_sum fun v _ => (hI _ _).2
      _ = ((U.card).descFactorial 3 : ℝ) := by
          simp [Fintype.card_embedding_eq]
      _ ≤ (U.card : ℝ)^3 := by exact_mod_cast Nat.descFactorial_le_pow _ _

def ofOracle {n : ℕ} {A : Type} (y : Fin n × Fin n × Fin n → (A × A × A → ℝ)) : CSP n A :=
  fun a b c α β γ => y (a, b, c) (α, β, γ)

def bigS {n m r : ℕ} (ω : Fin r → {U : Finset (Fin n) // U.card = m}) :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.biUnion (fun j => (ω j).1 ×ˢ (ω j).1 ×ˢ (ω j).1)

def gOut {n m r : ℕ} {A : Type} [Fintype A] (ω : Fin r → {U : Finset (Fin n) // U.card = m})
    (y : Fin n × Fin n × Fin n → (A × A × A → ℝ)) : ℝ :=
  (∑ j, sampledOpt (ofOracle y) (ω j).1) / r

def sampTree {n m r : ℕ} (A : Type) [Fintype A] (ω : Fin r → {U : Finset (Fin n) // U.card = m}) :
    DecisionTree (Fin n × Fin n × Fin n) (A × A × A → ℝ) ℝ :=
  listTree (gOut ω) (bigS ω).toList (fun _ _ => 0)

theorem sampTree_eval {n m r : ℕ} {A : Type} [Fintype A]
    (ω : Fin r → {U : Finset (Fin n) // U.card = m}) (Q : CSP n A) :
    (sampTree A ω).eval (cspOracle Q) = (∑ j, sampledOpt Q (ω j).1) / r := by
  unfold sampTree
  rw [listTree_eval]
  unfold gOut
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  apply sampledOpt_congr
  intro a ha b hb c hc
  have hmem : (a, b, c) ∈ (bigS ω).toList := by
    rw [Finset.mem_toList]
    unfold bigS
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [ha, hb, hc]⟩
  funext α β γ
  simp only [ofOracle, hmem, if_true, cspOracle]

theorem sampTree_queries {n m r : ℕ} {A : Type} [Fintype A]
    (ω : Fin r → {U : Finset (Fin n) // U.card = m}) (x) :
    (sampTree A ω).queries x ≤ r * m^3 := by
  unfold sampTree
  rw [listTree_queries, Finset.length_toList]
  unfold bigS
  calc _ ≤ ∑ j, ((ω j).1 ×ˢ (ω j).1 ×ˢ (ω j).1).card := Finset.card_biUnion_le
    _ = ∑ j : Fin r, m^3 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Finset.card_product, (ω j).2]; ring
    _ = r * m^3 := by simp

theorem large_case {A : Type} [Fintype A] [Nonempty A] {n m r : ℕ} (hn : 3 ≤ n) (hm : m ≤ n) (hm0 : m ≠ 0)
    (hr : 0 < r) (ζ δ ε1 : ℝ) (hδ : 0 < δ) (hacc : 9 / 2 * (δ + ε1) ≤ ζ)
    (hrδ : 1 / (4 * (r : ℝ) * δ^2) ≤ 1 / 6)
    (hsub : ∀ Q : CSP n A, isDense Q →
      |TestingEstimation.Dense.sampleValue (inst Q) m - TestingEstimation.Dense.optimum (inst Q)| ≤ ε1
      ∧ ∀ U : Finset (Fin n), IsGreatest (Set.range (TestingEstimation.Dense.cspScore (inst Q) U))
          (TestingEstimation.Dense.cspValue (inst Q) U)) :
    ∃ alg : CSPAlgorithm n A, RandMakesAtMost alg (r * m^3) ∧
      ∀ Q : CSP n A, isDense Q →
        (5 / 6 : ℝ≥0∞) ≤ outputProb alg (cspOracle Q) (fun z => |z - cspOpt Q| ≤ ζ) := by
  classical
  have : Nonempty {U : Finset (Fin n) // U.card = m} := by
    obtain ⟨U, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := m)
      (by simpa using hm)
    exact ⟨⟨U, hU.2⟩⟩
  refine ⟨(PMF.uniformOfFintype (Fin r → {U : Finset (Fin n) // U.card = m})).map (sampTree A),
    makesAtMost_uniform _ _ fun ω x => sampTree_queries ω x, fun Q hQ => ?_⟩
  obtain ⟨hε, hgr⟩ := hsub Q hQ
  obtain ⟨hK0, hK1⟩ := K_bounds n hn
  set K := (n : ℝ)^3 / (falling3 n : ℝ) with hK
  set Y : {U : Finset (Fin n) // U.card = m} → ℝ :=
    fun U => TestingEstimation.Dense.cspValue (inst Q) U.1 with hY
  have hYb : ∀ U, 0 ≤ Y U ∧ Y U ≤ 1 := by
    intro U
    obtain ⟨⟨z, hz⟩, _⟩ := hgr U.1
    simp only [hY, ← hz]
    exact cspScore_bounds _ (payoffs_of_dense Q hQ) _ _
  have hcheb := TestingEstimation.Dense.Main.chebyshev_average r hr Y hYb δ hδ
  have hsv : TestingEstimation.Dense.sampleValue (inst Q) m = TestingEstimation.Dense.mean Y := rfl
  rw [outputProb_uniform]
  apply five_sixths
  have hpt : ∀ ω : Fin r → {U : Finset (Fin n) // U.card = m},
      (if |(sampTree A ω).eval (cspOracle Q) - cspOpt Q| ≤ ζ then (0:ℝ) else 1) ≤
      (if δ < |(∑ i, Y (ω i)) / r - TestingEstimation.Dense.mean Y| then (1:ℝ) else 0) := by
    intro ω
    by_cases hb : δ < |(∑ i, Y (ω i)) / r - TestingEstimation.Dense.mean Y|
    · rw [if_pos hb]; split_ifs <;> norm_num
    · rw [if_neg hb, if_pos]
      push Not at hb
      rw [sampTree_eval, cspOpt_eq]
      have hj : ∀ j, sampledOpt Q (ω j).1 = K * Y (ω j) := fun j => by
        rw [sampledOpt_eq Q _ (by rw [(ω j).2]; exact hm0)]
      simp only [hj, ← Finset.mul_sum]
      rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hK0]
      have h1 : |(∑ i, Y (ω i)) / r - TestingEstimation.Dense.optimum (inst Q)| ≤ δ + ε1 := by
        rw [← hsv] at hb
        calc _ = |((∑ i, Y (ω i)) / r - TestingEstimation.Dense.sampleValue (inst Q) m) +
              (TestingEstimation.Dense.sampleValue (inst Q) m - TestingEstimation.Dense.optimum (inst Q))| := by
                ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb hε)
      calc K * _ ≤ 9 / 2 * (δ + ε1) := mul_le_mul hK1 h1 (abs_nonneg _) (by norm_num)
        _ ≤ ζ := hacc
  have hcard : (0:ℝ) < Fintype.card (Fin r → {U : Finset (Fin n) // U.card = m}) := by
    exact_mod_cast Fintype.card_pos
  calc _ ≤ (∑ ω : Fin r → {U : Finset (Fin n) // U.card = m},
        (if δ < |(∑ i, Y (ω i)) / r - TestingEstimation.Dense.mean Y| then (1:ℝ) else 0)) /
          (Fintype.card (Fin r → {U : Finset (Fin n) // U.card = m}) : ℝ) := by
        gcongr with ω; exact hpt ω
    _ ≤ 1 / (4 * r * δ^2) := by
        refine le_of_eq_of_le ?_ hcheb
        unfold TestingEstimation.Dense.mean
        congr 1
    _ ≤ 1 / 6 := hrδ

theorem small_case {A : Type} [Fintype A] (n : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ alg : CSPAlgorithm n A, RandMakesAtMost alg (n^3) ∧
      ∀ Q : CSP n A, (5 / 6 : ℝ≥0∞) ≤ outputProb alg (cspOracle Q) (fun z => |z - cspOpt Q| ≤ ζ) := by
  classical
  let t : DecisionTree (Fin n × Fin n × Fin n) (A × A × A → ℝ) ℝ :=
    listTree (fun y => cspOpt (ofOracle y)) (Finset.univ : Finset (Fin n × Fin n × Fin n)).toList
      (fun _ _ => 0)
  refine ⟨(PMF.uniformOfFintype Unit).map (fun _ => t), makesAtMost_uniform _ _ fun ω x => ?_,
    fun Q => ?_⟩
  · simp only [t]
    rw [listTree_queries, Finset.length_toList, Finset.card_univ]
    simp [Fintype.card_prod]; ring_nf; rfl
  · rw [outputProb_uniform]
    have he : t.eval (cspOracle Q) = cspOpt Q := by
      simp only [t]
      rw [listTree_eval]
      congr 1
      funext a b c α β γ
      simp [ofOracle, cspOracle]
    simp only [he, sub_self, abs_zero, hζ, if_true, Finset.univ_unique, Finset.sum_singleton,
      Fintype.card_unit, Nat.cast_one, inv_one]
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num

theorem param_bounds (c Cs ζ Qr : ℝ) (hc : 0 < c) (hCs : 0 < Cs) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hQ : 2 ≤ Qr) :
    let M := max Cs 1
    let a := 2 * (9 + 9 * M)
    let W := 2 * Real.log Qr / ζ
    let θ := ζ / (9 * M)
    let L2 := TestingEstimation.Dense.logTwo (Qr * ((3:ℕ):ℝ)^2 / θ)
    1 ≤ W ∧ 0 < L2 ∧
    c * ((3:ℕ):ℝ)^12 * (θ^6)⁻¹ * L2^2 + 1 ≤ (c * 3^12 * (9 * M)^6 * a^2 + 1) * W^8 ∧
    c^2 * ((3:ℕ):ℝ)^24 * (θ^13)⁻¹ * L2^4 ≤ (c^2 * 3^24 * (9 * M)^13 * a^4) * W^17 ∧
    122 / ζ^2 + 1 ≤ 123 * W^2 := by
  intro M a W θ L2
  have hM1 : 1 ≤ M := le_max_right _ _
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hℓ : Real.log 2 ≤ Real.log Qr := Real.log_le_log (by norm_num) hQ
  have hW1 : 1 / ζ ≤ W := by
    simp only [W]
    rw [div_le_div_iff_of_pos_right hζ]; linarith
  have hζinv : 1 < 1 / ζ := by rw [lt_div_iff₀ hζ]; linarith
  have hW : 1 ≤ W := by linarith
  have hℓW : Real.log Qr ≤ W := by
    simp only [W]
    rw [le_div_iff₀ hζ]; nlinarith
  have hθ : 0 < θ := by positivity
  have hθinv : θ⁻¹ ≤ 9 * M * W := by
    simp only [θ]
    rw [inv_div, div_le_iff₀ hζ]
    have : 1 ≤ W * ζ := by rw [div_le_iff₀ hζ] at hW1; linarith
    nlinarith
  have hθ1 : θ < 1 := by
    simp only [θ]; rw [div_lt_one (by positivity)]; nlinarith
  have harg : 1 < Qr * ((3:ℕ):ℝ)^2 / θ := by
    rw [lt_div_iff₀ hθ]; push_cast; nlinarith
  have hlogarg_pos : 0 < Real.log (Qr * ((3:ℕ):ℝ)^2 / θ) := Real.log_pos harg
  have hlogarg : Real.log (Qr * ((3:ℕ):ℝ)^2 / θ) ≤ (9 + 9 * M) * W := by
    rw [Real.log_div (by positivity) hθ.ne', Real.log_mul (by positivity) (by positivity)]
    have h9 : Real.log (((3:ℕ):ℝ)^2) ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((3:ℕ):ℝ)^2)
      push_cast at this ⊢; linarith
    have hθl : -Real.log θ ≤ θ⁻¹ := by
      rw [← Real.log_inv]
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ); linarith
    nlinarith
  have hL2pos : 0 < L2 := by
    simp only [L2, TestingEstimation.Dense.logTwo]; positivity
  have hL2 : L2 ≤ a * W := by
    simp only [L2, a, TestingEstimation.Dense.logTwo]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨hW, hL2pos, ?_, ?_, ?_⟩
  · have hW8 : 1 ≤ W^8 := one_le_pow₀ hW
    have : c * ((3:ℕ):ℝ)^12 * (θ^6)⁻¹ * L2^2 ≤ c * 3^12 * (9 * M)^6 * a^2 * W^8 := by
      rw [← inv_pow]
      have h1 : θ⁻¹^6 ≤ (9 * M * W)^6 := pow_le_pow_left₀ (by positivity) hθinv 6
      have h2 : L2^2 ≤ (a * W)^2 := pow_le_pow_left₀ hL2pos.le hL2 2
      push_cast
      calc c * 3^12 * θ⁻¹^6 * L2^2 ≤ c * 3^12 * (9 * M * W)^6 * (a * W)^2 := by gcongr
        _ = _ := by ring
    nlinarith
  · rw [← inv_pow]
    have h1 : θ⁻¹^13 ≤ (9 * M * W)^13 := pow_le_pow_left₀ (by positivity) hθinv 13
    have h2 : L2^4 ≤ (a * W)^4 := pow_le_pow_left₀ hL2pos.le hL2 4
    push_cast
    calc c^2 * 3^24 * θ⁻¹^13 * L2^4 ≤ c^2 * 3^24 * (9 * M * W)^13 * (a * W)^4 := by gcongr
      _ = _ := by ring
  · have h1 : 1 / ζ^2 ≤ W^2 := by
      rw [one_div, ← inv_pow, ← one_div]; exact pow_le_pow_left₀ (by positivity) hW1 2
    have h2 : 1 ≤ W^2 := one_le_pow₀ hW
    have h3 : 122 / ζ^2 = 122 * (1 / ζ^2) := by ring
    linarith

end FE

open TriFreeEst247.Main FE

theorem solution :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ (A : Type) [Fintype A], 2 ≤ Fintype.card A →
      ∀ n : ℕ, 3 ≤ n → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
        ∃ q : ℕ, (q : ℝ) ≤ C * ζ⁻¹^d * (Real.log (Fintype.card A : ℝ))^d ∧
        ∃ alg : CSPAlgorithm n A, QAlgorithms.RandMakesAtMost alg q ∧
          ∀ Q : CSP n A, isDense Q →
            (5 / 6 : ℝ≥0∞) ≤ outputProb alg (cspOracle Q) (fun z => |z - cspOpt Q| ≤ ζ) := by
  obtain ⟨c, Cs, hc, hCs, hsub⟩ := TestingEstimation.Dense.dense_csp_subsampling
  refine ⟨(123 * (c * 3^12 * (9 * max Cs 1)^6 * (2 * (9 + 9 * max Cs 1))^2 + 1)^3 +
      (c^2 * 3^24 * (9 * max Cs 1)^13 * (2 * (9 + 9 * max Cs 1))^4 +
        (c * 3^12 * (9 * max Cs 1)^6 * (2 * (9 + 9 * max Cs 1))^2 + 1))^3) * 2^51, 51,
    by positivity, ?_⟩
  intro A _ hA n hn ζ hζ hζ1
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hQ : (2:ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
  obtain ⟨hW, hL2, hmB, hNB, hrB⟩ := param_bounds c Cs ζ (Fintype.card A) hc hCs hζ hζ1 hQ
  set M := max Cs 1 with hM
  set a := 2 * (9 + 9 * M) with ha
  set Bm := c * 3^12 * (9 * M)^6 * a^2 + 1 with hBm
  set BN := c^2 * 3^24 * (9 * M)^13 * a^4 with hBN
  set W := 2 * Real.log (Fintype.card A : ℝ) / ζ with hWdef
  set θ := ζ / (9 * M) with hθ
  set L2 := TestingEstimation.Dense.logTwo ((Fintype.card A : ℝ) * ((3:ℕ):ℝ)^2 / θ) with hL2def
  set m := ⌈c * ((3:ℕ):ℝ)^12 * (θ^6)⁻¹ * L2^2⌉₊ with hm
  set N0 := c^2 * ((3:ℕ):ℝ)^24 * (θ^13)⁻¹ * L2^4 with hN0
  set r := ⌈122 / ζ^2⌉₊ with hr
  have hM1 : 1 ≤ M := le_max_right _ _
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]; nlinarith
  have hWpow : W^51 = 2^51 * ζ⁻¹^51 * (Real.log (Fintype.card A : ℝ))^51 := by
    rw [hWdef]; ring
  have hBm0 : 0 ≤ Bm := by positivity
  have hBN0 : 0 ≤ BN := by positivity
  have hmR : (m : ℝ) ≤ Bm * W^8 := (Nat.ceil_lt_add_one (by positivity)).le.trans hmB
  have hrR : (r : ℝ) ≤ 123 * W^2 := (Nat.ceil_lt_add_one (by positivity)).le.trans hrB
  have hW0 : 0 ≤ W := by linarith
  have hfinal : ∀ x : ℝ, x ≤ (123 * Bm^3 + (BN + Bm)^3) * W^51 →
      x ≤ (123 * Bm^3 + (BN + Bm)^3) * 2^51 * ζ⁻¹^51 * (Real.log (Fintype.card A : ℝ))^51 := by
    intro x hx; rw [hWpow] at hx; linarith
  by_cases hbig : N0 ≤ n ∧ m ≤ n
  · have hm0 : m ≠ 0 := by
      rw [hm]; exact (Nat.ceil_pos.mpr (by positivity)).ne'
    have hr0 : 0 < r := Nat.ceil_pos.mpr (by positivity)
    obtain ⟨alg, halg, hsucc⟩ := large_case (A := A) hn hbig.2 hm0 hr0 ζ (ζ / 9) (Cs * θ)
      (by positivity)
      (by
        have : Cs * θ ≤ ζ / 9 := by
          rw [hθ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : Cs ≤ M := le_max_left _ _
          nlinarith
        linarith)
      (by
        have hr1 : 122 / ζ^2 ≤ (r : ℝ) := Nat.le_ceil _
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [div_le_iff₀ (by positivity)] at hr1
        nlinarith)
      (fun Q hQd => by
        have h := hsub 3 (by norm_num) A θ hθ0 hθ1 n (inst Q) (payoffs_of_dense Q hQd)
        exact h hbig.1 hbig.2)
    refine ⟨r * m^3, ?_, alg, halg, hsucc⟩
    apply hfinal
    push_cast
    have h1 : (m : ℝ)^3 ≤ (Bm * W^8)^3 := pow_le_pow_left₀ (by positivity) hmR 3
    have hW26 : W^26 ≤ W^51 := pow_le_pow_right₀ hW (by norm_num)
    calc (r : ℝ) * (m : ℝ)^3 ≤ (123 * W^2) * (Bm * W^8)^3 := by gcongr
      _ = 123 * Bm^3 * W^26 := by ring
      _ ≤ 123 * Bm^3 * W^51 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_nonneg (add_nonneg hBN0 hBm0) 3)) (pow_nonneg hW0 51)
  · obtain ⟨alg, halg, hsucc⟩ := small_case (A := A) n ζ hζ.le
    refine ⟨n^3, ?_, alg, halg, fun Q _ => hsucc Q⟩
    apply hfinal
    have hW8 : W^8 ≤ W^17 := pow_le_pow_right₀ hW (by norm_num)
    have hn' : (n : ℝ) ≤ (BN + Bm) * W^17 := by
      rcases not_and_or.mp hbig with h | h
      · have h' : (n : ℝ) ≤ N0 := (lt_of_not_ge h).le
        calc (n : ℝ) ≤ N0 := h'
          _ ≤ BN * W^17 := hNB
          _ ≤ (BN + Bm) * W^17 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hW0 17)
      · have h' : (n : ℝ) ≤ m := by exact_mod_cast (lt_of_not_ge h).le
        calc (n : ℝ) ≤ m := h'
          _ ≤ Bm * W^8 := hmR
          _ ≤ Bm * W^17 := mul_le_mul_of_nonneg_left hW8 hBm0
          _ ≤ (BN + Bm) * W^17 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hW0 17)
    rw [Nat.cast_pow]
    have h1 : (n : ℝ)^3 ≤ ((BN + Bm) * W^17)^3 := pow_le_pow_left₀ (by positivity) hn' 3
    calc (n : ℝ)^3 ≤ ((BN + Bm) * W^17)^3 := h1
      _ = (BN + Bm)^3 * W^51 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hW0 51)
