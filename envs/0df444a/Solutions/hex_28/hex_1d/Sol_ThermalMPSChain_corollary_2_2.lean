-- Prove2me | solution 1 for ThermalMPSChain.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:15:45.499732+00:00
-- url     : https://prove2.me/submissions/0d991d2e-7478-4db3-abff-0da663ac438a

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
import Theorems.hex_6d.hex_5a.Thm_ThermalMPSChain_theorem_8_1
import Theorems.hex_d1.hex_0e.Thm_ThermalMPSChain_theorem_6_3
import Theorems.hex_67.hex_92.Thm_ThermalMPSChain_observation_5_7
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace W312

variable {m : ℕ}

/-- `I ⊗ B` on `m + 1` qubits -/
def lift (B : Op m) : Op (m + 1) := fun x y =>
  (if x 0 = y 0 then 1 else 0) * B (Fin.tail x) (Fin.tail y)

/-- the block of `F` with the first qubit in `|0⟩` -/
def restr (F : Op (m + 1)) : Op m := fun x y => F (Fin.cons 0 x) (Fin.cons 0 y)

lemma sum_split {M : Type} [AddCommMonoid M] (f : Config (m + 1) → M) :
    ∑ x, f x = ∑ a : Fin 2, ∑ x : Config m, f (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 2)) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl)).symm

lemma lift_mul (A B : Op m) : lift A * lift B = lift (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, lift]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with hy | hy <;> simp [hx, hy]

lemma lift_ct (A : Op m) : (lift A)ᴴ = lift Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, lift, star_mul']
  by_cases h : x 0 = y 0
  · simp [h]
  · have h' : ¬ y 0 = x 0 := fun e => h e.symm
    simp [h, h']

lemma lift_one : lift (1 : Op m) = 1 := by
  ext x y
  simp only [lift, Matrix.one_apply]
  by_cases h0 : x 0 = y 0
  · by_cases ht : Fin.tail x = Fin.tail y
    · have hxy : x = y := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
      simp [hxy]
    · have hxy : x ≠ y := fun hxy => ht (by rw [hxy])
      simp [hxy, ht]
  · have hxy : x ≠ y := fun hxy => h0 (by rw [hxy])
    simp [hxy, h0]

lemma lift_add (A B : Op m) : lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, Matrix.add_apply]; ring

lemma lift_zero : lift (0 : Op m) = 0 := by
  ext x y; simp [lift]

lemma lift_smul (c : ℂ) (A : Op m) : lift (c • A) = c • lift A := by
  ext x y; simp only [lift, Matrix.smul_apply, smul_eq_mul]; ring

lemma lift_sub (A B : Op m) : lift (A - B) = lift A - lift B := by
  ext x y; simp only [lift, Matrix.sub_apply]; ring

lemma cons_tail_ne (a : Fin 2) (z : Config (m + 1)) (i : Fin (m + 1)) (hi : i ≠ 0) :
    (Fin.cons a (Fin.tail z) : Config (m + 1)) i = z i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  simp [Fin.cons_succ, Fin.tail]

lemma lift_restr (F : Op (m + 1)) (S : Set (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ S)
    (hF : IsSupportedOn F S) : F = lift (restr F) := by
  obtain ⟨OS, hOS⟩ := hF
  have hne : ∀ i : ↥S, i.1 ≠ 0 := fun i h => h0 (h ▸ i.2)
  ext x y
  simp only [lift, restr]
  by_cases hxy : x 0 = y 0
  · rw [if_pos hxy, one_mul, hOS x y, hOS]
    have hres : ∀ z : Config (m + 1), (fun i : ↥S => (Fin.cons 0 (Fin.tail z) : Config (m + 1)) i.1) =
        (fun i : ↥S => z i.1) := fun z => funext fun i => cons_tail_ne 0 z i.1 (hne i)
    rw [hres x, hres y]
    congr 1
    apply propext
    constructor
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [cons_tail_ne 0 x i hi0, cons_tail_ne 0 y i hi0]; exact h i hi
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; exact hxy
      · have := h i hi
        rwa [cons_tail_ne 0 x i hi0, cons_tail_ne 0 y i hi0] at this
  · rw [if_neg hxy, zero_mul, hOS x y, if_neg]
    intro h
    exact hxy (h 0 h0)

lemma lift_list (l : List (Op m)) : (l.map lift).prod = lift l.prod := by
  induction l with
  | nil => simp [lift_one]
  | cons A l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, lift_mul]

lemma prod_split (X : ℕ → Op (m + 1)) :
    ((List.range' 1 (m + 1)).map X).reverse.prod =
      ((List.range' 2 m).map X).reverse.prod * X 1 := by
  rw [List.range'_succ]
  simp [List.reverse_cons, List.prod_append]

lemma range'_two (m : ℕ) : List.range' 2 m = (List.range' 1 m).map (· + 1) := by
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  omega

lemma prod_lift (X : ℕ → Op (m + 1)) (X' : ℕ → Op m)
    (h : ∀ i ∈ Finset.Icc 1 m, X (i + 1) = lift (X' i)) :
    ((List.range' 2 m).map X).reverse.prod = lift (((List.range' 1 m).map X').reverse.prod) := by
  have h1 : (List.range' 2 m).map X = ((List.range' 1 m).map X').map lift := by
    rw [List.map_map, range'_two, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'_1] at hi
    simp only [Function.comp]
    exact h i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  rw [h1, ← List.map_reverse, lift_list]

lemma prod_lift_fwd (X : ℕ → Op (m + 1)) (X' : ℕ → Op m)
    (h : ∀ i ∈ Finset.Icc 1 m, X (i + 1) = lift (X' i)) :
    ((List.range' 2 m).map X).prod = lift (((List.range' 1 m).map X').prod) := by
  have h1 : (List.range' 2 m).map X = ((List.range' 1 m).map X').map lift := by
    rw [List.map_map, range'_two, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'_1] at hi
    simp only [Function.comp]
    exact h i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  rw [h1, lift_list]

lemma restr_supp (F : Op (m + 1)) (a b : ℕ) (ha : 2 ≤ a)
    (hF : IsSupportedOn F (siteSet (m + 1) a b)) : IsSupportedOn (restr F) (siteSet m (a - 1) (b - 1)) := by
  obtain ⟨OS, hOS⟩ := hF
  have hmem : ∀ i' : Fin m, i'.succ ∈ siteSet (m + 1) a b ↔ i' ∈ siteSet m (a - 1) (b - 1) := by
    intro i'
    simp only [siteSet, Set.mem_ofPred_eq, Fin.val_succ]
    omega
  have hne : ∀ i : ↥(siteSet (m + 1) a b), i.1 ≠ 0 := by
    intro i h
    have := i.2
    rw [h] at this
    simp only [siteSet, Set.mem_ofPred_eq, Fin.val_zero] at this
    omega
  let pr : ↥(siteSet (m + 1) a b) → ↥(siteSet m (a - 1) (b - 1)) := fun i =>
    ⟨i.1.pred (hne i), (hmem _).mp (by rw [Fin.succ_pred]; exact i.2)⟩
  refine ⟨fun u v => OS (fun i => u (pr i)) (fun i => v (pr i)), fun x' y' => ?_⟩
  simp only [restr]
  rw [hOS]
  have hcond : (∀ i, i ∉ siteSet (m + 1) a b →
      (Fin.cons 0 x' : Config (m + 1)) i = (Fin.cons 0 y' : Config (m + 1)) i) ↔
      (∀ i', i' ∉ siteSet m (a - 1) (b - 1) → x' i' = y' i') := by
    constructor
    · intro h i' hi'
      have := h i'.succ (fun hs => hi' ((hmem i').mp hs))
      simpa using this
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        simp only [Fin.cons_succ]
        exact h j (fun hj => hi ((hmem j).mpr hj))
  have harg : ∀ z' : Config m, (fun i : ↥(siteSet (m + 1) a b) => (Fin.cons 0 z' : Config (m + 1)) i.1) =
      (fun i => (fun i' : ↥(siteSet m (a - 1) (b - 1)) => z' i') (pr i)) := by
    intro z'
    funext i
    simp only [pr]
    have h := Fin.succ_pred i.1 (hne i)
    rw [show (Fin.cons 0 z' : Config (m + 1)) i.1 =
      (Fin.cons 0 z' : Config (m + 1)) ((i.1.pred (hne i)).succ) by rw [h], Fin.cons_succ]
  by_cases hc : ∀ i', i' ∉ siteSet m (a - 1) (b - 1) → x' i' = y' i'
  · rw [if_pos (hcond.mpr hc), if_pos hc, harg x', harg y']
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]

/-- support transports up under `lift` -/
lemma lift_supp (B : Op m) (a b : ℕ) (ha : 1 ≤ a)
    (hB : IsSupportedOn B (siteSet m a b)) : IsSupportedOn (lift B) (siteSet (m + 1) (a + 1) (b + 1)) := by
  obtain ⟨OS, hOS⟩ := hB
  have hmem : ∀ i' : Fin m, i'.succ ∈ siteSet (m + 1) (a + 1) (b + 1) ↔ i' ∈ siteSet m a b := by
    intro i'
    simp only [siteSet, Set.mem_ofPred_eq, Fin.val_succ]
    omega
  have h0 : (0 : Fin (m + 1)) ∉ siteSet (m + 1) (a + 1) (b + 1) := by
    simp only [siteSet, Set.mem_ofPred_eq, Fin.val_zero]
    omega
  let up : ↥(siteSet m a b) → ↥(siteSet (m + 1) (a + 1) (b + 1)) := fun i =>
    ⟨i.1.succ, (hmem _).mpr i.2⟩
  refine ⟨fun u v => OS (fun i => u (up i)) (fun i => v (up i)), fun x y => ?_⟩
  simp only [lift]
  rw [hOS]
  have hcond : (∀ i, i ∉ siteSet (m + 1) (a + 1) (b + 1) → x i = y i) ↔
      (x 0 = y 0 ∧ ∀ i', i' ∉ siteSet m a b → Fin.tail x i' = Fin.tail y i') := by
    constructor
    · intro h
      refine ⟨h 0 h0, fun i' hi' => ?_⟩
      exact h i'.succ (fun hs => hi' ((hmem i').mp hs))
    · rintro ⟨h0', h⟩ i hi
      by_cases hi0 : i = 0
      · subst hi0; exact h0'
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        exact h j (fun hj => hi ((hmem j).mpr hj))
  by_cases hx0 : x 0 = y 0
  · by_cases hc : ∀ i', i' ∉ siteSet m a b → Fin.tail x i' = Fin.tail y i'
    · rw [if_pos hx0, if_pos hc, if_pos (hcond.mpr ⟨hx0, hc⟩), one_mul]
      rfl
    · rw [if_pos hx0, if_neg hc, if_neg (fun h => hc (hcond.mp h).2), mul_zero]
  · rw [if_neg hx0, zero_mul, if_neg (fun h => hx0 (hcond.mp h).1)]

lemma restr_lift (B : Op m) : restr (lift B) = B := by
  ext x y
  simp [restr, lift, Fin.cons_zero, Fin.tail_cons]

lemma lift_sum {ι : Type} (t : Finset ι) (A : ι → Op m) :
    lift (∑ i ∈ t, A i) = ∑ i ∈ t, lift (A i) := by
  ext x y
  simp only [lift, Matrix.sum_apply, Finset.mul_sum]

/-- the embedding `v ↦ |0⟩ ⊗ v` -/
noncomputable def emb (v : EuclideanSpace ℂ (Config m)) : EuclideanSpace ℂ (Config (m + 1)) :=
  WithLp.toLp 2 (fun x => if x 0 = 0 then v (Fin.tail x) else 0)

lemma emb_norm (v : EuclideanSpace ℂ (Config m)) : ‖emb v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [sum_split, Fin.sum_univ_two]
  simp [emb, Fin.cons_zero, Fin.tail_cons]

lemma emb_apply (B : Op m) (v : EuclideanSpace ℂ (Config m)) :
    Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) (emb v) =
      emb (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v) := by
  ext x
  have h1 : (Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) (emb v)) x =
      ((lift B) *ᵥ WithLp.ofLp (emb v)) x := by
    rw [← Matrix.ofLp_toEuclideanCLM]
  have h2 : (emb (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v)) x =
      if x 0 = 0 then (B *ᵥ WithLp.ofLp v) (Fin.tail x) else 0 := by
    simp only [emb]
    rw [← Matrix.ofLp_toEuclideanCLM]
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct, lift, emb]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  by_cases hx : x 0 = 0
  · simp [hx]
  · have hx1 : x 0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h
      · exact absurd h hx
      · exact h
    simp [hx1]

lemma opNorm_le_lift (B : Op m) : opNorm B ≤ opNorm (lift B) := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← emb_norm (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v), ← emb_apply, ← emb_norm v]
  exact ContinuousLinearMap.le_opNorm _ _

lemma opNorm_lift_le (B : Op m) : opNorm (lift B) ≤ opNorm B := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  set T := Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B with hT
  set va : Fin 2 → EuclideanSpace ℂ (Config m) :=
    fun a => WithLp.toLp 2 (fun x' => v (Fin.cons a x')) with hva
  have hval : ∀ x : Config (m + 1),
      (Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) v) x =
        (T (va (x 0))) (Fin.tail x) := by
    intro x
    have h1 : (Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) v) x =
        ((lift B) *ᵥ WithLp.ofLp v) x := by
      rw [← Matrix.ofLp_toEuclideanCLM]
    have h2 : (T (va (x 0))) (Fin.tail x) = (B *ᵥ WithLp.ofLp (va (x 0))) (Fin.tail x) := by
      rw [hT, ← Matrix.ofLp_toEuclideanCLM]
    rw [h1, h2]
    simp only [Matrix.mulVec, dotProduct, lift, hva]
    rw [sum_split]
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with hx | hx <;> simp [hx]
  have hsq : ‖Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) v‖ ^ 2 =
      ∑ a : Fin 2, ‖T (va a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [sum_split]
    apply Finset.sum_congr rfl
    intro a _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro x' _
    rw [hval]
    simp
  have hv : ‖v‖ ^ 2 = ∑ a : Fin 2, ‖va a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [sum_split]
    apply Finset.sum_congr rfl
    intro a _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hle : ‖Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) v‖ ^ 2 ≤
      (‖T‖ * ‖v‖) ^ 2 := by
    rw [hsq, mul_pow, hv, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp hle

lemma lift_pow (A : Op m) (k : ℕ) : lift (A ^ k) = (lift A) ^ k := by
  induction k with
  | zero => simp [lift_one]
  | succ k ih => rw [pow_succ, pow_succ, ← lift_mul, ih]

lemma lift_qsmul (q : ℚ) (A : Op m) : lift (q • A) = q • lift A := by
  ext x y
  simp only [lift, Matrix.smul_apply]
  rw [mul_smul_comm]

lemma lift_continuous : Continuous (fun A : Op m => lift A) := by
  unfold lift
  fun_prop

lemma restr_continuous : Continuous (fun A : Op (m + 1) => restr A) := by
  unfold restr
  fun_prop

/-- `lift` as an additive monoid hom -/
def liftAdd : Op m →+ Op (m + 1) where
  toFun := lift
  map_zero' := lift_zero
  map_add' := lift_add

lemma lift_tsum (f : ℕ → Op m) : lift (∑' k, f k) = ∑' k, lift (f k) :=
  Function.LeftInverse.map_tsum f (g := (liftAdd : Op m →+ Op (m + 1)))
    lift_continuous restr_continuous restr_lift

lemma lift_exp (A : Op m) : lift (NormedSpace.exp A) = NormedSpace.exp (lift A) := by
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat, lift_tsum]
  congr 1
  funext k
  rw [lift_qsmul, lift_pow]

end W312

namespace W312

variable {m : ℕ}

/-- every local term is Hermitian -/
def HermTerms {n K : ℕ} (G : KLocalLine n K) : Prop :=
  ∀ j ∈ Finset.Icc 1 (n + 1 - K), (G.term j).IsHermitian

lemma restr_herm (F : Op (m + 1)) (h : F.IsHermitian) : (restr F).IsHermitian := by
  unfold Matrix.IsHermitian at h ⊢
  ext x y
  have := congrFun (congrFun h (Fin.cons 0 x)) (Fin.cons 0 y)
  simp only [Matrix.conjTranspose_apply] at this ⊢
  simp only [restr]
  exact this

lemma herm_sum {n : ℕ} {ι : Type} (t : Finset ι) (A : ι → Op n) (h : ∀ i ∈ t, (A i).IsHermitian) :
    (∑ i ∈ t, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi)

/-- the Hamiltonian on sites `2, …, m+1` (the terms `j ≥ 2`), moved to a chain of `m` sites -/
def restrH {K : ℕ} (G : KLocalLine (m + 1) K) (hG : HermTerms G) : KLocalLine m K where
  term j := restr (G.term (j + 1))
  two_le := G.two_le
  supported := by
    intro j hj
    have hK := G.two_le
    have hj' : j + 1 ∈ Finset.Icc 1 (m + 1 + 1 - K) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have := restr_supp _ (j + 1) (j + 1 + K - 1) (by simp only [Finset.mem_Icc] at hj; omega)
      (G.supported (j + 1) hj')
    have e1 : j + 1 - 1 = j := by omega
    have e2 : j + 1 + K - 1 - 1 = j + K - 1 := by omega
    rw [e1, e2] at this
    exact this
  norm_le := by
    intro j hj
    have hK := G.two_le
    have hj' : j + 1 ∈ Finset.Icc 1 (m + 1 + 1 - K) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have h0 : (0 : Fin (m + 1)) ∉ siteSet (m + 1) (j + 1) (j + 1 + K - 1) := by
      simp only [siteSet, Set.mem_ofPred_eq, Fin.val_zero]
      simp only [Finset.mem_Icc] at hj
      omega
    calc opNorm (restr (G.term (j + 1))) ≤ opNorm (lift (restr (G.term (j + 1)))) :=
          opNorm_le_lift _
      _ = opNorm (G.term (j + 1)) := by
          rw [← lift_restr _ _ h0 (G.supported (j + 1) hj')]
      _ ≤ 1 := G.norm_le _ hj'
  hermitian := by
    apply herm_sum
    intro j hj
    have hK := G.two_le
    have hj' : j + 1 ∈ Finset.Icc 1 (m + 1 + 1 - K) := by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    exact restr_herm _ (hG (j + 1) hj')

lemma restrH_herm {K : ℕ} (G : KLocalLine (m + 1) K) (hG : HermTerms G) :
    HermTerms (restrH G hG) := by
  intro j hj
  have hK := G.two_le
  have hj' : j + 1 ∈ Finset.Icc 1 (m + 1 + 1 - K) := by
    simp only [Finset.mem_Icc] at hj ⊢; omega
  exact restr_herm _ (hG (j + 1) hj')

lemma hamRest_eq {K : ℕ} (G : KLocalLine (m + 1) K) (hG : HermTerms G) :
    G.hamRest = lift (restrH G hG).ham := by
  have hK := G.two_le
  unfold KLocalLine.hamRest KLocalLine.ham KLocalLine.hamFirst
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m + 1 + 1 - K))
    (fun j => 1 ∈ Finset.Icc j (j + K - 1)), add_sub_cancel_left]
  have hset : (Finset.Icc 1 (m + 1 + 1 - K)).filter (fun j => ¬ 1 ∈ Finset.Icc j (j + K - 1)) =
      (Finset.Icc 1 (m + 1 - K)).map (addRightEmbedding 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, Finset.sum_map, lift_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [addRightEmbedding_apply]
  have hj' : j + 1 ∈ Finset.Icc 1 (m + 1 + 1 - K) := by
    simp only [Finset.mem_Icc] at hj ⊢; omega
  have h0 : (0 : Fin (m + 1)) ∉ siteSet (m + 1) (j + 1) (j + 1 + K - 1) := by
    simp only [siteSet, Set.mem_ofPred_eq, Fin.val_zero]
    simp only [Finset.mem_Icc] at hj
    omega
  exact lift_restr _ _ h0 (G.supported (j + 1) hj')

lemma expNeg_lift (b : ℝ) (A : Op m) : expNeg b (lift A) = lift (expNeg b A) := by
  unfold expNeg
  rw [← lift_smul, lift_exp]

/-- the window size of Theorem 8.1 at inverse temperature `β/2` -/
noncomputable def mw (K : ℕ) (γ β : ℝ) : ℕ :=
  ⌈Real.exp (max (2 * (β / 2)) 1 * ((K : ℝ) * (5 + Real.log (1 / γ))))⌉₊

theorem claim (K : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ (n : ℕ) (G : KLocalLine n K), HermTerms G →
    ∃ (M X : ℕ → Op n) (F : ℕ → ℕ → Op n),
      (∀ i ∈ Finset.Icc 1 n, IsSupportedOn (M i) (siteSet n i (i + mw K γ β - 1))) ∧
      (∀ i ∈ Finset.Icc 1 n, X i = 1 + ∑ ℓ ∈ Finset.Icc 1 (n - i + 1), F i ℓ) ∧
      (∀ i ∈ Finset.Icc 1 n, ∀ ℓ ∈ Finset.Icc 1 (n - i + 1),
        IsSupportedOn (F i ℓ) (siteSet n i (i + ℓ - 1)) ∧ opNorm (F i ℓ) ≤ γ ^ ℓ) ∧
      expNeg (β / 2) G.ham =
        ((List.range' 1 n).map M).prod * ((List.range' 1 n).map X).reverse.prod := by
  intro n
  induction n with
  | zero =>
    intro G _
    refine ⟨fun _ => 1, fun _ => 1, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · have hK := G.two_le
      have h0 : G.ham = 0 := by
        unfold KLocalLine.ham
        have : Finset.Icc 1 (0 + 1 - K) = ∅ := by
          ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [this, Finset.sum_empty]
      simp only [List.range'_zero, List.map_nil, List.reverse_nil, List.prod_nil, mul_one]
      rw [h0]
      unfold expNeg
      rw [smul_zero, NormedSpace.exp_zero]
  | succ n ih =>
    intro G hG
    obtain ⟨M₀, X₀, hM₀, hX₀, hE⟩ :=
      ThermalMPSChain.theorem_8_1 (n + 1) K (by omega) G γ hγ0 hγ1 (β / 2) (by positivity)
    obtain ⟨_, F₀, hF₀, hX₀eq⟩ := hX₀
    obtain ⟨M', X', F', hM', hX', hF', hE'⟩ := ih (restrH G hG) (restrH_herm G hG)
    refine ⟨fun i => if i = 1 then M₀ else lift (M' (i - 1)),
      fun i => if i = 1 then X₀ else lift (X' (i - 1)),
      fun i ℓ => if i = 1 then F₀ ℓ else lift (F' (i - 1) ℓ), ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h1 : i = 1
      · subst h1
        simp only [if_true]
        have : 1 + mw K γ β - 1 = mw K γ β := by omega
        rw [this]
        exact hM₀
      · simp only [h1, if_false]
        have hi' : i - 1 ∈ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc] at hi ⊢; omega
        have := lift_supp (M' (i - 1)) (i - 1) (i - 1 + mw K γ β - 1)
          (by simp only [Finset.mem_Icc] at hi'; omega) (hM' (i - 1) hi')
        have e1 : i - 1 + 1 = i := by simp only [Finset.mem_Icc] at hi; omega
        have e2 : i - 1 + mw K γ β - 1 + 1 = i + mw K γ β - 1 := by
          simp only [Finset.mem_Icc] at hi; omega
        rw [e1, e2] at this
        exact this
    · intro i hi
      by_cases h1 : i = 1
      · subst h1
        simp only [if_true]
        rw [show n + 1 - 1 + 1 = n + 1 by omega]
        exact hX₀eq
      · simp only [h1, if_false]
        have hi' : i - 1 ∈ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc] at hi ⊢; omega
        rw [hX' (i - 1) hi', lift_add, lift_one, lift_sum]
        have e : n - (i - 1) + 1 = n + 1 - i + 1 := by
          simp only [Finset.mem_Icc] at hi; omega
        rw [e]
    · intro i hi ℓ hℓ
      by_cases h1 : i = 1
      · subst h1
        simp only [if_true]
        have hℓ' : ℓ ∈ Finset.Icc 1 (n + 1) := by
          simp only [Finset.mem_Icc] at hℓ ⊢; omega
        have := hF₀ ℓ hℓ'
        rw [show 1 + ℓ - 1 = ℓ by omega]
        exact this
      · simp only [h1, if_false]
        have hi' : i - 1 ∈ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc] at hi ⊢; omega
        have hℓ' : ℓ ∈ Finset.Icc 1 (n - (i - 1) + 1) := by
          simp only [Finset.mem_Icc] at hℓ hi ⊢; omega
        obtain ⟨hs, hnorm⟩ := hF' (i - 1) hi' ℓ hℓ'
        refine ⟨?_, le_trans (opNorm_lift_le _) hnorm⟩
        have := lift_supp (F' (i - 1) ℓ) (i - 1) (i - 1 + ℓ - 1)
          (by simp only [Finset.mem_Icc] at hi'; omega) hs
        have e1 : i - 1 + 1 = i := by simp only [Finset.mem_Icc] at hi; omega
        have e2 : i - 1 + ℓ - 1 + 1 = i + ℓ - 1 := by
          simp only [Finset.mem_Icc] at hi hℓ; omega
        rw [e1, e2] at this
        exact this
    · have hMl : ∀ i ∈ Finset.Icc 1 n,
          (fun i => if i = 1 then M₀ else lift (M' (i - 1))) (i + 1) = lift (M' i) := by
        intro i hi
        have h : i + 1 ≠ 1 := by simp only [Finset.mem_Icc] at hi; omega
        simp only [h, if_false, Nat.add_sub_cancel]
      have hXl : ∀ i ∈ Finset.Icc 1 n,
          (fun i => if i = 1 then X₀ else lift (X' (i - 1))) (i + 1) = lift (X' i) := by
        intro i hi
        have h : i + 1 ≠ 1 := by simp only [Finset.mem_Icc] at hi; omega
        simp only [h, if_false, Nat.add_sub_cancel]
      rw [prod_split, prod_lift _ X' hXl, List.range'_succ, List.map_cons, List.prod_cons,
        prod_lift_fwd _ M' hMl]
      simp only [if_true]
      rw [hE, hamRest_eq G hG, expNeg_lift, hE', ← lift_mul]
      simp only [mul_assoc]

end W312

namespace W312

lemma supp_ct {n : ℕ} {A : Op n} {S : Set (Fin n)} (h : IsSupportedOn A S) :
    IsSupportedOn Aᴴ S := by
  obtain ⟨OS, hOS⟩ := h
  refine ⟨OSᴴ, fun x y => ?_⟩
  rw [Matrix.conjTranspose_apply, hOS y x]
  by_cases hc : ∀ i, i ∉ S → x i = y i
  · have hc' : ∀ i, i ∉ S → y i = x i := fun i hi => (hc i hi).symm
    rw [if_pos hc', if_pos hc, Matrix.conjTranspose_apply]
  · have hc' : ¬ ∀ i, i ∉ S → y i = x i := fun h => hc (fun i hi => (h i hi).symm)
    rw [if_neg hc', if_neg hc, star_zero]

lemma supp_add {n : ℕ} {A B : Op n} {S : Set (Fin n)} (hA : IsSupportedOn A S)
    (hB : IsSupportedOn B S) : IsSupportedOn (A + B) S := by
  obtain ⟨OA, hA⟩ := hA
  obtain ⟨OB, hB⟩ := hB
  refine ⟨OA + OB, fun x y => ?_⟩
  rw [Matrix.add_apply, hA, hB]
  split_ifs <;> simp

lemma supp_smul {n : ℕ} {A : Op n} {S : Set (Fin n)} (c : ℂ) (hA : IsSupportedOn A S) :
    IsSupportedOn (c • A) S := by
  obtain ⟨OA, hA⟩ := hA
  refine ⟨c • OA, fun x y => ?_⟩
  rw [Matrix.smul_apply, hA]
  split_ifs <;> simp

lemma opNorm_ct {n : ℕ} (A : Op n) : opNorm Aᴴ = opNorm A := by
  unfold opNorm
  rw [← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.norm_map]

lemma opNorm_add_le {n : ℕ} (A B : Op n) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_add]; exact norm_add_le _ _

lemma opNorm_smul {n : ℕ} (c : ℂ) (A : Op n) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm; rw [map_smul, norm_smul]

lemma half_term_herm {n : ℕ} (A : Op n) : ((1 / 2 : ℂ) • (A + Aᴴ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

/-- the Hamiltonian with Hermitian local terms `(H_j + H_j†)/2` -/
noncomputable def hermH {n K : ℕ} (H : KLocalLine n K) : KLocalLine n K where
  term j := (1 / 2 : ℂ) • (H.term j + (H.term j)ᴴ)
  two_le := H.two_le
  supported := fun j hj => supp_smul _ (supp_add (H.supported j hj) (supp_ct (H.supported j hj)))
  norm_le := by
    intro j hj
    rw [opNorm_smul]
    have h1 := opNorm_add_le (H.term j) (H.term j)ᴴ
    rw [opNorm_ct] at h1
    have h2 := H.norm_le j hj
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have h0 : 0 ≤ opNorm (H.term j + (H.term j)ᴴ) := norm_nonneg _
    nlinarith
  hermitian := herm_sum _ _ (fun j _ => half_term_herm _)

lemma hermH_terms {n K : ℕ} (H : KLocalLine n K) : HermTerms (hermH H) :=
  fun j _ => half_term_herm _

lemma hermH_ham {n K : ℕ} (H : KLocalLine n K) : (hermH H).ham = H.ham := by
  unfold KLocalLine.ham
  simp only [hermH]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.conjTranspose_sum]
  have h := H.hermitian
  unfold Matrix.IsHermitian at h
  rw [h, ← two_smul ℂ, smul_smul]
  norm_num

lemma cone_smul {n : ℕ} {A : Op n} (c : ℝ) (hc : 0 ≤ c) (hA : InStabCone A) :
    InStabCone ((c : ℂ) • A) := by
  obtain ⟨w, hw, rfl⟩ := hA
  refine ⟨fun s => c * w s, fun s => mul_nonneg hc (hw s), ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  push_cast
  rw [smul_smul]

lemma trace_mul_ct {n : ℕ} (A : Op n) :
    Matrix.trace (A * Aᴴ) = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma expNeg_half_ct {n K : ℕ} (H : KLocalLine n K) (β : ℝ) :
    (expNeg (β / 2) H.ham)ᴴ = expNeg (β / 2) H.ham := by
  have h := H.hermitian
  have hH : H.hamᴴ = H.ham := h
  unfold expNeg
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH]
  congr 2
  simp [Complex.conj_ofReal]

lemma expNeg_sq {n K : ℕ} (H : KLocalLine n K) (β : ℝ) :
    expNeg β H.ham = expNeg (β / 2) H.ham * (expNeg (β / 2) H.ham)ᴴ := by
  rw [expNeg_half_ct]
  unfold expNeg
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  ring

theorem gibbs_decomp (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (M : ℕ → Op n),
      (∀ i ∈ Finset.Icc 1 n, IsSupportedOn (M i) (siteSet n i (i + mw K (1 / 56) β - 1))) ∧
      ∃ σ : Op n, InStabCone σ ∧
        gibbs H β = ((List.range' 1 n).map M).prod * σ * (((List.range' 1 n).map M).prod)ᴴ := by
  obtain ⟨M, X, F, hM, hX, hF, hE⟩ :=
    claim K (1 / 56) (by norm_num) (by norm_num) β hβ n (hermH H) (hermH_terms H)
  rw [hermH_ham] at hE
  have hcone := ThermalMPSChain.theorem_6_3 n hn (1 / 56) le_rfl X F hX hF
  set P := ((List.range' 1 n).map M).prod with hP
  set Q := ((List.range' 1 n).map X).reverse.prod with hQ
  set E := expNeg (β / 2) H.ham with hEdef
  set s : ℝ := ∑ i, ∑ j, ‖E i j‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  refine ⟨M, hM, ((s⁻¹ : ℝ) : ℂ) • (Q * Qᴴ), cone_smul _ (inv_nonneg.mpr hs0) hcone, ?_⟩
  unfold gibbs
  rw [expNeg_sq, ← hEdef, trace_mul_ct, ← hs, hE, Matrix.conjTranspose_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  push_cast
  simp only [mul_assoc]
  rfl

end W312

namespace W312

lemma supp_mono {n : ℕ} {A : Op n} {S T : Set (Fin n)} (h : IsSupportedOn A S) (hST : S ⊆ T) :
    IsSupportedOn A T := by
  obtain ⟨OS, hOS⟩ := h
  refine ⟨fun u v => if (∀ i : T, i.1 ∉ S → u i = v i) then
      OS (fun i : S => u ⟨i.1, hST i.2⟩) (fun i : S => v ⟨i.1, hST i.2⟩) else 0, fun x y => ?_⟩
  rw [hOS]
  beta_reduce
  by_cases hc : ∀ i, i ∉ S → x i = y i
  · have hT : ∀ i, i ∉ T → x i = y i := fun i hi => hc i (fun hs => hi (hST hs))
    have hT' : ∀ i : T, i.1 ∉ S → x i = y i := fun i hi => hc i.1 hi
    rw [if_pos hc, if_pos hT, if_pos hT']
  · rw [if_neg hc]
    by_cases hT : ∀ i, i ∉ T → x i = y i
    · rw [if_pos hT]
      have hT' : ¬ ∀ i : T, i.1 ∉ S → x i = y i := by
        intro h'
        apply hc
        intro i hi
        by_cases hiT : i ∈ T
        · exact h' ⟨i, hiT⟩ hi
        · exact hT i hiT
      rw [if_neg hT']
    · rw [if_neg hT]

lemma supp_one {n : ℕ} (S : Set (Fin n)) : IsSupportedOn (1 : Op n) S := by
  refine ⟨1, fun x y => ?_⟩
  by_cases hc : ∀ i, i ∉ S → x i = y i
  · rw [if_pos hc]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (fun i : S => x i) ≠ (fun i : S => y i) := by
        intro h
        apply hxy
        funext i
        by_cases hi : i ∈ S
        · exact congrFun h ⟨i, hi⟩
        · exact hc i hi
      rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne this]
  · rw [if_neg hc]
    have hxy : x ≠ y := fun h => hc (fun i _ => h ▸ rfl)
    exact Matrix.one_apply_ne hxy

/-- the configuration equal to `c` on `S` and to `x` off `S` -/
noncomputable def fillS {n : ℕ} (S : Set (Fin n)) (x : Config n) (c : S → Fin 2) : Config n :=
  fun i => if h : i ∈ S then c ⟨i, h⟩ else x i

lemma sum_fill {n : ℕ} (S : Set (Fin n)) (x : Config n) (g : Config n → ℂ) :
    ∑ z, (if (∀ i, i ∉ S → x i = z i) then g z else 0) = ∑ c : S → Fin 2, g (fillS S x c) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun z => fun i : S => z i) (fun c => fillS S x c)
  · intro z _; exact Finset.mem_univ _
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fillS]
    intro i hi
    simp [hi]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext i
    simp only [fillS]
    split_ifs with h
    · rfl
    · exact (hz i h)
  · intro c _
    funext i
    simp [fillS, i.2]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1
    funext i
    simp only [fillS]
    split_ifs with h
    · rfl
    · exact (hz i h).symm

lemma supp_mul {n : ℕ} {A B : Op n} {S : Set (Fin n)} (hA : IsSupportedOn A S)
    (hB : IsSupportedOn B S) : IsSupportedOn (A * B) S := by
  obtain ⟨OA, hA⟩ := hA
  obtain ⟨OB, hB⟩ := hB
  refine ⟨OA * OB, fun x y => ?_⟩
  rw [Matrix.mul_apply]
  simp only [hA, hB]
  by_cases hc : ∀ i, i ∉ S → x i = y i
  · rw [if_pos hc]
    have key : ∀ z : Config n, (if (∀ i, i ∉ S → x i = z i) then OA (fun i : S => x i) (fun i : S => z i)
        else 0) * (if (∀ i, i ∉ S → z i = y i) then OB (fun i : S => z i) (fun i : S => y i)
        else 0) = if (∀ i, i ∉ S → x i = z i) then
          OA (fun i : S => x i) (fun i : S => z i) * OB (fun i : S => z i) (fun i : S => y i)
          else 0 := by
      intro z
      by_cases hz : ∀ i, i ∉ S → x i = z i
      · have hz' : ∀ i, i ∉ S → z i = y i := fun i hi => (hz i hi).symm.trans (hc i hi)
        rw [if_pos hz, if_pos hz', if_pos hz]
      · rw [if_neg hz, if_neg hz, zero_mul]
    simp only [key]
    rw [sum_fill S x (fun z => OA (fun i : S => x i) (fun i : S => z i) *
      OB (fun i : S => z i) (fun i : S => y i))]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro c _
    have : (fun i : S => fillS S x c i) = c := by
      funext i; simp [fillS, i.2]
    simp only [this]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : ∀ i, i ∉ S → x i = z i
    · have hz' : ¬ ∀ i, i ∉ S → z i = y i := fun h => hc (fun i hi => (hz i hi).trans (h i hi))
      rw [if_neg hz', mul_zero]
    · rw [if_neg hz, zero_mul]

lemma supp_list_prod {n : ℕ} {S : Set (Fin n)} (l : List (Op n))
    (h : ∀ A ∈ l, IsSupportedOn A S) : IsSupportedOn l.prod S := by
  induction l with
  | nil => simpa using supp_one S
  | cons A l ih =>
    rw [List.prod_cons]
    exact supp_mul (h A (by simp)) (ih (fun B hB => h B (by simp [hB])))

theorem regroup {n w m0 : ℕ} (hn : 1 ≤ n) (hw : w ≤ m0) (hm0 : 1 ≤ m0) (M : ℕ → Op n)
    (hM : ∀ i ∈ Finset.Icc 1 n, IsSupportedOn (M i) (siteSet n i (i + w - 1))) :
    ∃ M' : ℕ → Op n,
      (∀ i ∈ Finset.Icc 1 (max 1 (n + 1 - m0)), IsSupportedOn (M' i) (siteSet n i (i + m0 - 1))) ∧
      ((List.range' 1 (max 1 (n + 1 - m0))).map M').prod = ((List.range' 1 n).map M).prod := by
  set r := max 1 (n + 1 - m0) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr2 : n + 1 - m0 ≤ r := le_max_right _ _
  have hrn : r ≤ n := by
    rcases le_total 1 (n + 1 - m0) with h | h
    · rw [hr, max_eq_right h]; omega
    · rw [hr, max_eq_left h]; omega
  refine ⟨fun i => if i < r then M i else ((List.range' r (n + 1 - r)).map M).prod, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    by_cases hir : i < r
    · simp only [hir, if_true]
      apply supp_mono (hM i (by simp only [Finset.mem_Icc]; omega))
      intro k hk
      simp only [siteSet, Set.mem_ofPred_eq] at hk ⊢
      omega
    · simp only [hir, if_false]
      have hi' : i = r := by omega
      apply supp_list_prod
      intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, hj, rfl⟩ := hA
      rw [List.mem_range'_1] at hj
      apply supp_mono (hM j (by simp only [Finset.mem_Icc]; omega))
      intro k hk
      simp only [siteSet, Set.mem_ofPred_eq] at hk ⊢
      have := k.isLt
      omega
  · have h1 : List.range' 1 r = List.range' 1 (r - 1) ++ [r] := by
      have e : r = (r - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [List.range'_1_concat]
      congr 2
      omega
    have h2 : List.range' 1 n = List.range' 1 (r - 1) ++ List.range' r (n + 1 - r) := by
      have := (List.range'_append_1 (s := 1) (m := r - 1) (n := n + 1 - r))
      rw [show 1 + (r - 1) = r by omega, show r - 1 + (n + 1 - r) = n by omega] at this
      exact this.symm
    rw [h1, h2, List.map_append, List.map_append, List.prod_append, List.prod_append]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range'_1] at hi
      simp only [show i < r by omega, if_true]
    · simp

lemma log56_le : Real.log 56 ≤ 4.1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have e1 := Real.exp_one_gt_d9
  have h41 : Real.exp 4.1 = Real.exp 1 ^ 4 * Real.exp 0.1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h01 : (1.1 : ℝ) ≤ Real.exp 0.1 := by
    have := Real.add_one_le_exp (0.1 : ℝ); linarith
  rw [h41]
  have h4 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr
  nlinarith

lemma window_bounds (K : ℕ) (hK : 2 ≤ K) (β : ℝ) :
    1 ≤ Real.exp (max (2 * (β / 2)) 1 * ((K : ℝ) * (5 + Real.log (1 / (1 / 56))))) ∧
    4 * Real.exp (max (2 * (β / 2)) 1 * ((K : ℝ) * (5 + Real.log (1 / (1 / 56))))) ≤
      Real.exp (10 * (K : ℝ) * betaTilde β) := by
  have hbt : max (2 * (β / 2)) 1 = betaTilde β := by
    unfold betaTilde; rw [max_comm]; congr 1; ring
  have hbt1 : 1 ≤ betaTilde β := le_max_left _ _
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hl : Real.log (1 / (1 / 56 : ℝ)) = Real.log 56 := by norm_num
  have hl0 : 0 ≤ Real.log 56 := Real.log_nonneg (by norm_num)
  have hl1 := log56_le
  rw [hbt, hl]
  constructor
  · apply Real.one_le_exp; positivity
  · have hsplit : Real.exp (10 * (K : ℝ) * betaTilde β) =
        Real.exp (betaTilde β * ((K : ℝ) * (5 + Real.log 56))) *
          Real.exp ((K : ℝ) * betaTilde β * (5 - Real.log 56)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h18 : (1.8 : ℝ) ≤ (K : ℝ) * betaTilde β * (5 - Real.log 56) := by
      have : (2 : ℝ) ≤ (K : ℝ) * betaTilde β := by nlinarith
      nlinarith
    have he : (4 : ℝ) ≤ Real.exp 1.8 := by
      have e1 := Real.exp_one_gt_d9
      have : Real.exp 1.8 = Real.exp 1 * Real.exp 0.8 := by rw [← Real.exp_add]; norm_num
      have h08 : (1.8 : ℝ) ≤ Real.exp 0.8 := by
        have := Real.add_one_le_exp (0.8 : ℝ); linarith
      rw [this]; nlinarith
    have ha : 0 < Real.exp (betaTilde β * ((K : ℝ) * (5 + Real.log 56))) := Real.exp_pos _
    have := Real.exp_le_exp.mpr h18
    nlinarith

lemma mw_le_m0 (K : ℕ) (hK : 2 ≤ K) (β : ℝ) :
    mw K (1 / 56) β ≤ ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊ := by
  obtain ⟨h1, h2⟩ := window_bounds K hK β
  apply Nat.le_floor
  unfold mw
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.exp (max (2 * (β / 2)) 1 *
    ((K : ℝ) * (5 + Real.log (1 / (1 / 56)))))  from (Real.exp_pos _).le)
  linarith

lemma m0_pos (K : ℕ) (β : ℝ) : 1 ≤ ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊ := by
  apply Nat.le_floor
  push_cast
  apply Real.one_le_exp
  have : 0 ≤ betaTilde β := le_trans zero_le_one (le_max_left _ _)
  positivity

lemma bond_bound (K : ℕ) (hK : 2 ≤ K) (β : ℝ) :
    ((4 ^ mw K (1 / 56) β : ℕ) : ℝ) ≤ Real.exp (Real.exp (10 * (K : ℝ) * betaTilde β)) := by
  obtain ⟨h1, h2⟩ := window_bounds K hK β
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.exp (max (2 * (β / 2)) 1 *
    ((K : ℝ) * (5 + Real.log (1 / (1 / 56)))))  from (Real.exp_pos _).le)
  have hl4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  push_cast
  rw [show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)], ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold mw
  set a := Real.exp (max (2 * (β / 2)) 1 * ((K : ℝ) * (5 + Real.log (1 / (1 / 56)))))
  have hmw0 : (0 : ℝ) ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem part_i (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ M : ℕ → Op n,
        (∀ i ∈ Finset.Icc 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊)),
          IsSupportedOn (M i) (siteSet n i (i + ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊ - 1))) ∧
        ∃ σ : Op n, InStabCone σ ∧
          gibbs H β =
            ((List.range' 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊))).map M).prod *
              σ *
            (((List.range' 1 (max 1 (n + 1 - ⌊Real.exp (10 * (K : ℝ) * betaTilde β)⌋₊))).map M).prod)ᴴ := by
  obtain ⟨M, hM, σ, hσ, hg⟩ := gibbs_decomp n K hn H β hβ
  obtain ⟨M', hM', hprod⟩ := regroup hn (mw_le_m0 K H.two_le β) (m0_pos K β) M hM
  exact ⟨M', hM', σ, hσ, by rw [hprod]; exact hg⟩

end W312

namespace W312

open QuantumFunctionalEstimation.Master.Supplement

/-- sites `< j` from `x`, sites `≥ j` from `y` -/
def glue {n : ℕ} (j : ℕ) (x y : Config n) : Config n := fun i => if i.val < j then x i else y i

lemma glue_apply {n : ℕ} (j : ℕ) (x y : Config n) (i : Fin n) :
    glue j x y i = if i.val < j then x i else y i := rfl

lemma glue_zero {n : ℕ} (x y : Config n) : glue 0 x y = y := by
  funext i; rw [glue_apply, if_neg (Nat.not_lt_zero _)]

lemma glue_full {n : ℕ} (j : ℕ) (hj : n ≤ j) (x y : Config n) : glue j x y = x := by
  funext i; rw [glue_apply, if_pos (by have := i.isLt; omega)]

/-- the span of the columns of the reshaping of `ψ` at the cut `j` -/
noncomputable def cutSpace {n : ℕ} (j : ℕ) (ψ : Config n → ℂ) : Submodule ℂ (Config n → ℂ) :=
  Submodule.span ℂ (Set.range (fun y : Config n => fun x : Config n => ψ (glue j x y)))

/-- partial contraction of a chain of matrices -/
def pathW (d : ℕ → ℕ) (f : ∀ i : ℕ, Fin (d i) → Fin (d (i + 1)) → ℂ) : ∀ L : ℕ, Fin (d L) → ℂ
  | 0 => fun _ => 1
  | L + 1 => fun k => ∑ k' : Fin (d L), pathW d f L k' * f L k' k

lemma path_sum (d : ℕ → ℕ) (f : ∀ i : ℕ, Fin (d i) → Fin (d (i + 1)) → ℂ) :
    ∀ (L : ℕ) (k : Fin (d L)),
    ∑ β : ((j : Fin (L + 1)) → Fin (d j.val)),
      (if β (Fin.last L) = k then (1 : ℂ) else 0) *
        ∏ i : Fin L, f i.val (β i.castSucc) (β i.succ) = pathW d f L k := by
  intro L
  induction L with
  | zero =>
    intro k
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pathW]
    rw [← (Fin.snocEquiv (fun j : Fin 1 => Fin (d j.val))).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    simp
  | succ L ih =>
    intro k
    rw [← (Fin.snocEquiv (fun j : Fin (L + 2) => Fin (d j.val))).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last]
    rw [Finset.sum_eq_single (show Fin (d (Fin.last (L + 1)).val) from k)]
    · simp only [if_true, one_mul]
      simp only [pathW]
      simp_rw [← ih]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_eq_single (show Fin (d L) from β (Fin.last L))]
      · rw [if_pos rfl, one_mul, Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro i _
          have h1 : (Fin.snoc (α := fun j : Fin (L + 2) => Fin (d j.val)) β k i.castSucc.castSucc) =
              β i.castSucc :=
            Fin.snoc_castSucc (α := fun j : Fin (L + 2) => Fin (d j.val)) (x := k) (p := β)
              (i := i.castSucc)
          have h2 : (Fin.snoc (α := fun j : Fin (L + 2) => Fin (d j.val)) β k i.castSucc.succ) =
              β i.succ :=
            Fin.snoc_castSucc (α := fun j : Fin (L + 2) => Fin (d j.val)) (x := k) (p := β)
              (i := i.succ)
          rw [h1, h2]
          rfl
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rfl
      · intro b _ hb
        rw [if_neg (fun h => hb h.symm), zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      have hb' : ¬ (b = k) := hb
      simp only [hb', if_false, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma bondSize_last (n D : ℕ) : bondSize n D n = 1 := by
  simp [bondSize]

lemma bondSize_zero (n D : ℕ) : bondSize n D 0 = 1 := by
  simp [bondSize]

lemma bondSize_mid {n D j : ℕ} (h0 : 0 < j) (h1 : j < n) : bondSize n D j = D := by
  unfold bondSize
  rw [if_neg]
  omega

theorem mps_of_seq {n D : ℕ} (ψ : Config n → ℂ)
    (b : ∀ j : ℕ, Fin (bondSize n D j) → (Config n → ℂ))
    (hb0 : ∀ k x, b 0 k x = 1) (hbn : ∀ k x, b n k x = ψ x)
    (hrec : ∀ j (hj : j < n) (k : Fin (bondSize n D (j + 1))) (v : Fin 2),
      (fun x => b (j + 1) k (Function.update x ⟨j, hj⟩ v)) ∈ Submodule.span ℂ (Set.range (b j))) :
    ∃ A : MPSTensors (fun _ : Fin n => 2) D, ∀ x, ψ x = mpsAmplitude A x := by
  have hc : ∀ j (hj : j < n) (k : Fin (bondSize n D (j + 1))) (v : Fin 2),
      ∃ c : Fin (bondSize n D j) → ℂ, ∑ k', c k' • b j k' =
        (fun x => b (j + 1) k (Function.update x ⟨j, hj⟩ v)) := by
    intro j hj k v
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hrec j hj k v)
  choose c hc using hc
  let A : MPSTensors (fun _ : Fin n => 2) D := ⟨fun i v k' k => c i.val i.isLt k v k'⟩
  refine ⟨A, fun x => ?_⟩
  let f : ∀ i : ℕ, Fin (bondSize n D i) → Fin (bondSize n D (i + 1)) → ℂ :=
    fun i k' k => if h : i < n then c i h k (x ⟨i, h⟩) k' else 0
  have hind : ∀ j, j ≤ n → ∀ k, b j k x = pathW (bondSize n D) f j k := by
    intro j
    induction j with
    | zero => intro _ k; rw [hb0]; rfl
    | succ j ih =>
      intro hj k
      have hjn : j < n := by omega
      have h1 : b (j + 1) k x = b (j + 1) k (Function.update x ⟨j, hjn⟩ (x ⟨j, hjn⟩)) := by
        rw [Function.update_eq_self]
      rw [h1]
      have h2 := congrFun (hc j hjn k (x ⟨j, hjn⟩)) x
      rw [← h2]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pathW]
      apply Finset.sum_congr rfl
      intro k' _
      rw [ih (by omega) k', mul_comm]
      simp only [f, dif_pos hjn]
  have hk0 : (0 : ℕ) < bondSize n D n := by rw [bondSize_last]; omega
  rw [← hbn ⟨0, hk0⟩ x, hind n le_rfl, ← path_sum]
  unfold mpsAmplitude
  apply Finset.sum_congr rfl
  intro β _
  rw [if_pos (by
    apply Fin.ext
    have := lt_of_lt_of_eq (β (Fin.last n)).isLt (bondSize_last n D)
    simp only
    omega), one_mul]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f, dif_pos i.isLt]
  rfl

lemma glue_update {n : ℕ} (j : ℕ) (hj : j < n) (v : Fin 2) (x y : Config n) :
    glue (j + 1) (Function.update x ⟨j, hj⟩ v) y = glue j x (Function.update y ⟨j, hj⟩ v) := by
  funext i
  simp only [glue, Function.update]
  by_cases h1 : i.val < j
  · have : i ≠ ⟨j, hj⟩ := fun h => by rw [h] at h1; simp at h1
    simp [h1, show i.val < j + 1 by omega, this]
  · by_cases h2 : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext h2
      subst this; simp
    · have : i ≠ ⟨j, hj⟩ := fun h => h2 (by rw [h])
      simp [h1, show ¬ i.val < j + 1 by omega, this]

lemma cut_update {n : ℕ} (ψ : Config n → ℂ) (j : ℕ) (hj : j < n) (v : Fin 2) (f : Config n → ℂ)
    (hf : f ∈ cutSpace (j + 1) ψ) : (fun x => f (Function.update x ⟨j, hj⟩ v)) ∈ cutSpace j ψ := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, rfl⟩ := hg
    apply Submodule.subset_span
    exact ⟨Function.update y ⟨j, hj⟩ v, by funext x; simp only [glue_update]⟩
  | zero => exact Submodule.zero_mem _
  | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
  | smul c g _ hg => exact Submodule.smul_mem _ c hg

/-- the bond basis at cut `j` -/
noncomputable def bfam {n : ℕ} (ψ : Config n → ℂ) (j : ℕ) {m : ℕ} (k : Fin m) : Config n → ℂ :=
  if j = n then ψ else if j = 0 then (fun _ => 1) else
    if h : k.val < Module.finrank ℂ (cutSpace j ψ) then
      ((Module.finBasis ℂ (cutSpace j ψ)) ⟨k.val, h⟩ : Config n → ℂ) else 0

theorem mps_of_cut {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (ψ : Config n → ℂ)
    (hcut : ∀ j, 0 < j → j < n → Module.finrank ℂ (cutSpace j ψ) ≤ D) :
    ∃ A : MPSTensors (fun _ : Fin n => 2) D, ∀ x, ψ x = mpsAmplitude A x := by
  apply mps_of_seq ψ (fun j k => bfam ψ j k)
  · intro k x
    simp [bfam, show (0 : ℕ) ≠ n by omega]
  · intro k x
    simp [bfam]
  · intro j hj k v
    have hmem : bfam ψ (j + 1) k ∈ cutSpace (j + 1) ψ := by
      unfold bfam
      by_cases h1 : j + 1 = n
      · rw [if_pos h1]
        apply Submodule.subset_span
        refine ⟨fun _ => 0, ?_⟩
        funext x
        simp only
        rw [glue_full (j + 1) (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
        split_ifs with h
        · exact Submodule.coe_mem _
        · exact Submodule.zero_mem _
    have h2 := cut_update ψ j hj v _ hmem
    have h3 : cutSpace j ψ ≤
        Submodule.span ℂ (Set.range (fun k : Fin (bondSize n D j) => bfam ψ j k)) := by
      by_cases hj0 : j = 0
      · subst hj0
        apply Submodule.span_le.mpr
        rintro _ ⟨y, rfl⟩
        beta_reduce
        have hk : (0 : ℕ) < bondSize n D 0 := by rw [bondSize_zero]; omega
        have : (fun x => ψ (glue 0 x y)) =
            ψ y • bfam ψ 0 (⟨0, hk⟩ : Fin (bondSize n D 0)) := by
          funext x
          simp [bfam, glue_zero, show (0 : ℕ) ≠ n by omega]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      · have hbs : bondSize n D j = D := bondSize_mid (by omega) hj
        intro f hf
        have hfr := hcut j (by omega) hj
        have hsum := congrArg Subtype.val ((Module.finBasis ℂ (cutSpace j ψ)).sum_repr ⟨f, hf⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
        rw [← hsum]
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨⟨i.val, by rw [hbs]; exact lt_of_lt_of_le i.isLt hfr⟩, ?_⟩
        simp only [bfam, if_neg (show j ≠ n by omega), if_neg hj0, dif_pos i.isLt]
    exact h3 h2

end W312


namespace W312

open QuantumFunctionalEstimation.Master.Supplement

lemma finrank_le_card_of_le {n : ℕ} {ι : Type} [Fintype ι] (W : Submodule ℂ (Config n → ℂ))
    (G : ι → (Config n → ℂ)) (h : W ≤ Submodule.span ℂ (Set.range G)) :
    Module.finrank ℂ W ≤ Fintype.card ι :=
  le_trans (Submodule.finrank_mono h) (finrank_range_le_card G)

lemma mulVec_supp {n : ℕ} {A : Op n} {S : Set (Fin n)} (OS : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hOS : ∀ x y : Config n, A x y = if (∀ i, i ∉ S → x i = y i) then
      OS (fun i : S => x i) (fun i : S => y i) else 0)
    (vv : Config n → ℂ) (u : Config n) :
    (A *ᵥ vv) u = ∑ b : S → Fin 2, OS (fun i : S => u i) b * vv (fillS S u b) := by
  simp only [Matrix.mulVec, dotProduct, hOS, ite_mul, zero_mul]
  rw [sum_fill S u (fun z => OS (fun i : S => u i) (fun i : S => z i) * vv z)]
  apply Finset.sum_congr rfl
  intro b _
  have : (fun i : S => fillS S u b i) = b := by funext i; simp [fillS, i.2]
  rw [this]

lemma cut_prod {n : ℕ} (vv : Fin n → Fin 2 → ℂ) (j : ℕ) :
    Module.finrank ℂ (cutSpace j (fun x => ∏ k, vv k (x k))) ≤ 1 := by
  have h := finrank_le_card_of_le (cutSpace j (fun x : Config n => ∏ k, vv k (x k)))
    (fun _ : Fin 1 => fun x : Config n => ∏ k, (if k.val < j then vv k (x k) else 1)) ?_
  · simpa using h
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    beta_reduce
    have : (fun x : Config n => ∏ k, vv k (glue j x y k)) =
        (∏ k, (if k.val < j then 1 else vv k (y k))) •
          (fun x : Config n => ∏ k, (if k.val < j then vv k (x k) else 1)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [glue_apply]
      split_ifs <;> simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

lemma cut_right {n : ℕ} (j : ℕ) {A : Op n} {S : Set (Fin n)} (hA : IsSupportedOn A S)
    (hS : ∀ i ∈ S, j ≤ i.val) (vv : Config n → ℂ) :
    cutSpace j (A *ᵥ vv) ≤ cutSpace j vv := by
  obtain ⟨OS, hOS⟩ := hA
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  beta_reduce
  have : (fun x => (A *ᵥ vv) (glue j x y)) = ∑ b : S → Fin 2,
      OS (fun i : S => y i) b • (fun x => vv (glue j x (fillS S y b))) := by
    funext x
    rw [mulVec_supp OS hOS]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro b _
    have h1 : (fun i : S => glue j x y i) = (fun i : S => y i) := by
      funext i; rw [glue_apply, if_neg (by have := hS i.1 i.2; omega)]
    have h2 : fillS S (glue j x y) b = glue j x (fillS S y b) := by
      funext i
      simp only [fillS, glue_apply]
      by_cases hi : i ∈ S
      · rw [dif_pos hi, if_neg (by have := hS i hi; omega), dif_pos hi]
      · rw [dif_neg hi]
        by_cases hij : i.val < j
        · rw [if_pos hij, if_pos hij]
        · rw [if_neg hij, if_neg hij, dif_neg hi]
    rw [h1, h2]
  rw [this]
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fillS S y b, rfl⟩)

lemma cut_left {n : ℕ} (j : ℕ) {A : Op n} {S : Set (Fin n)} (hA : IsSupportedOn A S)
    (hS : ∀ i ∈ S, i.val < j) (vv : Config n → ℂ) :
    Module.finrank ℂ (cutSpace j (A *ᵥ vv)) ≤ Module.finrank ℂ (cutSpace j vv) := by
  obtain ⟨OS, hOS⟩ := hA
  let Λ : (Config n → ℂ) →ₗ[ℂ] (Config n → ℂ) :=
    { toFun := fun f x => ∑ b : S → Fin 2, OS (fun i : S => x i) b * f (fillS S x b)
      map_add' := by
        intro f g; funext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f; funext x; simp [Finset.mul_sum, mul_left_comm] }
  have hle : cutSpace j (A *ᵥ vv) ≤ (cutSpace j vv).map Λ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    refine ⟨fun x => vv (glue j x y), Submodule.subset_span ⟨y, rfl⟩, ?_⟩
    funext x
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mulVec_supp OS hOS]
    apply Finset.sum_congr rfl
    intro b _
    have h1 : (fun i : S => glue j x y i) = (fun i : S => x i) := by
      funext i; rw [glue_apply, if_pos (hS i.1 i.2)]
    have h2 : fillS S (glue j x y) b = glue j (fillS S x b) y := by
      funext i
      simp only [fillS, glue_apply]
      by_cases hi : i ∈ S
      · rw [dif_pos hi, if_pos (hS i hi), dif_pos hi]
      · rw [dif_neg hi]
        by_cases hij : i.val < j
        · rw [if_pos hij, if_pos hij, dif_neg hi]
        · rw [if_neg hij, if_neg hij]
    rw [h1, h2]
  exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le _ _)

lemma cut_cross {n : ℕ} (j : ℕ) {A : Op n} {S : Set (Fin n)} (hA : IsSupportedOn A S)
    (vv : Config n → ℂ) :
    Module.finrank ℂ (cutSpace j (A *ᵥ vv)) ≤
      (2 ^ Fintype.card ↥{i : Fin n | i ∈ S ∧ i.val < j} *
        2 ^ Fintype.card ↥{i : Fin n | i ∈ S ∧ i.val < j}) *
        Module.finrank ℂ (cutSpace j vv) := by
  obtain ⟨OS, hOS⟩ := hA
  set L : Set (Fin n) := {i : Fin n | i ∈ S ∧ i.val < j} with hL
  set d := Module.finrank ℂ (cutSpace j vv) with hd
  let B := Module.finBasis ℂ (cutSpace j vv)
  let Bv : Fin d → (Config n → ℂ) := fun k => (B k : Config n → ℂ)
  have hBv : cutSpace j vv ≤ Submodule.span ℂ (Set.range Bv) := by
    intro f hf
    have hsum := congrArg Subtype.val (B.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let Φ : (L → Fin 2) → (L → Fin 2) → (Config n → ℂ) →ₗ[ℂ] (Config n → ℂ) := fun a c =>
    { toFun := fun f x => (if (fun i : L => x i) = c then (1 : ℂ) else 0) * f (fillS L x a)
      map_add' := by
        intro f g; funext x; simp [mul_add]
      map_smul' := by
        intro r f; funext x; simp [mul_left_comm] }
  let G : (L → Fin 2) × (L → Fin 2) × Fin d → (Config n → ℂ) := fun t => Φ t.1 t.2.1 (Bv t.2.2)
  have hΦ : ∀ a c, ∀ f ∈ cutSpace j vv, Φ a c f ∈ Submodule.span ℂ (Set.range G) := by
    intro a c f hf
    have hf' := hBv hf
    have hmap : Submodule.map (Φ a c) (Submodule.span ℂ (Set.range Bv)) ≤
        Submodule.span ℂ (Set.range G) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨(a, c, k), rfl⟩
    exact hmap ⟨f, hf', rfl⟩
  let uc : (L → Fin 2) → Config n → (S → Fin 2) := fun c y i =>
    if h : i.1.val < j then c ⟨i.1, ⟨i.2, h⟩⟩ else y i.1
  have hle : cutSpace j (A *ᵥ vv) ≤ Submodule.span ℂ (Set.range G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    beta_reduce
    have hgen : (fun x => (A *ᵥ vv) (glue j x y)) = ∑ b : S → Fin 2, ∑ c : L → Fin 2,
        OS (uc c y) b • Φ (fun i : L => b ⟨i.1, i.2.1⟩) c
          (fun x => vv (glue j x (fillS S y b))) := by
      funext x
      rw [mulVec_supp OS hOS]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : ∀ F : (L → Fin 2) → ℂ, ∑ c : L → Fin 2,
          ((if (fun i : L => x i) = c then (1 : ℂ) else 0) * F c) = F (fun i : L => x i) := by
        intro F
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp
      have hrw : ∀ c : L → Fin 2, OS (uc c y) b * ((if (fun i : L => x i) = c then (1 : ℂ) else 0) *
          vv (glue j (fillS L x (fun i : L => b ⟨i.1, i.2.1⟩)) (fillS S y b))) =
          (if (fun i : L => x i) = c then (1 : ℂ) else 0) * (OS (uc c y) b *
          vv (glue j (fillS L x (fun i : L => b ⟨i.1, i.2.1⟩)) (fillS S y b))) := by
        intro c; ring
      simp only [hrw]
      rw [hsum (fun c => OS (uc c y) b *
          vv (glue j (fillS L x (fun i : L => b ⟨i.1, i.2.1⟩)) (fillS S y b)))]
      have h1 : (fun i : S => glue j x y i) = uc (fun i : L => x i) y := by
        funext i
        simp only [uc, glue_apply]
        by_cases h : i.1.val < j
        · rw [if_pos h, dif_pos h]
        · rw [if_neg h, dif_neg h]
      have h2 : fillS S (glue j x y) b =
          glue j (fillS L x (fun i : L => b ⟨i.1, i.2.1⟩)) (fillS S y b) := by
        funext i
        by_cases hij : i.val < j
        · by_cases hi : i ∈ S
          · have hiL : i ∈ L := ⟨hi, hij⟩
            simp [fillS, glue_apply, hij, hi, hiL]
          · have hiL : i ∉ L := fun h => hi h.1
            simp [fillS, glue_apply, hij, hi, hiL]
        · by_cases hi : i ∈ S
          · simp [fillS, glue_apply, hij, hi]
          · simp [fillS, glue_apply, hij, hi]
      rw [h1, h2]
    rw [hgen]
    apply Submodule.sum_mem
    intro b _
    apply Submodule.sum_mem
    intro c _
    apply Submodule.smul_mem
    apply hΦ
    exact Submodule.subset_span ⟨fillS S y b, rfl⟩
  have := finrank_le_card_of_le _ G hle
  simpa [Fintype.card_prod, Fintype.card_fun, mul_assoc] using this

lemma card_L_le (n j w : ℕ) :
    Fintype.card ↥{i : Fin n | i ∈ siteSet n (j + 2 - w) (j + w - 1) ∧ i.val < j} ≤ w - 1 := by
  have hf : Function.Injective
      (fun i : ↥{i : Fin n | i ∈ siteSet n (j + 2 - w) (j + w - 1) ∧ i.val < j} =>
        (⟨i.1.val - (j + 1 - w), by
          have h := i.2
          change (j + 2 - w ≤ i.1.val + 1 ∧ i.1.val + 1 ≤ j + w - 1) ∧ i.1.val < j at h
          omega⟩ : Fin (w - 1))) := by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    have ha := a.2
    have hb := b.2
    change (j + 2 - w ≤ a.1.val + 1 ∧ a.1.val + 1 ≤ j + w - 1) ∧ a.1.val < j at ha
    change (j + 2 - w ≤ b.1.val + 1 ∧ b.1.val + 1 ≤ j + w - 1) ∧ b.1.val < j at hb
    apply Subtype.ext
    apply Fin.ext
    omega
  have := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fin] at this
  convert this

theorem cut_bound (n w : ℕ) (hw : 1 ≤ w) (M : ℕ → Op n)
    (hM : ∀ i ∈ Finset.Icc 1 n, IsSupportedOn (M i) (siteSet n i (i + w - 1)))
    (vv : Fin n → Fin 2 → ℂ) (j : ℕ) (hjn : j < n) :
    Module.finrank ℂ (cutSpace j (((List.range' 1 n).map M).prod *ᵥ
      (fun x => ∏ k, vv k (x k)))) ≤ 4 ^ (w - 1) := by
  set a := j + 1 - w with ha
  have hsplit : List.range' 1 n =
      List.range' 1 a ++ List.range' (1 + a) (j - a) ++ List.range' (1 + j) (n - j) := by
    rw [List.range'_append_1, show a + (j - a) = j by omega, List.range'_append_1,
      show j + (n - j) = n by omega]
  rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set PL := ((List.range' 1 a).map M).prod with hPLdef
  set PC := ((List.range' (1 + a) (j - a)).map M).prod with hPCdef
  set PR := ((List.range' (1 + j) (n - j)).map M).prod with hPRdef
  have hPR : IsSupportedOn PR (siteSet n (j + 1) n) := by
    apply supp_list_prod
    intro A hA
    rw [List.mem_map] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    rw [List.mem_range'_1] at hi
    apply supp_mono (hM i (by simp only [Finset.mem_Icc]; omega))
    intro k hk
    simp only [siteSet, Set.mem_ofPred_eq] at hk ⊢
    have := k.isLt
    omega
  have hPC : IsSupportedOn PC (siteSet n (j + 2 - w) (j + w - 1)) := by
    apply supp_list_prod
    intro A hA
    rw [List.mem_map] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    rw [List.mem_range'_1] at hi
    apply supp_mono (hM i (by simp only [Finset.mem_Icc]; omega))
    intro k hk
    simp only [siteSet, Set.mem_ofPred_eq] at hk ⊢
    omega
  have hPL : IsSupportedOn PL (siteSet n 1 j) := by
    apply supp_list_prod
    intro A hA
    rw [List.mem_map] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    rw [List.mem_range'_1] at hi
    apply supp_mono (hM i (by simp only [Finset.mem_Icc]; omega))
    intro k hk
    simp only [siteSet, Set.mem_ofPred_eq] at hk ⊢
    omega
  have h1 := cut_prod vv j
  have h2 := Submodule.finrank_mono (cut_right j hPR (by
    intro i hi
    simp only [siteSet, Set.mem_ofPred_eq] at hi
    omega) (fun x => ∏ k, vv k (x k)))
  have h3 := cut_cross j hPC (PR *ᵥ fun x => ∏ k, vv k (x k))
  have h4 := cut_left j hPL (by
    intro i hi
    simp only [siteSet, Set.mem_ofPred_eq] at hi
    omega) (PC *ᵥ (PR *ᵥ fun x => ∏ k, vv k (x k)))
  have hc := card_L_le n j w
  have hpow : 2 ^ Fintype.card ↥{i : Fin n | i ∈ siteSet n (j + 2 - w) (j + w - 1) ∧ i.val < j} *
      2 ^ Fintype.card ↥{i : Fin n | i ∈ siteSet n (j + 2 - w) (j + w - 1) ∧ i.val < j} ≤
      4 ^ (w - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hc
    calc _ ≤ 2 ^ (w - 1) * 2 ^ (w - 1) := Nat.mul_le_mul this this
      _ = 4 ^ (w - 1) := by rw [← mul_pow]; norm_num
  calc Module.finrank ℂ (cutSpace j (PL *ᵥ (PC *ᵥ (PR *ᵥ fun x => ∏ k, vv k (x k)))))
      ≤ Module.finrank ℂ (cutSpace j (PC *ᵥ (PR *ᵥ fun x => ∏ k, vv k (x k)))) := h4
    _ ≤ _ := h3
    _ ≤ 4 ^ (w - 1) * 1 := by
        have := Nat.mul_le_mul hpow (le_trans h2 h1)
        convert this
    _ = 4 ^ (w - 1) := mul_one _

end W312

namespace W312

open QuantumFunctionalEstimation.Master.Supplement

/-- the product vector `|s⟩ = |s₁⟩ ⊗ ⋯ ⊗ |sₙ⟩` -/
noncomputable def stabV {n : ℕ} (s : Fin n → Fin 6) : Config n → ℂ :=
  fun x => ∏ k, stabVec (s k) (x k)

lemma stabProj_eq {n : ℕ} (s : Fin n → Fin 6) :
    stabProj s = Matrix.vecMulVec (stabV s) (star (stabV s)) := by
  ext x y
  simp only [stabProj, productProj, Matrix.vecMulVec_apply, stabV, Pi.star_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [Complex.star_def, map_prod]

lemma conj_vecMulVec {n : ℕ} (P : Op n) (v : Config n → ℂ) :
    P * Matrix.vecMulVec v (star v) * Pᴴ = Matrix.vecMulVec (P *ᵥ v) (star (P *ᵥ v)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma trace_vecMulVec {n : ℕ} (u : Config n → ℂ) :
    Matrix.trace (Matrix.vecMulVec u (star u)) = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma cut_smul {n : ℕ} (j : ℕ) (c : ℂ) (f : Config n → ℂ) :
    cutSpace j (c • f) ≤ cutSpace j f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  have : (fun x => (c • f) (glue j x y)) = c • (fun x => f (glue j x y)) := by
    funext x; simp
  beta_reduce
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

lemma gibbs_trace {n K : ℕ} (H : KLocalLine n K) (β : ℝ) : Matrix.trace (gibbs H β) = 1 := by
  unfold gibbs
  rw [Matrix.trace_smul, smul_eq_mul]
  apply inv_mul_cancel₀
  rw [expNeg_sq, trace_mul_ct]
  intro h0
  have h0' : (∑ i, ∑ j, ‖expNeg (β / 2) H.ham i j‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h0
  have hall : ∀ i j, expNeg (β / 2) H.ham i j = 0 := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => sq_nonneg ‖expNeg (β / 2) H.ham i j‖))).mp h0' i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
      ‖expNeg (β / 2) H.ham i j‖)).mp hi j (Finset.mem_univ _)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hj)
  have hz : expNeg (β / 2) H.ham = 0 := by ext i j; exact hall i j
  have hu : IsUnit (expNeg (β / 2) H.ham) := Matrix.isUnit_exp _
  rw [hz] at hu
  have : Nonempty (Config n) := ⟨fun _ => 0⟩
  exact not_isUnit_zero hu

lemma e0_apply_prod {n : ℕ} (x : Config n) :
    (EuclideanSpace.single (fun _ : Fin n => (0 : Fin 2)) (1 : ℂ) : EuclideanSpace ℂ (Config n)) x =
      ∏ k, (fun (_ : Fin n) (b : Fin 2) => if b = 0 then (1 : ℂ) else 0) k (x k) := by
  rw [PiLp.single_apply]
  by_cases hx : x = fun _ => 0
  · subst hx; simp
  · rw [if_neg hx]
    have : ∃ k, x k ≠ 0 := by
      by_contra h
      exact hx (funext (fun k => by_contra (fun hk => h ⟨k, hk⟩)))
    obtain ⟨k, hk⟩ := this
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

noncomputable def Uv {n : ℕ} (P : Op n) (s : Fin n → Fin 6) : EuclideanSpace ℂ (Config n) :=
  WithLp.toLp 2 (P *ᵥ stabV s)

lemma Uv_apply {n : ℕ} (P : Op n) (s : Fin n → Fin 6) (x : Config n) :
    (Uv P s) x = (P *ᵥ stabV s) x := rfl

noncomputable def e0v (n : ℕ) : UnitVector (Config n) :=
  ⟨EuclideanSpace.single (fun _ : Fin n => (0 : Fin 2)) (1 : ℂ), by simp⟩

noncomputable def phiv {n : ℕ} (P : Op n) (s : Fin n → Fin 6) : UnitVector (Config n) :=
  if h : Uv P s = 0 then e0v n else ⟨((‖Uv P s‖⁻¹ : ℝ) : ℂ) • Uv P s, by
    rw [norm_smul]
    have : ‖Uv P s‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [this]⟩

lemma phiv_of_eq {n : ℕ} (P : Op n) (s : Fin n → Fin 6) (h : Uv P s = 0) :
    phiv P s = e0v n := by
  unfold phiv; rw [dif_pos h]

lemma phiv_of_ne {n : ℕ} (P : Op n) (s : Fin n → Fin 6) (h : ¬ Uv P s = 0) :
    (phiv P s).val = ((‖Uv P s‖⁻¹ : ℝ) : ℂ) • Uv P s := by
  unfold phiv; rw [dif_neg h]

lemma Uv_normsq {n : ℕ} (P : Op n) (s : Fin n → Fin 6) :
    ‖Uv P s‖ ^ 2 = ∑ x, ‖(P *ᵥ stabV s) x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rfl

lemma term_eq {n : ℕ} (P : Op n) (c : ℝ) (s : Fin n → Fin 6) :
    (((c * ‖Uv P s‖ ^ 2 : ℝ) : ℂ)) • ketbra (phiv P s).val =
      (c : ℂ) • Matrix.vecMulVec (P *ᵥ stabV s) (star (P *ᵥ stabV s)) := by
  by_cases h : Uv P s = 0
  · have hz : P *ᵥ stabV s = 0 := by
      funext x
      have := congrArg (fun v : EuclideanSpace ℂ (Config n) => v x) h
      simpa [Uv_apply] using this
    rw [h, hz]
    simp
  · have hn0 : ‖Uv P s‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hn0c : ((‖Uv P s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, ketbra, phiv_of_ne P s h, Matrix.vecMulVec_apply,
      Pi.star_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, Uv_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    field_simp

lemma phiv_cut {n : ℕ} (P : Op n) (s : Fin n → Fin 6) (j : ℕ) :
    Module.finrank ℂ (cutSpace j (fun x => (phiv P s).val x)) ≤
      max 1 (Module.finrank ℂ (cutSpace j (P *ᵥ stabV s))) := by
  by_cases h : Uv P s = 0
  · have hfun : (fun x => (phiv P s).val x) =
        (fun x => ∏ k, (fun (_ : Fin n) (b : Fin 2) => if b = 0 then (1 : ℂ) else 0) k (x k)) := by
      funext x
      rw [phiv_of_eq P s h]
      exact e0_apply_prod x
    rw [hfun]
    exact le_trans (cut_prod (fun (_ : Fin n) (b : Fin 2) => if b = 0 then (1 : ℂ) else 0) j)
      (le_max_left _ _)
  · have hfun : (fun x => (phiv P s).val x) = ((‖Uv P s‖⁻¹ : ℝ) : ℂ) • (P *ᵥ stabV s) := by
      funext x
      rw [phiv_of_ne P s h]
      simp only [PiLp.smul_apply, Uv_apply, Pi.smul_apply]
    rw [hfun]
    exact le_trans (Submodule.finrank_mono (cut_smul j _ _)) (le_max_right _ _)

theorem part_ii (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (p : (Fin n → Fin 6) → ℝ)
        (ϕ : (Fin n → Fin 6) → QuantumFunctionalEstimation.Master.Supplement.UnitVector (Config n))
        (D : ℕ), 1 ≤ D ∧
        (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
        (D : ℝ) ≤ Real.exp (Real.exp (10 * (K : ℝ) * betaTilde β)) ∧
        (∀ s, IsQubitMPS D (ϕ s)) ∧
        gibbs H β = ∑ s, (p s : ℂ) • ketbra (ϕ s).val := by
  obtain ⟨M, hM, σ, ⟨w', hw', hσ⟩, hg⟩ := gibbs_decomp n K hn H β hβ
  have hw1 : 1 ≤ mw K (1 / 56) β := by
    unfold mw
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Ne, Nat.ceil_eq_zero, not_le]
    exact Real.exp_pos _
  have hgs : gibbs H β = ∑ s, (w' s : ℂ) •
      Matrix.vecMulVec (((List.range' 1 n).map M).prod *ᵥ stabV s)
        (star (((List.range' 1 n).map M).prod *ᵥ stabV s)) := by
    rw [hg, hσ, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_smul, Matrix.smul_mul, stabProj_eq, conj_vecMulVec]
  refine ⟨fun s => w' s * ‖Uv (((List.range' 1 n).map M).prod) s‖ ^ 2,
    fun s => phiv (((List.range' 1 n).map M).prod) s, 4 ^ mw K (1 / 56) β,
    Nat.one_le_pow _ _ (by norm_num),
    fun s => mul_nonneg (hw' s) (sq_nonneg _), ?_, bond_bound K H.two_le β, ?_, ?_⟩
  · have h1 := gibbs_trace H β
    rw [hgs, Matrix.trace_sum] at h1
    simp only [Matrix.trace_smul, trace_vecMulVec, smul_eq_mul] at h1
    have h2 : ((∑ s, w' s * ‖Uv (((List.range' 1 n).map M).prod) s‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      apply Finset.sum_congr rfl
      intro s _
      rw [← Complex.ofReal_pow, Uv_normsq]
      push_cast
      ring
    exact_mod_cast h2
  · intro s
    have hD : 1 ≤ 4 ^ mw K (1 / 56) β := Nat.one_le_pow _ _ (by norm_num)
    apply mps_of_cut hn hD (fun x => (phiv (((List.range' 1 n).map M).prod) s).val x)
    intro j hj0 hjn
    have hcb := cut_bound n (mw K (1 / 56) β) hw1 M hM (fun k => stabVec (s k)) j hjn
    have h4 : 4 ^ (mw K (1 / 56) β - 1) ≤ 4 ^ mw K (1 / 56) β :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    refine le_trans (phiv_cut _ s j) (max_le hD ?_)
    exact le_trans hcb h4
  · rw [hgs]
    exact Finset.sum_congr rfl (fun s _ => (term_eq _ (w' s) s).symm)

end W312

open W312 in
/-- **Corollary 2.2 (Entanglement is strictly finite).** -/
theorem solution (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 0 ≤ β) :
    ∀ ℓ ≤ n, ∃ r : ℕ, (r : ℝ) ≤ Real.exp (Real.exp (10 * (K : ℝ) * betaTilde β)) ∧
      SchmidtNumberLE (prefixFinset n ℓ) (gibbs H β) r := by
  obtain ⟨p, ϕ, D, hD1, hp, hsum, hD, hmps, hg⟩ := part_ii n K hn H β hβ
  have h57 := ThermalMPSChain.observation_5_7 n hn D hD1 (Fintype.card (Fin n → Fin 6))
    (fun i => p ((Fintype.equivFin (Fin n → Fin 6)).symm i))
    (fun i => ϕ ((Fintype.equivFin (Fin n → Fin 6)).symm i))
    (fun i => hp _)
    (by rw [Equiv.sum_comp (Fintype.equivFin (Fin n → Fin 6)).symm p]; exact hsum)
    (fun i => hmps _)
  have hsum' : (∑ i, ((p ((Fintype.equivFin (Fin n → Fin 6)).symm i) : ℝ) : ℂ) •
      ketbra (ϕ ((Fintype.equivFin (Fin n → Fin 6)).symm i)).val) = gibbs H β := by
    rw [hg]
    exact Equiv.sum_comp (Fintype.equivFin (Fin n → Fin 6)).symm
      (fun s => (p s : ℂ) • ketbra (ϕ s).val)
  intro ℓ hℓ
  refine ⟨D, hD, ?_⟩
  rw [← hsum']
  exact h57.1 ℓ hℓ
