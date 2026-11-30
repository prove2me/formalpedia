-- Prove2me | Definitions.hex_3b.hex_31.Def_DistributedMIS_LocalLowerBound_Port3
-- name    : DistributedMIS_LocalLowerBound_Port3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:23:15.606671+00:00
-- url     : https://prove2.me/theorems/3b319e16-25a9-5149-93ce-6d2003ea0a73
-- title:
--   MIS LOCAL lower bound library, part 3 of 5
-- statement:
--   Part 3 of 5 of a machine-checked library proving the randomized LOCAL lower bound for maximal independent set of Seri Khoury and Aaron Schild, *No Truly Sublogarithmic-Round Algorithm for Distributed MIS in the LOCAL Model*: every randomized LOCAL algorithm that outputs an MIS with probability at least $\sigma$ needs
--
--   $$
--   T \ge \frac{\sigma}{100000}\cdot\frac{\log n}{\log\log n}
--   $$
--
--   rounds on all sufficiently large $n$.
--
--   The library is a port, to Lean 4.33 and Mathlib 0df444a, of the authors' Lean 4 development of the paper (modules `MISLocal.*`), followed by a bridge (`MISBridge.*`) to the platform's `LocalProgram` model. It covers finite probability spaces, entropy and conflict budgets, the occupancy bound, tree geometry of regular skeletons, clique blowups with random bipartite edges, tentative identifiers, the repaired simulation and the finite LOCAL obstruction. The modules in this part, in dependency order: ScalarEntropy, BernoulliRounding, LocalScalarMoment, TruncationNumerics, TruncationEstimate, GeometricTruncation, HomogeneousEntropy, ConditionalReadLocality, ProjectionConflict, GeometricBudget, Numerics, OccupancyNumerics, ListParameters, FiniteOccupancy, GraphBalls, GraphInputGeometry, PrivateGeometry, GraphOccupancy, Repair, Identifiers, Locality, GraphNeighborhoodIso.
--
--   Each part imports the previous one. Part 5 ends with `MISBridge.main_lower_bound`, which is exactly the mission's main theorem.
--
--   **Formalization Note** The parts are published as definition units only for packaging reasons. Every unit is sorry-free and every lemma in it is fully proved.
-- source:
--   Mission source paper (LOCAL MIS lower bound), port of the authors' Lean development

import Definitions.hex_ca.hex_51.Def_DistributedMIS_LocalLowerBound_Port2
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def binaryEntropy (p : ℝ) : ℝ := Real.negMulLog p + Real.negMulLog (1-p)
theorem binaryEntropy_le_rare {p : ℝ} (hp : p ≤ 1) :
    binaryEntropy p ≤ p + Real.negMulLog p := by
  have h := negMulLog_tangent (show 0 ≤ 1-p by linarith) (by norm_num : (0:ℝ) < 1)
  simp only [Real.log_one, mul_zero] at h
  unfold binaryEntropy
  linarith
theorem binaryEntropy_le_two_log {p D : ℝ}
    (hD : 0 < D) (hlog : 1 ≤ Real.log D) (hp : 1/D ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 2*p*Real.log D := by
  have hpp : 0 < p := lt_of_lt_of_le (one_div_pos.mpr hD) hp
  have hpl := Real.log_le_log (one_div_pos.mpr hD) hp
  simp only [one_div, Real.log_inv] at hpl
  have h := binaryEntropy_le_rare hp1
  simp only [Real.negMulLog] at h
  nlinarith [mul_le_mul_of_nonneg_left hpl hpp.le,
    mul_le_mul_of_nonneg_left hlog hpp.le]
namespace FiniteProb
variable {Ω : Type*} [Fintype Ω]
theorem bool_entropy (P : FiniteProb Bool) : P.entropy = binaryEntropy (P.weight true) := by
  have ht := P.total
  simp only [Fintype.sum_bool] at ht
  have hf : P.weight false = 1-P.weight true := by linarith
  simp [entropy, Fintype.sum_bool, binaryEntropy, hf, add_comm]
theorem scalar_pair_overlap (μ : FiniteProb Ω) (U V : Ω → Bool) {D p : ℝ}
    (hD : 0 < D) (hu : μ.prob (fun ω => U ω = true) = p)
    (hv : μ.prob (fun ω => V ω = true) = p)
    (htree : (D/2)*μ.entropyOf (fun ω => (U ω,V ω)) ≥ (D-1)*μ.entropyOf U) :
    p^2/2 - 2*binaryEntropy p/D ≤ μ.prob (fun ω => U ω = true ∧ V ω = true) := by
  let P := μ.map (fun ω => (U ω,V ω))
  let Q := (μ.map U).product (μ.map V)
  have hhu : μ.entropyOf U = binaryEntropy p := by
    change (μ.map U).entropy = _
    rw [bool_entropy]
    exact congrArg binaryEntropy hu
  have hhv : μ.entropyOf V = binaryEntropy p := by
    change (μ.map V).entropy = _
    rw [bool_entropy]
    exact congrArg binaryEntropy hv
  have hkl : P.kl Q ≤ 2*binaryEntropy p/D := by
    rw [show P.kl Q = μ.entropyOf U + μ.entropyOf V - μ.entropyOf (fun ω => (U ω,V ω)) from
      μ.kl_marginalProduct U V, hhu, hhv]
    rw [hhu] at htree
    apply (le_div_iff₀ hD).mpr
    nlinarith
  have hQ : Q.prob (fun ab => ab.1 = true ∧ ab.2 = true) = p^2 := by
    change ((μ.map U).product (μ.map V)).prob _ = _
    simp only [prob, expect, product, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [bit, Bool.false_eq_true, false_and, true_and, and_false,
      if_false, if_true, mul_zero, mul_one, add_zero, zero_add]
    change μ.prob (fun ω => U ω = true) * μ.prob (fun ω => V ω = true) = _
    rw [hu, hv, pow_two]
  have he := P.event_le_two_mul_add_kl Q (μ.dominated_marginalProduct U V)
    (fun ab => ab.1 = true ∧ ab.2 = true)
  rw [hQ] at he
  have hP : P.prob (fun ab => ab.1 = true ∧ ab.2 = true) =
      μ.prob (fun ω => U ω = true ∧ V ω = true) := μ.prob_map _ _
  rw [hP] at he
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteProb Bool where
  weight b := if b then p else 1-p
  nonneg b := by cases b <;> simp_all
  total := by simp [Fintype.sum_bool]
@[simp] theorem bernoulli_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).prob (fun b => b = true) = p := by
  simp [prob, expect, bernoulli, Fintype.sum_bool, bit]
variable {Ω I B : Type*} [Fintype Ω] [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
theorem bernoulli_table_mean (μ : FiniteProb Ω) (Y : I → Ω → B) (f : I → B → ℝ)
    (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) (i : I) :
    (μ.product (tableProbability (fun i b => bernoulli (f i b) (hf0 i b) (hf1 i b)))).prob
      (fun x => tableDraw Y i x = true) = μ.expect (fun ω => f i (Y i ω)) := by
  rw [prob, product_expect]
  apply μ.expect_congr
  intro ω
  exact (table_expect_one _ i (Y i ω) (fun b => bit (b=true))).trans (bernoulli_true _ _ _)
theorem bernoulli_table_moment (μ : FiniteProb Ω) (Y : I → Ω → B) (f : I → B → ℝ)
    (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) (i j : I) (hji : j ≠ i) :
    (μ.product (tableProbability (fun i b => bernoulli (f i b) (hf0 i b) (hf1 i b)))).prob
      (fun x => tableDraw Y i x = true ∧ tableDraw Y j x = true) =
        μ.expect (fun ω => f i (Y i ω)*f j (Y j ω)) := by
  rw [prob, product_expect]
  apply μ.expect_congr
  intro ω
  have he (t : I → B → Bool) :
      bit (tableDraw Y i (ω,t) = true ∧ tableDraw Y j (ω,t) = true) =
        bit (t i (Y i ω) = true)*bit (t j (Y j ω) = true) := by
    by_cases hi : t i (Y i ω) = true <;> by_cases hj : t j (Y j ω) = true <;>
      simp [tableDraw, bit, hi, hj]
  rw [expect_congr _ he, table_expect_pair _ i j hji (Y i ω) (Y j ω)
    (fun b => bit (b=true)) (fun b => bit (b=true))]
  change (bernoulli _ _ _).prob _ * (bernoulli _ _ _).prob _ = _
  rw [bernoulli_true, bernoulli_true]
theorem scalar_moment_from_rounding (μ : FiniteProb Ω) (Y : I → Ω → B) (f : I → B → ℝ)
    (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) (i j : I) (hji : j ≠ i)
    {D p : ℝ} (hD : 0 < D)
    (hi : μ.expect (fun ω => f i (Y i ω)) = p) (hj : μ.expect (fun ω => f j (Y j ω)) = p)
    (htree : let ν := μ.product (tableProbability (fun i b => bernoulli (f i b) (hf0 i b) (hf1 i b)))
      (D/2)*ν.entropyOf (fun x => (tableDraw Y i x,tableDraw Y j x)) ≥
        (D-1)*ν.entropyOf (tableDraw Y i)) :
    p^2/2-2*binaryEntropy p/D ≤ μ.expect (fun ω => f i (Y i ω)*f j (Y j ω)) := by
  have h := scalar_pair_overlap
    (μ.product (tableProbability (fun i b => bernoulli (f i b) (hf0 i b) (hf1 i b))))
    (tableDraw Y i) (tableDraw Y j) hD
    ((bernoulli_table_mean μ Y f hf0 hf1 i).trans hi)
    ((bernoulli_table_mean μ Y f hf0 hf1 j).trans hj) htree
  rwa [bernoulli_table_moment μ Y f hf0 hf1 i j hji] at h
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem bool_pair_ext (P Q : FiniteProb (Bool × Bool))
    (hfst : P.prob (fun ab => ab.1=true) = Q.prob (fun ab => ab.1=true))
    (hsnd : P.prob (fun ab => ab.2=true) = Q.prob (fun ab => ab.2=true))
    (hpair : P.prob (fun ab => ab.1=true ∧ ab.2=true) =
      Q.prob (fun ab => ab.1=true ∧ ab.2=true)) : P = Q := by
  have hP := P.total
  have hQ := Q.total
  simp only [prob, expect, Fintype.sum_prod_type, Fintype.sum_bool] at hfst hsnd hpair hP hQ
  norm_num [bit] at hfst hsnd hpair
  ext ab
  rcases ab with ⟨a,b⟩
  cases a <;> cases b <;> linarith
theorem entropyOf_const {Ω A : Type*} [Fintype Ω] [Fintype A] (μ : FiniteProb Ω) (a : A) :
    μ.entropyOf (fun _ => a) = 0 := by
  rw [entropyOf_eq_expect]
  have hm : (μ.map (fun _ => a)).weight a = 1 := by simp [map]
  simp [hm]
theorem condEntropy_const {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (μ : FiniteProb Ω) (X : Ω → A) (b : B) : μ.condEntropy X (fun _ => b) = μ.entropyOf X := by
  rw [condEntropy, entropyOf_const, sub_zero, entropy_pair_comm]
  exact μ.entropy_deterministic_pair X (fun _ => b)
theorem scalar_overlap_from_sources {I V E B : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    {T : I → Type} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → B) (f : V → B → ℝ)
    (hf0 : ∀ v b, 0 ≤ f v b) (hf1 : ∀ v b, f v b ≤ 1)
    (left right : E → V) (reads : V → Finset I) {d : ℕ}
    (hlocal : ∀ v, ReadsOnly (Y v) (reads v))
    (charge : SourceCharge left right reads (fun _ => ∅) (fun _ => ∅) d)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (hcard : 2*Fintype.card E = (d+1)*Fintype.card V)
    (hne : ∀ e, right e ≠ left e) (e₀ : E) {p c : ℝ}
    (hmean : ∀ v, (pi P).expect (fun ω => f v (Y v ω)) = p)
    (hmoment : ∀ e, (pi P).expect (fun ω => f (left e) (Y (left e) ω)*f (right e) (Y (right e) ω)) = c) :
    p^2/2-2*binaryEntropy p/((d:ℝ)+1) ≤ c := by
  let K := fun v b => bernoulli (f v b) (hf0 v b) (hf1 v b)
  let ν := (pi P).product (tableProbability K)
  let Z := tableDraw (A := Bool) Y
  have hmeans (v : V) : ν.prob (fun x => Z v x=true) = p :=
    (bernoulli_table_mean (pi P) Y f hf0 hf1 v).trans (hmean v)
  have hmoments (e : E) : ν.prob (fun x => Z (left e) x=true ∧ Z (right e) x=true) = c :=
    (bernoulli_table_moment (pi P) Y f hf0 hf1 _ _ (hne e)).trans (hmoment e)
  have hv (v : V) : ν.entropyOf (Z v) = binaryEntropy p := by
    change (ν.map (Z v)).entropy = _
    rw [bool_entropy]
    exact congrArg binaryEntropy (hmeans v)
  have he (e : E) : ν.entropyOf (fun x => (Z (left e) x,Z (right e) x)) =
      ν.entropyOf (fun x => (Z (left e₀) x,Z (right e₀) x)) := by
    apply congrArg entropy
    apply bool_pair_ext
    · simp only [prob_map, hmeans]
    · simp only [prob_map, hmeans]
    · simp only [prob_map, hmoments]
  have hv' (v : V) : ν.condEntropy (Z v) (fun x => observeInputs (∅ : Finset I) x.1) =
      ν.entropyOf (Z (left e₀)) := by
    have ho : (fun x : (∀ i, T i) × (V → B → Bool) => observeInputs (∅ : Finset I) x.1) =
        (fun _ => fun i => (none : Option (T i))) := by funext x i; simp [observeInputs]
    rw [ho, condEntropy_const, hv, hv]
  have he' (e : E) : ν.condEntropy (fun x => (Z (left e) x,Z (right e) x))
      (fun x => observeInputs (∅ : Finset I) x.1) =
        ν.entropyOf (fun x => (Z (left e₀) x,Z (right e₀) x)) := by
    have ho : (fun x : (∀ i, T i) × (V → B → Bool) => observeInputs (∅ : Finset I) x.1) =
        (fun _ => fun i => (none : Option (T i))) := by funext x i; simp [observeInputs]
    rw [ho, condEntropy_const]
    exact he e
  have ht := symmetric_table_entropy P Y K left right reads (fun _ => ∅) (fun _ => ∅)
    hlocal charge hdegree (by intro v e hve; exact Finset.empty_subset _) hcard hv' he'
  have h := scalar_pair_overlap ν (Z (left e₀)) (Z (right e₀))
    (show (0:ℝ) < (d:ℝ)+1 by positivity) (hmeans _) (hmeans _) (by
      simpa only [add_sub_cancel_right] using ht)
  rwa [hmoments] at h
end FiniteProb
end
end MISLocal
end
section
namespace MISLocal
noncomputable section
theorem quadratic_upper_bound {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : x^2 ≤ b*x+c^2) : x ≤ b+c := by
  by_contra hn
  have hp := lt_of_not_ge hn
  have hprod := mul_pos (sub_pos.mpr hp) (show 0 < x+c by linarith)
  nlinarith [mul_nonneg hb hc]
theorem truncation_moment_bound {D μ τ w q : ℝ}
    (hD : 0 < D) (hlog : 1 ≤ Real.log D) (hμ1 : μ ≤ 1)
    (hw : 0 ≤ w) (hq : q ≤ 1/D^2) (hmass : τ ≤ 2*μ+2/D)
    (hmoment : μ^2/2 - 2*binaryEntropy μ/D ≤ 4*w+q+2*(256*Real.log D/D)*μ) :
    τ ≤ 2100*Real.log D/D + 6*Real.sqrt w := by
  have hinv : 0 < 1/D := one_div_pos.mpr hD
  have hbase : 1/D ≤ Real.log D/D := div_le_div_of_nonneg_right hlog hD.le
  have hs := Real.sqrt_nonneg w
  by_cases hμ : 1/D ≤ μ
  · have hent := binaryEntropy_le_two_log hD hlog hμ hμ1
    have he := div_le_div_of_nonneg_right hent hD.le
    have hquad : μ^2 ≤ (1032*Real.log D/D)*μ + 8*w+2*q := by
      simp only [div_eq_mul_inv] at hmoment he ⊢
      nlinarith
    have hs2 := Real.sq_sqrt hw
    have hinv2 : (1/D)^2 = (1:ℝ)/D^2 := by ring
    have hc : 8*w+2*q ≤ (3*Real.sqrt w+2/D)^2 := by
      simp only [div_eq_mul_inv, ← inv_pow, one_mul] at hq ⊢
      nlinarith [mul_nonneg hs (inv_nonneg.mpr hD.le), sq_nonneg D⁻¹]
    have hμbound := quadratic_upper_bound
      (show 0 ≤ 1032*Real.log D/D by positivity)
      (show 0 ≤ 3*Real.sqrt w+2/D by positivity) (hquad.trans (by linarith))
    simp only [div_eq_mul_inv] at hμbound hmass hbase hinv ⊢
    nlinarith
  · have hμ' := le_of_not_ge hμ
    simp only [div_eq_mul_inv] at hμ' hmass hbase hinv ⊢
    nlinarith
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem tails_cover_product {a b x y : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*b ≤ x*y+a*bit (x<a)+b*bit (y<b) := by
  have hxy := mul_nonneg hx hy
  by_cases ha : x < a
  · have hab := mul_le_mul_of_nonneg_left hb1 ha0
    have hf := mul_nonneg hb0 (bit_nonneg (y<b))
    simp only [bit, ha, if_true, mul_one] at *
    linarith
  · by_cases hb : y < b
    · have hab := mul_le_mul_of_nonneg_right ha1 hb0
      simp only [bit, ha, hb, if_false, if_true, mul_zero, mul_one]
      linarith
    · simp only [bit, ha, hb, if_false, mul_zero, add_zero]
      exact mul_le_mul (le_of_not_gt ha) (le_of_not_gt hb) hb0 hx
namespace FiniteProb
variable {Ω A B C I : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype I]
theorem weighted_branch_at (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : Ω → B) (F : I → Ω → C) (coarse : I → C → B)
    (href : ∀ i ω, Y ω = coarse i (F i ω)) (ell M m : ℕ)
    (hD : 12 ≤ (Fintype.card I : ℝ)) (hlog : 1 ≤ Real.log (Fintype.card I : ℝ))
    (hM : 0 < M) (hm : 0 < m) (hellM : 32*ell ≤ M)
    (hsize : (M:ℝ)*Fintype.card I ≤ (Fintype.card I : ℝ)^4)
    (hratio : (M:ℝ)/m = 1/(Fintype.card I : ℝ))
    (hind : ∀ b, 0 < (μ.map Y).weight b → (μ.given Y b).Independent F)
    (hatom : ∀ b, 0 < (μ.map Y).weight b → ∀ a,
      ((μ.given Y b).map U).weight (some a) ≤ 1/(m:ℝ)) (i₀ : I)
    (hsym : ∀ i, μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω) *
      bit (((μ.given (F i) (F i ω)).map U).tail ell <
        μ.occupancyScalar U Y (Fintype.card I) (Y ω))) =
      μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω) *
      bit (((μ.given (F i₀) (F i₀ ω)).map U).tail ell <
        μ.occupancyScalar U Y (Fintype.card I) (Y ω)))) :
    μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω) *
      bit (((μ.given (F i₀) (F i₀ ω)).map U).tail ell <
        μ.occupancyScalar U Y (Fintype.card I) (Y ω))) ≤
      (256*Real.log (Fintype.card I : ℝ)/(Fintype.card I : ℝ)) *
        μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω)) := by
  have h := μ.weighted_branch_failures U Y F coarse href ell M m hD hlog hM hm hellM hsize hratio hind hatom
  simp only [hsym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hd : (0:ℝ) < Fintype.card I := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  nlinarith
theorem expected_product_from_tails (μ : FiniteProb Ω) (f g x y : Ω → ℝ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    (hx : ∀ ω, 0 ≤ x ω) (hy : ∀ ω, 0 ≤ y ω)
    {a b c : ℝ} (htail : μ.expect (fun ω => x ω*y ω) ≤ a)
    (hfail : μ.expect (fun ω => f ω*bit (x ω<f ω)) ≤ b)
    (hfail' : μ.expect (fun ω => g ω*bit (y ω<g ω)) ≤ c) :
    μ.expect (fun ω => f ω*g ω) ≤ a+b+c := by
  have h := μ.expect_mono (fun ω => tails_cover_product (hf0 ω) (hf1 ω) (hg0 ω) (hg1 ω) (hx ω) (hy ω))
  rw [expect_add, expect_add] at h
  linarith
omit [Fintype A] in
theorem truncation_from_local_moments (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : Ω → B) (g x y : Ω → ℝ) {D w q : ℝ}
    (hD : 0 < D) (hlog : 1 ≤ Real.log D) (hw : 0 ≤ w) (hq : q ≤ 1/D^2)
    (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    (hx : ∀ ω, 0 ≤ x ω) (hy : ∀ ω, 0 ≤ y ω)
    (htail : μ.expect (fun ω => x ω*y ω) ≤ 4*w+q)
    (hfail : μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω) *
      bit (x ω < μ.occupancyScalar U Y D (Y ω))) ≤
        (256*Real.log D/D)*μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω)))
    (hfail' : μ.expect (fun ω => g ω*bit (y ω<g ω)) ≤
        (256*Real.log D/D)*μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω)))
    (hscalar : (μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω)))^2/2 -
      2*binaryEntropy (μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω)))/D ≤
        μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω)*g ω)) :
    μ.prob (fun ω => U ω ≠ none) ≤ 2100*Real.log D/D+6*Real.sqrt w := by
  have hup := μ.expected_product_from_tails (fun ω => μ.occupancyScalar U Y D (Y ω)) g x y
    (fun ω => μ.occupancyScalar_nonneg U Y D (Y ω))
    (fun ω => μ.occupancyScalar_le_one U Y hD (Y ω)) hg0 hg1 hx hy htail hfail hfail'
  apply truncation_moment_bound hD hlog
    (μ.expect_le_const (fun ω => μ.occupancyScalar_le_one U Y hD (Y ω))) hw hq
    (μ.occupancyScalar_mass U Y D)
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem geometric_truncation {I V E A : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {T : I → Type} [∀ i, Fintype (T i)] {d r : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d r)
    (U : V → (∀ i, T i) → Option A)
    (hhom : ViewHomogeneous (pi P) U g.vertexObservation g.sharedObservation g.left g.right)
    (j : ℕ) (hj : j < r) (e₀ : E) (ell M m : ℕ)
    (hD : 12 ≤ (d:ℝ)+1) (hlog : 1 ≤ Real.log ((d:ℝ)+1))
    (hell : 0 < ell) (hM : 0 < M) (hm : 0 < m) (hellM : 32*ell ≤ M)
    (hsize : (M:ℝ)*((d:ℝ)+1) ≤ ((d:ℝ)+1)^4)
    (hratio : (M:ℝ)/m = 1/((d:ℝ)+1))
    (hatom : ∀ v b, 0 < ((pi P).map (g.vertexObservation (j+1) v)).weight b → ∀ a,
      (((pi P).given (g.vertexObservation (j+1) v) b).map (U v)).weight (some a) ≤ 1/(m:ℝ))
    (G : (∀ i, Option (T i)) → A × A → Bool) {q : ℝ}
    (hbad : (pi P).prob (fun ω => exceptionalMatrix ell (G (g.sharedObservation (j+1) e₀ ω))) ≤ q)
    (hq : q ≤ 1/((d:ℝ)+1)^2) :
    (pi P).prob (fun ω => U (g.left e₀) ω ≠ none) ≤
      2100*Real.log ((d:ℝ)+1)/((d:ℝ)+1) +
        6*Real.sqrt ((pi P).kernelConflict
          (fun ω => ((pi P).given (g.vertexObservation j (g.left e₀)) (g.vertexObservation j (g.left e₀) ω)).map (U (g.left e₀)))
          (fun ω => ((pi P).given (g.vertexObservation j (g.right e₀)) (g.vertexObservation j (g.right e₀) ω)).map (U (g.right e₀)))
          (fun ω => G (g.sharedObservation (j+1) e₀ ω))) := by
  let μ := pi P
  let D : ℝ := (d:ℝ)+1
  let W := g.vertexObservation (T := T)
  let F := g.sharedObservation (T := T)
  let f := fun v => μ.occupancyScalar (U v) (W (j+1) v) D
  let p := μ.expect (fun ω => f (g.left e₀) (W (j+1) (g.left e₀) ω))
  have hDp : 0 < D := by dsimp [D]; positivity
  have hmean (v : V) : μ.expect (fun ω => f v (W (j+1) v ω)) = p :=
    hhom.scalar_mean (j+1) D e₀ v (g.endpoint_cover v)
  have hscalar := scalar_overlap_from_sources P (W (j+1)) f
    (fun v b => μ.occupancyScalar_nonneg (U v) (W (j+1) v) D b)
    (fun v b => μ.occupancyScalar_le_one (U v) (W (j+1) v) hDp b)
    g.left g.right g.readers
    (fun v => observeInputs_readsOnly _ _ (g.vertex_readers (j+1) v (by omega)))
    g.unconditionedCharge g.degree g.edgeCount g.noLoop e₀ hmean
    (fun e => hhom.scalar_pair_moment (j+1) D e₀ e)
  have hfailure (v : V) (hve : edgeIncident g.left g.right v e₀) :
      μ.expect (fun ω => f v (W (j+1) v ω) *
        bit (((μ.given (F (j+1) e₀) (F (j+1) e₀ ω)).map (U v)).tail ell < f v (W (j+1) v ω))) ≤
          (256*Real.log D/D)*p := by
    have hc : Fintype.card {e // edgeIncident g.left g.right v e} = d+1 := by
      rw [Fintype.card_subtype, g.degree]
    have href (e : {e // edgeIncident g.left g.right v e}) (ω : ∀ i, T i) :
        W (j+1) v ω = restrictObservation (g.vertex (j+1) v) (F (j+1) e.val ω) :=
      g.vertex_from_shared (j+1) (by omega) v e.val e.property ω
    have hh := μ.weighted_branch_at (U v) (W (j+1) v)
      (fun e : {e // edgeIncident g.left g.right v e} => F (j+1) e.val)
      (fun _ => restrictObservation (g.vertex (j+1) v)) href ell M m
      (by simpa only [hc, Nat.cast_add, Nat.cast_one] using hD)
      (by simpa only [hc, Nat.cast_add, Nat.cast_one] using hlog) hM hm hellM
      (by simpa only [hc, Nat.cast_add, Nat.cast_one] using hsize)
      (by simpa only [hc, Nat.cast_add, Nat.cast_one] using hratio)
      (g.branch_views_independent P (j+1) (by omega) v) (hatom v) ⟨e₀,hve⟩
      (fun e => by
        simpa only [hc, Nat.cast_add, Nat.cast_one] using
          hhom.weighted_failure_equal (j+1) D ell v e₀ e.val hve e.property)
    have hh' : μ.expect (fun ω => f v (W (j+1) v ω) *
        bit (((μ.given (F (j+1) e₀) (F (j+1) e₀ ω)).map (U v)).tail ell < f v (W (j+1) v ω))) ≤
          (256*Real.log D/D)*μ.expect (fun ω => f v (W (j+1) v ω)) := by
      simpa only [hc, Nat.cast_add, Nat.cast_one] using hh
    rwa [hmean] at hh'
  have htail := μ.projected_endpoint_tails (U (g.left e₀)) (U (g.right e₀))
    (W j (g.left e₀)) (W j (g.right e₀)) (F (j+1) e₀)
    (restrictObservation (g.shared (j+1) e₀)) (restrictObservation (g.shared (j+1) e₀))
    (g.next_shared_from_vertex j hj (g.left e₀) e₀ (Or.inl rfl))
    (g.next_shared_from_vertex j hj (g.right e₀) e₀ (Or.inr rfl))
    (g.endpoint_views_independent P j hj e₀) G hell hbad
  exact μ.truncation_from_local_moments (U (g.left e₀)) (W (j+1) (g.left e₀))
    (fun ω => f (g.right e₀) (W (j+1) (g.right e₀) ω))
    (fun ω => ((μ.given (F (j+1) e₀) (F (j+1) e₀ ω)).map (U (g.left e₀))).tail ell)
    (fun ω => ((μ.given (F (j+1) e₀) (F (j+1) e₀ ω)).map (U (g.right e₀))).tail ell)
    hDp hlog (μ.kernelConflict_nonneg _ _ _) hq
    (fun ω => μ.occupancyScalar_nonneg _ _ _ _)
    (fun ω => μ.occupancyScalar_le_one _ _ hDp _)
    (fun ω => listTail_nonneg _ _) (fun ω => listTail_nonneg _ _) htail
    (hfailure (g.left e₀) (Or.inl rfl)) (hfailure (g.right e₀) (Or.inr rfl)) hscalar
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem homogeneous_conditional_entropy {I V E A : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype E] [Fintype A]
    {T : I → Type*} [∀ i, Fintype (T i)] {d r : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d r)
    (U : V → (∀ i, T i) → Option A)
    (hlocal : ∀ v, ReadsOnly (U v) (g.readers v))
    (hhom : ViewHomogeneous (pi P) U g.vertexObservation g.sharedObservation g.left g.right)
    (j : ℕ) (hj : j ≤ r) (e₀ : E) :
    (((d:ℝ)+1)/2)*(pi P).condEntropy (fun ω => (U (g.left e₀) ω,U (g.right e₀) ω))
      (g.sharedObservation j e₀) ≥
        (d:ℝ)*(pi P).condEntropy (U (g.left e₀)) (g.vertexObservation j (g.left e₀)) := by
  exact symmetric_conditional_entropy_finite P U g.left g.right g.readers (g.vertex j) (g.shared j)
    hlocal (g.charge j hj) g.edgeCount
    (fun v => hhom.vertex_conditional_entropy j e₀ v (g.endpoint_cover v))
    (fun e => hhom.edge_conditional_entropy j e₀ e)
theorem keptOutput_readsOnly {I A B : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] [Fintype A] [Fintype B]
    (μ : FiniteProb (∀ i, T i)) (U : (∀ i, T i) → Option A) (Y : (∀ i, T i) → B)
    (m : ℕ) (R : Finset I) (hU : ReadsOnly U R) (hY : ReadsOnly Y R) :
    ReadsOnly (μ.keptOutput U Y m) R := by
  intro x z hxz
  simp only [keptOutput, hU x z hxz, hY x z hxz]
theorem deletedOutput_readsOnly {I A B : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] [Fintype A] [Fintype B]
    (μ : FiniteProb (∀ i, T i)) (U : (∀ i, T i) → Option A) (Y : (∀ i, T i) → B)
    (m : ℕ) (R : Finset I) (hU : ReadsOnly U R) (hY : ReadsOnly Y R) :
    ReadsOnly (μ.deletedOutput U Y m) R := by
  intro x z hxz
  simp only [deletedOutput, hU x z hxz, hY x z hxz]
theorem survivor_readsOnly {I A B : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] [Fintype A] [Fintype B]
    (μ : FiniteProb (∀ i, T i)) (U : (∀ i, T i) → Option A) (Y : ℕ → (∀ i, T i) → B)
    (m n : ℕ) (R : Finset I) (hU : ReadsOnly U R) (hY : ∀ j, j < n → ReadsOnly (Y j) R) :
    ReadsOnly (μ.survivor U Y m n) R := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    exact μ.keptOutput_readsOnly _ _ m R (ih (fun j hj => hY j (by omega))) (hY n (by omega))
theorem firstDeleted_readsOnly {I A B : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] [Fintype A] [Fintype B]
    (μ : FiniteProb (∀ i, T i)) (U : (∀ i, T i) → Option A) (Y : ℕ → (∀ i, T i) → B)
    (m n : ℕ) (R : Finset I) (hU : ReadsOnly U R) (hY : ∀ j, j ≤ n → ReadsOnly (Y j) R) :
    ReadsOnly (μ.firstDeleted U Y m n) R :=
  μ.deletedOutput_readsOnly _ _ m R
    (μ.survivor_readsOnly U Y m n R hU (fun j hj => hY j hj.le)) (hY n (le_refl n))
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem conditional_product_disjoint_reads {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] (P : ∀ i, FiniteProb (T i))
    (f h : (∀ i, T i) → ℝ) (R S L : Finset I)
    (hf : ReadsOnly f R) (hh : ReadsOnly h S) (hinter : R ∩ S ⊆ L)
    (y : ∀ i, Option (T i)) (hy : 0 < ((pi P).map (observeInputs L)).weight y) :
    ((pi P).given (observeInputs L) y).expect (fun x => f x*h x) =
      ((pi P).given (observeInputs L) y).expect f * ((pi P).given (observeInputs L) y).expect h := by
  have hind := conditional_independent_of_disjoint_reads P
    (fun b : Bool => if b then h else f) (fun b : Bool => if b then S else R) L
    (by intro b; cases b <;> assumption)
    (by
      intro b c hbc i hi hi'
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · exact hinter (Finset.mem_inter.mpr ⟨hi,hi'⟩)
      · exact hinter (Finset.mem_inter.mpr ⟨hi',hi⟩)
      · exact False.elim (hbc rfl)) y hy
  simpa only [Bool.false_eq_true, if_false, if_true, id_eq] using hind.bool_product id id
theorem conditional_reads_irrelevance {I A : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] [Fintype A]
    (P : ∀ i, FiniteProb (T i)) (U : (∀ i, T i) → A) (R S L : Finset I)
    (hU : ReadsOnly U R) (hSL : S ⊆ L) (hinter : R ∩ L ⊆ S)
    (ω : ∀ i, T i) (hω : 0 < (pi P).weight ω) :
    (((pi P).given (observeInputs L) (observeInputs L ω)).map U) =
      (((pi P).given (observeInputs S) (observeInputs S ω)).map U) := by
  let μ := pi P
  let F := observeInputs (T := T) L
  let Y := observeInputs (T := T) S
  have href (x : ∀ i, T i) : Y x = restrictObservation S (F x) :=
    (restrictObservation_observe S L hSL x).symm
  have hF := μ.map_weight_pos F hω
  have hY := μ.map_weight_pos Y hω
  have hc : 0 < ((μ.given Y (Y ω)).map F).weight (F ω) := by
    have he := μ.given_refinement_mass F Y (restrictObservation S) href (F ω)
      (by rwa [← href ω])
    rw [← href ω] at he
    rw [he]
    exact div_pos hF hY
  have hn := μ.given_given_refinement F Y (restrictObservation S) href (F ω) hF
  rw [← href ω] at hn
  rw [← hn]
  ext a
  rw [given_pair_mass _ U F a (F ω) hc]
  have hprod := conditional_product_disjoint_reads P (fun x => bit (U x=a)) (fun x => bit (F x=F ω))
    R L S (by intro x z hxz; exact congrArg (fun u => bit (u=a)) (hU x z hxz))
    (by
      intro x z hxz
      exact congrArg (fun u => bit (u=F ω))
        ((observeInputs_readsOnly L L (Finset.Subset.refl L)) x z hxz))
    hinter (Y ω) hY
  have heq : ((μ.given Y (Y ω)).map (fun x => (U x,F x))).weight (a,F ω) =
      ((μ.given Y (Y ω)).map U).weight a * ((μ.given Y (Y ω)).map F).weight (F ω) := by
    change (μ.given Y (Y ω)).expect (fun x => bit ((U x,F x)=(a,F ω))) = _
    rw [expect_congr _ (fun x => show bit ((U x,F x)=(a,F ω)) = bit (U x=a)*bit (F x=F ω) from by
      by_cases hu : U x=a <;> by_cases hf : F x=F ω <;> simp [bit, Prod.mk.injEq, hu, hf])]
    exact hprod
  rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hc)]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
theorem projectedPair_conflict_eq (μ : FiniteProb Ω) (U V : Ω → Option A)
    (F : Ω → C) (y z : C → B) (G : C → A × A → Bool) :
    (μ.projectedPair F U V y z).prob (selectedConflict (fun c a b => G c (a,b)=true)) =
      μ.kernelConflict (fun ω => (μ.given (fun x => y (F x)) (y (F ω))).map U)
        (fun ω => (μ.given (fun x => z (F x)) (z (F ω))).map V) (fun ω => G (F ω)) := by
  let f := fun c => ∑ a, ∑ b, ((μ.given (fun x => y (F x)) (y c)).map U).weight (some a) *
    ((μ.given (fun x => z (F x)) (z c)).map V).weight (some b)*bit (G c (a,b)=true)
  change _ = μ.expect (fun ω => f (F ω))
  rw [← μ.expect_map F f]
  simp only [prob, expect, projectedPair, Fintype.sum_prod_type, Fintype.sum_option,
    selectedConflict, bit_false, mul_zero, Finset.sum_const_zero, zero_add, f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
theorem given_const (μ : FiniteProb Ω) (c b : B) : μ.given (fun _ => c) b = μ := by
  by_cases h : c=b
  · subst b
    have hp : (μ.map (fun _ => c)).weight c = 1 := by simp [map]
    ext ω
    rw [given_weight _ _ c (by rw [hp]; norm_num), hp]
    simp [bit]
  · have hz : (μ.map (fun _ => c)).weight b = 0 := by simp [map, h]
    simp only [given, hz, lt_self_iff_false, dif_neg, not_false_eq_true]
theorem given_empty_observation {I : Type*} [DecidableEq I] {T : I → Type*}
    [Fintype I] [∀ i, Fintype (T i)] (P : FiniteProb (∀ i, T i)) (b : ∀ i, Option (T i)) :
    P.given (observeInputs ∅) b = P := by
  have he : observeInputs (T := T) ∅ = fun _ => fun i => (none : Option (T i)) := by
    funext x i
    simp [observeInputs]
  rw [he, given_const]
theorem kernelConflict_constant (μ : FiniteProb Ω) (P Q : FiniteProb (Option A))
    (G : Ω → A × A → Bool) {c : ℝ} (hfair : ∀ a b, μ.prob (fun ω => G ω (a,b)=true) = c) :
    μ.kernelConflict (fun _ => P) (fun _ => Q) G =
      P.prob (fun a => a ≠ none)*Q.prob (fun a => a ≠ none)*c := by
  have hf (a b : A) : μ.expect (fun ω => bit (G ω (a,b)=true)) = c := hfair a b
  simp only [kernelConflict, expect_sum, expect_mul, hf, ← Finset.mul_sum, ← Finset.sum_mul,
    occupied_mass]
omit [Fintype A] [Fintype C] in
theorem zero_conflict_of_restrictions (μ : FiniteProb Ω) (U V U' V' : Ω → Option A)
    (F : Ω → C) (E : C → A → A → Prop)
    (hU : ∀ ω a, U' ω=some a → U ω=some a) (hV : ∀ ω a, V' ω=some a → V ω=some a)
    (hz : μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) = 0) :
    μ.prob (fun ω => selectedConflict E (F ω,U' ω,V' ω)) = 0 := by
  apply le_antisymm _ (μ.prob_nonneg _)
  calc
    _ ≤ μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) := μ.prob_mono (fun ω =>
      selectedConflict_of_restriction E _ _ _ _ _ (hU ω) (hV ω))
    _ = 0 := hz
theorem initial_projection_conflict {I V E : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [Fintype E]
    {T : I → Type*} [∀ i, Fintype (T i)] {d r : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d r)
    (U : V → (∀ i, T i) → Option A) (hlocal : ∀ v, ReadsOnly (U v) (g.readers v))
    (e : E) (G : (∀ i, Option (T i)) → A × A → Bool) :
    (pi P).kernelConflict
      (fun ω => (((pi P).given (g.vertexObservation 0 (g.left e)) (g.vertexObservation 0 (g.left e) ω)).map (U (g.left e))))
      (fun ω => (((pi P).given (g.vertexObservation 0 (g.right e)) (g.vertexObservation 0 (g.right e) ω)).map (U (g.right e))))
      (fun ω => G (g.sharedObservation 0 e ω)) =
        (pi P).prob (fun ω => selectedConflict (fun b a a' => G b (a,a')=true)
          (g.sharedObservation 0 e ω,U (g.left e) ω,U (g.right e) ω)) := by
  let μ := pi P
  let F := g.sharedObservation (T := T) 0 e
  let conflict := fun ω => selectedConflict (fun b a a' => G b (a,a')=true)
    (F ω,U (g.left e) ω,U (g.right e) ω)
  have hind (b) (hb : 0 < (μ.map F).weight b) :
      (μ.given F b).map (fun ω => (U (g.left e) ω,U (g.right e) ω)) =
        ((μ.given F b).map (U (g.left e))).product ((μ.given F b).map (U (g.right e))) := by
    apply independent_bool_pair_distribution _ (fun b : Bool => if b then U (g.right e) else U (g.left e))
    apply conditional_independent_of_disjoint_reads P _
      (fun b : Bool => if b then g.readers (g.right e) else g.readers (g.left e)) (g.shared 0 e)
      (by intro b; cases b <;> exact hlocal _) _ b hb
    intro s t hst i hi hi'
    cases s <;> cases t
    · exact False.elim (hst rfl)
    · exact g.initial_reader_overlap e (Finset.mem_inter.mpr ⟨hi,hi'⟩)
    · exact g.initial_reader_overlap e (Finset.mem_inter.mpr ⟨hi',hi⟩)
    · exact False.elim (hst rfl)
  have hk (v) (hv : edgeIncident g.left g.right v e) (ω) (hω : 0 < μ.weight ω) :
      ((μ.given (g.vertexObservation 0 v) (g.vertexObservation 0 v ω)).map (U v)) =
        ((μ.given F (F ω)).map (U v)) := by
    exact (conditional_reads_irrelevance P (U v) (g.readers v) (g.vertex 0 v) (g.shared 0 e)
      (hlocal v) (g.contains 0 v e (Nat.zero_le r) hv) (g.initial_shared_overlap v e hv) ω hω).symm
  change μ.expect _ = μ.prob conflict
  have he : μ.expect (fun ω => (μ.given F (F ω)).prob conflict) = μ.prob conflict := by
    rw [← μ.expect_map F (fun b => (μ.given F b).prob conflict)]
    exact μ.total_conditional_expectation F (fun ω => bit (conflict ω))
  rw [← he]
  apply μ.expect_congr_on_support
  intro ω hω
  try dsimp only
  rw [hk _ (Or.inl rfl) ω hω, hk _ (Or.inr rfl) ω hω]
  rw [← product_selected_probability, ← hind (F ω) (μ.map_weight_pos F hω), prob_map]
  symm
  apply μ.given_prob_congr F (F ω) (μ.map_weight_pos F hω)
  intro x hx
  simp only [conflict, hx, selectedConflict]
  rfl
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem geometric_projection_budget {I V E A : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype E] [Fintype A]
    {T : I → Type*} [∀ i, Fintype (T i)] {d r : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d r)
    (U : V → (∀ i, T i) → Option A)
    (hlocal : ∀ v, ReadsOnly (U v) (g.readers v))
    (hhom : ViewHomogeneous (pi P) U g.vertexObservation g.sharedObservation g.left g.right)
    (j : ℕ) (hj : j ≤ r) (e₀ : E) (S : (∀ i, Option (T i)) → Finset A) {m : ℝ}
    (hm : 0 < m) (hcard : ∀ b, ((S b).card:ℝ) ≤ m)
    (hsupport : ∀ b, 0 < ((pi P).map (g.vertexObservation j (g.left e₀))).weight b → ∀ a,
      a ∉ S b → (((pi P).given (g.vertexObservation j (g.left e₀)) b).map (U (g.left e₀))).weight (some a)=0)
    (G : (∀ i, Option (T i)) → A × A → Bool)
    (hzero : (pi P).prob (fun ω => selectedConflict (fun b a a' => G b (a,a')=true)
      (g.sharedObservation j e₀ ω,U (g.left e₀) ω,U (g.right e₀) ω)) = 0) :
    (pi P).kernelConflict
      (fun ω => (((pi P).given (g.vertexObservation j (g.left e₀)) (g.vertexObservation j (g.left e₀) ω)).map (U (g.left e₀))))
      (fun ω => (((pi P).given (g.vertexObservation j (g.right e₀)) (g.vertexObservation j (g.right e₀) ω)).map (U (g.right e₀))))
      (fun ω => G (g.sharedObservation j e₀ ω)) ≤
        2*massBudget m ((pi P).prob (fun ω => U (g.left e₀) ω ≠ none))/((d:ℝ)+1) := by
  let μ := pi P
  let F := g.sharedObservation (T := T) j e₀
  let y := restrictObservation (T := T) (g.vertex j (g.left e₀))
  let z := restrictObservation (T := T) (g.vertex j (g.right e₀))
  have hy (ω : ∀ i, T i) : y (F ω) = g.vertexObservation j (g.left e₀) ω :=
    (g.vertex_from_shared j hj (g.left e₀) e₀ (Or.inl rfl) ω).symm
  have hz (ω : ∀ i, T i) : z (F ω) = g.vertexObservation j (g.right e₀) ω :=
    (g.vertex_from_shared j hj (g.right e₀) e₀ (Or.inr rfl) ω).symm
  have h := μ.direct_projection_rare_bound F (U (g.left e₀)) (U (g.right e₀)) y z S
    (selectedConflict (fun b a a' => G b (a,a')=true))
    (D := (d:ℝ)+1) (K := 0) (by positivity) hm (le_refl 0) hcard
    (by simpa only [hy] using hsupport)
    (by simpa only [hy, hz] using hhom.vertex_conditional_entropy j e₀ (g.right e₀) (g.endpoint_cover _))
    (by
      have he := homogeneous_conditional_entropy P g U hlocal hhom j hj e₀
      simpa only [hy, hz, add_sub_cancel_right, add_zero] using he)
    (by rwa [prob_map])
  rw [projectedPair_conflict_eq] at h
  simpa only [hy, hz] using h
end FiniteProb
end
end MISLocal
end
section
namespace MISLocal
noncomputable section
def occupancyCap (r : ℕ) (D : ℝ) : ℝ := min 1 (5000 * (r : ℝ) * Real.log D / D)
theorem obstruction_at_least_half {ε δ γ : ℝ}
    (hε : ε ≤ 1 / 3) (herrors : δ + γ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ (1 - ε) * (1 - δ - γ) := by
  have h1 : (2 / 3 : ℝ) ≤ 1 - ε := by linarith
  have h2 : (3 / 4 : ℝ) ≤ 1 - δ - γ := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
theorem degree_round_lower_bound {T : ℕ} {D ε δ γ : ℝ}
    (hD : 1 < D) (hε : ε ≤ 1 / 3) (herrors : δ + γ ≤ 1 / 4)
    (hobstruction : (1 - ε) * (1 - δ - γ) ≤ occupancyCap (T + 3) D) :
    D / (10000 * Real.log D) - 3 ≤ (T : ℝ) := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hD0 : 0 < D := lt_trans zero_lt_one hD
  have hcap : (1 / 2 : ℝ) ≤ 5000 * ((T : ℝ) + 3) * Real.log D / D := by
    have h := (obstruction_at_least_half hε herrors).trans hobstruction
    exact h.trans (by simp only [occupancyCap, Nat.cast_add, Nat.cast_ofNat]; exact min_le_right _ _)
  have hmul := (le_div_iff₀ hD0).mp hcap
  have hden : 0 < 10000 * Real.log D := by positivity
  have hratio : D / (10000 * Real.log D) ≤ (T : ℝ) + 3 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith
theorem size_round_lower_bound {T : ℕ} {D n ε δ γ : ℝ}
    (hD : 1 < D)
    (hDlower : Real.log n / 5 ≤ D)
    (hDupper : D ≤ Real.log n)
    (hlarge : 3 ≤ Real.log n / (100000 * Real.log (Real.log n)))
    (hε : ε ≤ 1 / 3) (herrors : δ + γ ≤ 1 / 4)
    (hobstruction : (1 - ε) * (1 - δ - γ) ≤ occupancyCap (T + 3) D) :
    Real.log n / (100000 * Real.log (Real.log n)) ≤ (T : ℝ) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hn1 : 1 < Real.log n := lt_of_lt_of_le hD hDupper
  have hlogn : 0 < Real.log n := lt_trans zero_lt_one hn1
  have hloglog : 0 < Real.log (Real.log n) := Real.log_pos hn1
  have hlogs : Real.log D ≤ Real.log (Real.log n) :=
    Real.log_le_log (lt_trans zero_lt_one hD) hDupper
  have hbase := degree_round_lower_bound hD hε herrors hobstruction
  have hfrac : 2 * (Real.log n / (100000 * Real.log (Real.log n))) ≤
      D / (10000 * Real.log D) := by
    calc
      _ = (Real.log n / 5) / (10000 * Real.log (Real.log n)) := by ring
      _ ≤ D / (10000 * Real.log (Real.log n)) :=
        div_le_div_of_nonneg_right hDlower (by positivity)
      _ ≤ D / (10000 * Real.log D) :=
        div_le_div_of_nonneg_left (le_of_lt (lt_trans zero_lt_one hD))
          (by positivity) (by nlinarith)
  linarith
theorem collision_numerator_nonnegative (L : ℕ) :
    0 ≤ (L : ℝ) * ((L : ℝ) - 1) := by
  cases L with
  | zero => norm_num
  | succ L => have h : (0 : ℝ) ≤ L := Nat.cast_nonneg L; push_cast; nlinarith
theorem cast_padding {n k N : ℕ} (hfit : k * N ≤ n) :
    ((n - k * N : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) * (N : ℝ) := by
  rw [Nat.cast_sub hfit, Nat.cast_mul]
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem occupancy_excess_squared {I : Type*} [Fintype I]
    (τ w : I → ℝ) {p pf ε b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hε : 0 ≤ ε) (hpf : 0 ≤ pf)
    (hfinal : pf^2 = 2*ε) (hmass : p = pf + ∑ i, τ i)
    (hloss : ∀ i, τ i ≤ b + 6*Real.sqrt (w i))
    (hexcess : (Fintype.card I : ℝ)*b ≤ p) :
    (p - (Fintype.card I : ℝ)*b)^2 ≤
      (36*(Fintype.card I : ℝ)+2) * (ε + ∑ i, w i) := by
  have hpf' : pf = Real.sqrt 2 * Real.sqrt ε := by
    have hs : (Real.sqrt 2 * Real.sqrt ε)^2 = 2*ε := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hε]
    have hn := mul_nonneg (Real.sqrt_nonneg (2:ℝ)) (Real.sqrt_nonneg ε)
    nlinarith
  let a : Option I → ℝ := fun i => match i with | none => Real.sqrt 2 | some _ => 6
  let c : Option I → ℝ := fun i => match i with | none => Real.sqrt ε | some i => Real.sqrt (w i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) a c
  simp only [Fintype.sum_option, a, c, Real.sq_sqrt hε, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (hw _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hloss i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hp : p - (Fintype.card I : ℝ)*b ≤
      Real.sqrt 2 * Real.sqrt ε + ∑ i, 6*Real.sqrt (w i) := by rw [← hpf']; linarith
  have hnq : 0 ≤ Real.sqrt 2 * Real.sqrt ε + ∑ i, 6*Real.sqrt (w i) := by positivity
  have hq := sq_le_sq₀ (sub_nonneg.mpr hexcess) hnq
  have hs := (hq.mpr hp).trans hcs
  nlinarith
theorem massBudget_le_seven {D m r p : ℝ}
    (hD : 0 < D) (hlog : 1 ≤ Real.log D) (hm : 0 < m)
    (hmupper : m ≤ D^4) (hr : 0 < r) (hrupper : r ≤ D) (hp : 1/D ≤ p) :
    massBudget (m*r) p ≤ 7*p*Real.log D := by
  have hp' : 0 < p := lt_of_lt_of_le (one_div_pos.mpr hD) hp
  have hml := Real.log_le_log hm hmupper
  rw [Real.log_pow] at hml
  have hrl := Real.log_le_log hr hrupper
  have hpl := Real.log_le_log (one_div_pos.mpr hD) hp
  simp only [one_div, Real.log_inv] at hpl
  have heq : massBudget (m*r) p = p * (1 + Real.log m + Real.log r - Real.log p) := by
    rw [massBudget, Real.log_mul (ne_of_gt hm) (ne_of_gt hr), Real.negMulLog]
    ring
  rw [heq]
  have hinside : 1 + Real.log m + Real.log r - Real.log p ≤ 7*Real.log D := by
    norm_num at hml
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hinside hp'.le]
theorem occupancy_cap_from_squared_budget {r : ℕ} {D m p S : ℝ}
    (hr : 1 ≤ r) (hD : 0 < D) (hlog : 1 ≤ Real.log D)
    (hm : 0 < m) (hmupper : m ≤ D^4) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbudget : S ≤ 2 * massBudget (m*(r:ℝ)) p / D)
    (hexcess : (r:ℝ)*(2100*Real.log D/D) ≤ p →
      (p - (r:ℝ)*(2100*Real.log D/D))^2 ≤ (36*(r:ℝ)+2)*S) :
    p ≤ occupancyCap r D := by
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr1
  have hl0 : 0 ≤ Real.log D := le_trans (by norm_num) hlog
  let t : ℝ := (r:ℝ)*Real.log D/D
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hr0.le hl0) hD.le
  have ht_eq : (r:ℝ)*(2100*Real.log D/D) = 2100*t := by dsimp [t]; ring
  have hbound : p ≤ 5000*t := by
    by_cases hrD : (r:ℝ) ≤ D
    · by_cases hpD : 1/D ≤ p
      · have hs := hbudget.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (massBudget_le_seven hD hlog hm hmupper hr0 hrD hpD)
            (by norm_num)) hD.le)
        by_cases he : (r:ℝ)*(2100*Real.log D/D) ≤ p
        · have hq := (hexcess he).trans (mul_le_mul_of_nonneg_left hs (by positivity))
          have hc : (36*(r:ℝ)+2) * (2*(7*p*Real.log D)/D) ≤ 532*t*p := by
            have hcoef : 14*(36*(r:ℝ)+2) ≤ 532*(r:ℝ) := by linarith
            have hv : 0 ≤ p*Real.log D/D := div_nonneg (mul_nonneg hp0 hl0) hD.le
            have hh := mul_le_mul_of_nonneg_right hcoef hv
            dsimp [t]
            convert hh using 1 <;> first | ring | rfl
          have hq' := hq.trans hc
          rw [ht_eq] at hq'
          have h4732 : p ≤ 4732*t := by
            by_contra h
            have hpos : 0 < p := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 4732*t) (lt_of_not_ge h)
            have hprod := mul_pos hpos (sub_pos.mpr (lt_of_not_ge h))
            nlinarith [sq_nonneg (2100*t)]
          linarith
        · rw [ht_eq] at he
          linarith [le_of_not_ge he]
      · have hc : 1/D ≤ 5000*t := by
          apply (div_le_iff₀ hD).mpr
          have hmul : 1 ≤ (r:ℝ)*Real.log D := one_le_mul_of_one_le_of_one_le hr1 hlog
          dsimp [t]
          rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hD)]
          nlinarith
        exact (le_of_not_ge hpD).trans hc
    · have hrt : 1 ≤ t := by
        apply (le_div_iff₀ hD).mpr
        have hmul := mul_le_mul_of_nonneg_left hlog hr0.le
        simp only [mul_one, one_mul] at hmul ⊢
        exact (le_of_not_ge hrD).trans hmul
      linarith
  apply le_min hp1
  change p ≤ 5000*(r:ℝ)*Real.log D/D
  convert hbound using 1
  dsimp [t]
  ring
theorem occupancy_from_reduction_estimates {r : ℕ} {D m p pf ε : ℝ}
    (τ w : Fin r → ℝ) (hr : 1 ≤ r) (hD : 0 < D) (hlog : 1 ≤ Real.log D)
    (hm : 0 < m) (hmupper : m ≤ D^4) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hε : 0 ≤ ε) (hpf : 0 ≤ pf)
    (hfinal : pf^2 = 2*ε) (hmass : p = pf + ∑ i, τ i)
    (hloss : ∀ i, τ i ≤ 2100*Real.log D/D + 6*Real.sqrt (w i))
    (hbudget : ε + ∑ i, w i ≤ 2 * massBudget (m*(r:ℝ)) p / D) :
    p ≤ occupancyCap r D := by
  apply occupancy_cap_from_squared_budget hr hD hlog hm hmupper hp0 hp1 hbudget
  intro he
  simpa only [Fintype.card_fin] using
    occupancy_excess_squared τ w hw hε hpf hfinal hmass hloss (by simpa using he)
end
end MISLocal
end
section
namespace MISLocal
noncomputable section
def listEll (k : ℕ) : ℕ := ⌈100*Real.log ((k:ℝ)+1)⌉₊
def listMiddle (k : ℕ) : ℕ := 1000*listEll k
def listCapacity (D k : ℕ) : ℕ := D*listMiddle k
theorem log_add_one_le {k : ℝ} (hk : 1 ≤ k) : Real.log (k+1) ≤ Real.log k+1 := by
  have hkp : 0 < k := by linarith
  have h := Real.log_le_log (show 0 < k+1 by linarith) (show k+1 ≤ 2*k by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hkp)] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith
theorem listEll_bounds {D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hlower : D ≤ Real.log (k:ℝ)) (hupper : Real.log (k:ℝ) ≤ D^2) :
    100*Real.log (k:ℝ) ≤ (listEll k : ℝ) ∧ (listEll k : ℝ) ≤ 100*D^2+101 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hlo := Real.log_le_log hkp (show (k:ℝ) ≤ k+1 by linarith)
  have hceil := Nat.le_ceil (100*Real.log ((k:ℝ)+1))
  have hx : 0 ≤ 100*Real.log ((k:ℝ)+1) := by linarith
  have hceil' := Nat.ceil_lt_add_one hx
  have hlog := log_add_one_le hk'
  change _ ≤ (listEll k : ℝ) at hceil
  change (listEll k : ℝ) < _ at hceil'
  constructor <;> linarith
theorem explicit_list_parameters {D k : ℕ} (hD : 1048576 ≤ D) (hk : 1 ≤ k)
    (hlower : (D:ℝ) ≤ Real.log (k:ℝ)) (hupper : Real.log (k:ℝ) ≤ (D:ℝ)^2) :
    0 < listEll k ∧ 0 < listMiddle k ∧ 0 < listCapacity D k ∧
      32*listEll k ≤ listMiddle k ∧
      (listCapacity D k : ℝ) ≤ (D:ℝ)^4 ∧
      (listMiddle k : ℝ)/(listCapacity D k : ℝ) = 1/(D:ℝ) ∧
      1 ≤ Real.log (D:ℝ) := by
  have hDr : (1048576:ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0:ℝ) < D := by linarith
  obtain ⟨hell,hell'⟩ := listEll_bounds hk (show (1:ℝ) ≤ D by linarith) hlower hupper
  have hellp : 0 < listEll k := by
    have h : (0:ℝ) < listEll k := by linarith
    exact_mod_cast h
  have hMp : 0 < listMiddle k := Nat.mul_pos (by decide) hellp
  have hDn : 0 < D := by omega
  have hmp : 0 < listCapacity D k := Nat.mul_pos hDn hMp
  have hMu : (listMiddle k : ℝ) ≤ (D:ℝ)^3 := by
    have hm : (listMiddle k : ℝ) ≤ 100000*(D:ℝ)^2+101000 := by
      dsimp [listMiddle]
      push_cast
      linarith
    have hc := mul_le_mul_of_nonneg_right hDr (sq_nonneg (D:ℝ))
    nlinarith [sq_nonneg ((D:ℝ)-1)]
  refine ⟨hellp,hMp,hmp,by dsimp [listMiddle]; omega,?_,?_,?_⟩
  · change ((D*listMiddle k : ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ (D:ℝ)*(D:ℝ)^3 := mul_le_mul_of_nonneg_left hMu hDp.le
      _ = _ := by ring
  · have hMne : (listMiddle k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hMp)
    simp only [listCapacity, Nat.cast_mul]
    field_simp
    try ring
  · have he := Real.abs_exp_sub_one_le (x := (1:ℝ)) (by norm_num)
    have h3 : Real.exp (1:ℝ) ≤ 3 := by
      have hh := (le_abs_self (Real.exp (1:ℝ)-1)).trans he
      norm_num at hh
      linarith
    have hl := Real.log_le_log (Real.exp_pos (1:ℝ)) (show Real.exp (1:ℝ) ≤ D by linarith)
    simpa using hl
theorem matrix_numeric_bound {D k : ℝ} {ell : ℕ} (hD : 12 ≤ D) (hk : 0 < k)
    (hlower : D ≤ Real.log k) (hell : 100*Real.log k ≤ (ell:ℝ)) :
    k^(2*ell)*Real.exp (-(ell:ℝ)^2/16) ≤ 1/D^2 := by
  have hDp : 0 < D := by linarith
  have hl0 : 0 ≤ Real.log k := by linarith
  have he0 : (0:ℝ) ≤ ell := Nat.cast_nonneg _
  have h64 : 64*Real.log k ≤ (ell:ℝ) := by linarith
  have hprod := mul_le_mul_of_nonneg_left h64 he0
  have hlogD := Real.log_le_sub_one_of_pos hDp
  have hellsq : 64*Real.log D ≤ (ell:ℝ)^2 := by
    nlinarith [sq_nonneg ((ell:ℝ)-1)]
  calc
    _ = Real.exp ((2*(ell:ℝ))*Real.log k-(ell:ℝ)^2/16) := by
      rw [Real.exp_sub, show Real.exp ((2*(ell:ℝ))*Real.log k) = k^(2*ell) by
        norm_cast; rw [Real.exp_nat_mul, Real.exp_log hk]]
      rw [show -(ell:ℝ)^2/16 = -((ell:ℝ)^2/16) by ring, Real.exp_neg]
      ring
    _ ≤ Real.exp (-(ell:ℝ)^2/32) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ Real.exp (-(2:ℝ)*Real.log D) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := exp_neg_nat_log hDp 2
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem finite_occupancy_of_parameters {I V E A : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {T : I → Type} [∀ i, Fintype (T i)] {d n : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d (n+1))
    (U : V → (∀ i, T i) → Option A)
    (hlocal : ∀ v, ReadsOnly (U v) (g.readers v))
    (hhom : ViewHomogeneous (pi P) U g.vertexObservation g.sharedObservation g.left g.right)
    (e₀ : E) (matrix : (∀ i, T i) → A × A → Bool)
    (decode : ℕ → (∀ i, Option (T i)) → A × A → Bool)
    (hdecode : ∀ j, j ≤ n+1 → ∀ ω, decode j (g.sharedObservation j e₀ ω) = matrix ω)
    (hmatrix : (pi P).map matrix = fairBits (A × A))
    (hzero : (pi P).prob (fun ω => selectedConflict (fun G a b => G (a,b)=true)
      (matrix ω,U (g.left e₀) ω,U (g.right e₀) ω)) = 0)
    (ell M m : ℕ) (hD : 12 ≤ (d:ℝ)+1) (hlog : 1 ≤ Real.log ((d:ℝ)+1))
    (hell : 0 < ell) (hM : 0 < M) (hm : 0 < m) (hellM : 32*ell ≤ M)
    (hsize : (M:ℝ)*((d:ℝ)+1) ≤ ((d:ℝ)+1)^4)
    (hratio : (M:ℝ)/m = 1/((d:ℝ)+1)) (hmupper : (m:ℝ) ≤ ((d:ℝ)+1)^4)
    (hexception : (Fintype.card A:ℝ)^(2*ell)*Real.exp (-(ell:ℝ)^2/16) ≤ 1/((d:ℝ)+1)^2) :
    (pi P).prob (fun ω => U (g.left e₀) ω ≠ none) ≤ occupancyCap (n+1) ((d:ℝ)+1) := by
  let μ := pi P
  let W := g.vertexObservation (T := T)
  let F := g.sharedObservation (T := T)
  let Y := fun v j => W (j+1) v
  let S := fun j v => μ.survivor (U v) (Y v) m j
  let H := fun j v => μ.firstDeleted (U v) (Y v) m j
  let p := μ.prob (fun ω => U (g.left e₀) ω ≠ none)
  let pf := μ.prob (fun ω => S (n+1) (g.left e₀) ω ≠ none)
  let τ := fun j : Fin (n+1) => μ.prob (fun ω => H j.val (g.left e₀) ω ≠ none)
  let conflict := fun (j : ℕ) (Z : V → (∀ i, T i) → Option A) => μ.kernelConflict
    (fun ω => (μ.given (W j (g.left e₀)) (W j (g.left e₀) ω)).map (Z (g.left e₀)))
    (fun ω => (μ.given (W j (g.right e₀)) (W j (g.right e₀) ω)).map (Z (g.right e₀))) matrix
  let w := fun j => conflict j (H j)
  let ε := conflict (n+1) (S (n+1))
  have hDp : 0 < (d:ℝ)+1 := by positivity
  have hmreal : (0:ℝ) < m := by exact_mod_cast hm
  have hmone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hSloc (j : ℕ) (hj : j ≤ n+1) (v : V) : ReadsOnly (S j v) (g.readers v) :=
    μ.survivor_readsOnly (U v) (Y v) m j (g.readers v) (hlocal v)
      (fun i hi => observeInputs_readsOnly _ _ (g.vertex_readers (i+1) v (by omega)))
  have hHloc (j : ℕ) (hj : j < n+1) (v : V) : ReadsOnly (H j v) (g.readers v) :=
    μ.firstDeleted_readsOnly (U v) (Y v) m j (g.readers v) (hlocal v)
      (fun i hi => observeInputs_readsOnly _ _ (g.vertex_readers (i+1) v (by omega)))
  have hShom (j : ℕ) : ViewHomogeneous μ (S j) W F g.left g.right := hhom.survivor m j
  have hHhom (j : ℕ) : ViewHomogeneous μ (H j) W F g.left g.right := hhom.firstDeleted m j
  have hHzero (j : ℕ) : μ.prob (fun ω => selectedConflict (fun G a b => G (a,b)=true)
      (matrix ω,H j (g.left e₀) ω,H j (g.right e₀) ω)) = 0 :=
    μ.zero_conflict_of_restrictions _ _ _ _ matrix _
      (μ.firstDeleted_some_original (U (g.left e₀)) (Y (g.left e₀)) m j)
      (μ.firstDeleted_some_original (U (g.right e₀)) (Y (g.right e₀)) m j) hzero
  have hbad : μ.prob (fun ω => exceptionalMatrix ell (matrix ω)) ≤ 1/((d:ℝ)+1)^2 := by
    rw [← μ.prob_map matrix (exceptionalMatrix ell), hmatrix]
    exact (exceptional_matrix_probability ell).trans hexception
  have hloss (j : Fin (n+1)) : τ j ≤ 2100*Real.log ((d:ℝ)+1)/((d:ℝ)+1)+6*Real.sqrt (w j.val) := by
    have hjs : j.val+1 ≤ n+1 := Nat.succ_le_of_lt j.isLt
    have h := geometric_truncation P g (H j.val) (hHhom j.val) j.val j.isLt e₀ ell M m
      hD hlog hell hM hm hellM hsize hratio
      (fun v b hb a => μ.deleted_given_atom_le (S j.val v) (W (j.val+1) v) hm b hb a)
      (decode (j.val+1)) (by simpa only [hdecode (j.val+1) hjs] using hbad) (le_refl _)
    simpa only [hdecode (j.val+1) hjs] using h
  have hw0 : w 0 = 0 := by
    have h := initial_projection_conflict P g (H 0) (hHloc 0 (by omega)) e₀ (decode 0)
    have hd := hdecode 0 (by omega)
    have hz : μ.prob (fun ω => selectedConflict (fun b a a' => decode 0 b (a,a')=true)
        (F 0 e₀ ω,H 0 (g.left e₀) ω,H 0 (g.right e₀) ω)) = 0 := by
      change μ.prob (fun ω => selectedConflict (fun G a b => G (a,b)=true)
        (decode 0 (F 0 e₀ ω),H 0 (g.left e₀) ω,H 0 (g.right e₀) ω)) = 0
      simpa only [F, hd] using hHzero 0
    have he : w 0 = μ.prob (fun ω => selectedConflict (fun b a a' => decode 0 b (a,a')=true)
        (F 0 e₀ ω,H 0 (g.left e₀) ω,H 0 (g.right e₀) ω)) := by
      simpa only [hd] using h
    exact he.trans hz
  have hfair (a b : A) : μ.prob (fun ω => matrix ω (a,b)=true) = 1/2 := by
    rw [← μ.prob_map matrix (fun G => G (a,b)=true), hmatrix]
    exact fairBits_coordinate (a,b)
  have hfinal : pf^2 = 2*ε := by
    have hg (v : V) (ω : ∀ i, T i) : μ.given (W (n+1) v) (W (n+1) v ω) = μ := by
      change μ.given (observeInputs (g.vertex (n+1) v)) _ = μ
      rw [g.empty_last, given_empty_observation]
    have hdist := (hShom (n+1)).output_distribution e₀ (g.right e₀) (g.endpoint_cover _)
    have he : ε = pf*pf*(1/2) := by
      dsimp [ε, conflict]
      simp only [hg]
      rw [hdist, kernelConflict_constant μ _ _ matrix hfair, prob_map]
    rw [he]
    ring
  let J : Option (Fin n) → ℕ := fun i => match i with | none => n+1 | some i => i.val+1
  let B := fun i v => μ.budgetPart (U v) (Y v) m n i
  let bmass := fun i => μ.prob (fun ω => B i (g.left e₀) ω ≠ none)
  let bw := fun i => conflict (J i) (B i)
  have hBlocal (i : Option (Fin n)) (v : V) : ReadsOnly (B i v) (g.readers v) := by
    cases i with
    | none => exact hSloc (n+1) (le_refl _) v
    | some i => exact hHloc (i.val+1) (by omega) v
  have hBhom (i : Option (Fin n)) : ViewHomogeneous μ (B i) W F g.left g.right := by
    cases i with
    | none => exact hShom (n+1)
    | some i => exact hHhom (i.val+1)
  have hbudget_each (i : Option (Fin n)) : bw i ≤ 2*massBudget (m:ℝ) (bmass i)/((d:ℝ)+1) := by
    let prev : ℕ := match i with | none => n | some i => i.val
    let L := fun b => ((μ.given (W (J i) (g.left e₀)) b).map (S prev (g.left e₀))).outputList m
    have hJ : J i ≤ n+1 := by cases i with | none => rfl | some i => dsimp [J]; omega
    have hsupport (b) (hb : 0 < (μ.map (W (J i) (g.left e₀))).weight b) (a : A) (ha : a ∉ L b) :
        ((μ.given (W (J i) (g.left e₀)) b).map (B i (g.left e₀))).weight (some a) = 0 := by
      cases i with
      | none => exact μ.survivor_short_support (U (g.left e₀)) (Y (g.left e₀)) m n b hb a ha
      | some i => exact μ.firstDeleted_short_support (U (g.left e₀)) (Y (g.left e₀)) m i.val b hb a ha
    have hz := μ.budgetPart_zero_conflict (U (g.left e₀)) (U (g.right e₀))
      (Y (g.left e₀)) (Y (g.right e₀)) m n matrix (fun G a b => G (a,b)=true) hzero i
    have hz' : μ.prob (fun ω => selectedConflict (fun b a a' => decode (J i) b (a,a')=true)
        (F (J i) e₀ ω,B i (g.left e₀) ω,B i (g.right e₀) ω)) = 0 := by
      change μ.prob (fun ω => selectedConflict (fun G a b => G (a,b)=true)
        (decode (J i) (F (J i) e₀ ω),B i (g.left e₀) ω,B i (g.right e₀) ω)) = 0
      simpa only [F, hdecode (J i) hJ] using hz
    have h := geometric_projection_budget P g (B i) (hBlocal i) (hBhom i) (J i) hJ e₀ L hmreal
      (fun b => by exact_mod_cast bestList_card _ m) hsupport (decode (J i)) hz'
    simpa only [hdecode _ hJ] using h
  have hbtotal := joint_conflict_budget bmass bw hDp hmone (fun i => μ.prob_nonneg _)
    (μ.prob_le_one (fun ω => U (g.left e₀) ω ≠ none))
    (μ.budgetPart_mass_le (U (g.left e₀)) (Y (g.left e₀)) m n) hbudget_each
  have hbudget : ε + (∑ j : Fin (n+1), w j.val) ≤
      2*massBudget ((m:ℝ)*(n+1:ℕ)) p/((d:ℝ)+1) := by
    have he : (∑ j : Fin (n+1), w j.val) = ∑ i : Fin n, w (i.val+1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, hw0, zero_add, Fin.val_succ]
    rw [he]
    simpa only [Fintype.sum_option, Fintype.card_option, Fintype.card_fin, bw, B, J, budgetPart,
      S, H, ε, w, p, bmass] using hbtotal
  have hmass : p = pf + ∑ j, τ j := by
    have h := μ.ancestor_mass_partition (U (g.left e₀)) (Y (g.left e₀)) m (n+1)
    simpa only [τ, H, ← Fin.sum_univ_eq_sum_range
      (fun j => μ.prob (fun ω => μ.firstDeleted (U (g.left e₀)) (Y (g.left e₀)) m j ω ≠ none)) (n+1)] using h.symm
  exact occupancy_from_reduction_estimates τ (fun j => w j.val) (by omega) hDp hlog hmreal hmupper
    (μ.prob_nonneg _) (μ.prob_le_one _) (fun j => μ.kernelConflict_nonneg _ _ _)
    (μ.kernelConflict_nonneg _ _ _) (μ.prob_nonneg _) hfinal hmass hloss hbudget
theorem finite_occupancy {I V E : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {T : I → Type} [∀ i, Fintype (T i)] {d n k : ℕ}
    (P : ∀ i, FiniteProb (T i)) (g : ProductInputGeometry I V E d (n+1))
    (U : V → (∀ i, T i) → Option (Fin k))
    (hlocal : ∀ v, ReadsOnly (U v) (g.readers v))
    (hhom : ViewHomogeneous (pi P) U g.vertexObservation g.sharedObservation g.left g.right)
    (e₀ : E) (matrix : (∀ i, T i) → Fin k × Fin k → Bool)
    (decode : ℕ → (∀ i, Option (T i)) → Fin k × Fin k → Bool)
    (hdecode : ∀ j, j ≤ n+1 → ∀ ω, decode j (g.sharedObservation j e₀ ω) = matrix ω)
    (hmatrix : (pi P).map matrix = fairBits (Fin k × Fin k))
    (hzero : (pi P).prob (fun ω => selectedConflict (fun G a b => G (a,b)=true)
      (matrix ω,U (g.left e₀) ω,U (g.right e₀) ω)) = 0)
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (pi P).prob (fun ω => U (g.left e₀) ω ≠ none) ≤ occupancyCap (n+1) ((d+1:ℕ):ℝ) := by
  obtain ⟨hell,hM,hm,hellM,hcap,hratio,hlog⟩ := explicit_list_parameters hD hk hlower hupper
  have hD12 : (12:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast (show 12 ≤ d+1 by omega)
  have hsize : (listMiddle k:ℝ)*((d+1:ℕ):ℝ) ≤ ((d+1:ℕ):ℝ)^4 := by
    simpa only [listCapacity, Nat.cast_mul, mul_comm] using hcap
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have helllower := (listEll_bounds hk (show (1:ℝ) ≤ ((d+1:ℕ):ℝ) by linarith) hlower hupper).1
  have hx := matrix_numeric_bound hD12 hkpos hlower helllower
  have h := finite_occupancy_of_parameters P g U hlocal hhom e₀ matrix decode hdecode hmatrix hzero
    (listEll k) (listMiddle k) (listCapacity (d+1) k)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hD12)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hlog)
    hell hM hm hellM
    (by simpa only [Nat.cast_add, Nat.cast_one] using hsize)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hratio)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hcap)
    (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hx)
  simpa only [Nat.cast_add, Nat.cast_one] using h
end FiniteProb
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} (G : SimpleGraph V)
def expand (K : Set V) : Set V := {v | v ∈ K ∨ ∃ w ∈ K, G.Adj v w}
theorem subset_expand (K : Set V) : K ⊆ expand G K := fun _ hv => Or.inl hv
theorem expand_mono {K L : Set V} (h : K ⊆ L) : expand G K ⊆ expand G L := by
  rintro v (hv | ⟨w,hw,hvw⟩)
  · exact Or.inl (h hv)
  · exact Or.inr ⟨w,h hw,hvw⟩
def edgeRegion (e : G.edgeSet) : ℕ → Set V
  | 0 => {v | v ∈ e.val}
  | t+1 => expand G (edgeRegion e t)
theorem edgeRegion_step (e : G.edgeSet) (t : ℕ) :
    edgeRegion G e t ⊆ edgeRegion G e (t+1) := subset_expand G _
theorem edgeRegion_mono (e : G.edgeSet) {s t : ℕ} (h : s ≤ t) :
    edgeRegion G e s ⊆ edgeRegion G e t := by
  induction h with
  | refl => exact Set.Subset.refl _
  | @step t h ih => exact ih.trans (edgeRegion_step G e t)
theorem endpoint_mem_region (e : G.edgeSet) (t : ℕ) {v : V} (hv : v ∈ e.val) :
    v ∈ edgeRegion G e t := edgeRegion_mono G e (Nat.zero_le t) hv
theorem expand_connected (K : Set V) (hK : (G.induce K).Connected) :
    (G.induce (expand G K)).Connected := by
  obtain ⟨root⟩ := hK.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨root.val,Or.inl root.property⟩,?_⟩
  rintro ⟨v,hv⟩
  let f := (G.induceHomOfLE (subset_expand G K)).toHom
  rcases hv with hv | ⟨w,hw,hvw⟩
  · exact (hK root ⟨v,hv⟩).map f
  · exact ((hK root ⟨w,hw⟩).map f).trans
      (SimpleGraph.Adj.reachable (G := G.induce (expand G K))
        (u := ⟨w,Or.inl hw⟩) (v := ⟨v,Or.inr ⟨w,hw,hvw⟩⟩) hvw.symm)
theorem edgeRegion_connected (e : G.edgeSet) (t : ℕ) :
    (G.induce (edgeRegion G e t)).Connected := by
  induction t with
  | zero =>
    have he : edgeRegion G e 0 = {edgeLeft G e,edgeRight G e} := by
      ext v
      simp only [edgeRegion, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← edge_endpoints G e, Sym2.mem_iff]
    rw [he]
    apply SimpleGraph.induce_pair_connected_of_adj
    have hp := e.property
    rw [← edge_endpoints G e] at hp
    exact hp
  | succ t ih => exact expand_connected G _ ih
theorem acyclic_of_embedding {W : Type*} {H : SimpleGraph W}
    (f : H ↪g G) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  exact hG (p.map f.toHom) (hp.map f.injective)
theorem induced_region_tree (e : G.edgeSet) {s t : ℕ} (hst : s ≤ t)
    (ht : (G.induce (edgeRegion G e t)).IsTree) :
    (G.induce (edgeRegion G e s)).IsTree :=
  ⟨edgeRegion_connected G e s,
    acyclic_of_embedding _ (G.induceHomOfLE (edgeRegion_mono G e hst)) ht.IsAcyclic⟩
theorem connected_inside {K W : Set V} (hKW : K ⊆ W)
    (hK : (G.induce K).Connected) :
    ((G.induce W).induce {v | v.val ∈ K}).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨root⟩ := hK.nonempty
  let f : G.induce K →g (G.induce W).induce {v | v.val ∈ K} :=
    ⟨fun v => ⟨⟨v.val,hKW v.property⟩,v.property⟩,fun h => h⟩
  refine ⟨f root,?_⟩
  intro v
  exact (hK root ⟨v.val.val,v.property⟩).map f
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem outer_layer_independent (ht : G.IsTree) (K : Set V)
    (hK : (G.induce K).Connected) {v w : V}
    (hv : v ∈ expand G K) (hw : w ∈ expand G K)
    (hvn : v ∉ K) (hwn : w ∉ K) : ¬ G.Adj v w := by
  obtain ⟨root⟩ := hK.nonempty
  obtain ⟨a,ha,hva⟩ := hv.resolve_left hvn
  obtain ⟨b,hb,hwb⟩ := hw.resolve_left hwn
  obtain ⟨hvr,hvp⟩ := parent_of_edge_into_connected_set ht root.val K hK root.property hvn ha hva
  obtain ⟨hwr,hwp⟩ := parent_of_edge_into_connected_set ht root.val K hK root.property hwn hb hwb
  intro hvw
  rcases edge_has_parent_endpoint ht root.val v w hvw with ⟨_,hp⟩ | ⟨_,hp⟩
  · have he : s(v,a) = s(v,w) := hvp.symm.trans hp
    have ham : a ∈ s(v,w) := he ▸ Sym2.mem_mk_right v a
    rcases Sym2.mem_iff.mp ham with heq | heq
    · exact hvn (heq ▸ ha)
    · exact hwn (heq ▸ ha)
  · have he : s(w,b) = s(v,w) := hwp.symm.trans hp
    have hbm : b ∈ s(v,w) := he ▸ Sym2.mem_mk_right w b
    rcases Sym2.mem_iff.mp hbm with heq | heq
    · exact hvn (heq ▸ hb)
    · exact hwn (heq ▸ hb)
theorem unique_neighbor_into_connected_set (ht : G.IsTree) (K : Set V)
    (hK : (G.induce K).Connected) {v w z : V}
    (hv : v ∉ K) (hw : w ∈ K) (hz : z ∈ K)
    (hvw : G.Adj v w) (hvz : G.Adj v z) : w = z := by
  obtain ⟨root⟩ := hK.nonempty
  obtain ⟨_,hp⟩ := parent_of_edge_into_connected_set ht root.val K hK root.property hv hw hvw
  obtain ⟨_,hq⟩ := parent_of_edge_into_connected_set ht root.val K hK root.property hv hz hvz
  have he : s(v,w) = s(v,z) := hp.symm.trans hq
  have hm : w ∈ s(v,z) := he ▸ Sym2.mem_mk_right v w
  rcases Sym2.mem_iff.mp hm with h | h
  · exact False.elim (hv (h ▸ hw))
  · exact h
theorem adjacent_region_step (e : G.edgeSet) (t : ℕ)
    (ht : (G.induce (edgeRegion G e (t+1))).IsTree) {v w : V}
    (hv : v ∈ edgeRegion G e (t+1)) (hw : w ∈ edgeRegion G e (t+1))
    (hvw : G.Adj v w) : v ∈ edgeRegion G e t ∨ w ∈ edgeRegion G e t := by
  by_contra hn
  obtain ⟨hvn,hwn⟩ := not_or.mp hn
  let W := edgeRegion G e (t+1)
  let K : Set W := {x | x.val ∈ edgeRegion G e t}
  have hc : ((G.induce W).induce K).Connected :=
    connected_inside G (edgeRegion_step G e t) (edgeRegion_connected G e t)
  have hexp (x : V) (hx : x ∈ W) : (⟨x,hx⟩ : W) ∈ expand (G.induce W) K := by
    rcases hx with hx | ⟨y,hy,hxy⟩
    · exact Or.inl hx
    · exact Or.inr ⟨⟨y,edgeRegion_step G e t hy⟩,hy,hxy⟩
  exact outer_layer_independent (G.induce W) ht K hc (hexp v hv) (hexp w hw) hvn hwn hvw
theorem unique_neighbor_in_region (e : G.edgeSet) (t : ℕ)
    (ht : (G.induce (edgeRegion G e (t+1))).IsTree) {v w z : V}
    (hv : v ∉ edgeRegion G e t) (hw : w ∈ edgeRegion G e t)
    (hz : z ∈ edgeRegion G e t) (hvw : G.Adj v w) (hvz : G.Adj v z) : w = z := by
  have hvW : v ∈ edgeRegion G e (t+1) := Or.inr ⟨w,hw,hvw⟩
  have hc := connected_inside G (edgeRegion_step G e t) (edgeRegion_connected G e t)
  have he := unique_neighbor_into_connected_set (G.induce (edgeRegion G e (t+1))) ht
    {x | x.val ∈ edgeRegion G e t} hc (v := ⟨v,hvW⟩)
    (w := ⟨w,edgeRegion_step G e t hw⟩) (z := ⟨z,edgeRegion_step G e t hz⟩)
    hv hw hz hvw hvz
  exact congrArg Subtype.val he
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]
def seen : ℕ → V → Finset G.edgeSet
  | 0, _ => ∅
  | t+1, v => Finset.univ.filter (fun e => v ∈ edgeRegion G e t)
omit [DecidableEq V] in
@[simp] theorem mem_seen_succ (s : ℕ) (v : V) (e : G.edgeSet) :
    e ∈ seen G (s+1) v ↔ v ∈ edgeRegion G e s := by simp [seen]
theorem seen_mono {s t : ℕ} (hst : s ≤ t) (v : V) : seen G s v ⊆ seen G t v := by
  cases s with
  | zero => exact Finset.empty_subset _
  | succ s =>
    cases t with
    | zero => omega
    | succ t =>
      intro e he
      exact (mem_seen_succ G t v e).mpr
        (edgeRegion_mono G e (by omega) ((mem_seen_succ G s v e).mp he))
def sharedEdges (s : ℕ) (e : G.edgeSet) : Finset G.edgeSet :=
  insert e (seen G s (edgeLeft G e) ∪ seen G s (edgeRight G e))
@[simp] theorem mem_sharedEdges (s : ℕ) (e i : G.edgeSet) :
    i ∈ sharedEdges G s e ↔ i = e ∨ i ∈ seen G s (edgeLeft G e) ∨
      i ∈ seen G s (edgeRight G e) := by simp [sharedEdges]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem endpoint_adj (e : G.edgeSet) : G.Adj (edgeLeft G e) (edgeRight G e) := by
  have h := e.property
  rw [← edge_endpoints G e] at h
  exact h
theorem seen_into_shared (s : ℕ) (v : V) (e : G.edgeSet)
    (hv : edgeIncident (edgeLeft G) (edgeRight G) v e) :
    seen G s v ⊆ sharedEdges G s e := by
  intro i hi
  rcases hv with hv | hv
  · exact (mem_sharedEdges G s e i).mpr (Or.inr (Or.inl (hv ▸ hi)))
  · exact (mem_sharedEdges G s e i).mpr (Or.inr (Or.inr (hv ▸ hi)))
omit [DecidableEq V] in
theorem seen_neighbor {s : ℕ} {v w : V} (hvw : G.Adj v w) :
    seen G s w ⊆ seen G (s+1) v := by
  cases s with
  | zero => exact Finset.empty_subset _
  | succ s =>
    intro i hi
    exact (mem_seen_succ G (s+1) v i).mpr
      (Or.inr ⟨w,(mem_seen_succ G s w i).mp hi,hvw⟩)
theorem shared_inside_seen (s : ℕ) (v : V) (e : G.edgeSet)
    (hv : edgeIncident (edgeLeft G) (edgeRight G) v e) :
    sharedEdges G s e ⊆ seen G (s+1) v := by
  intro i hi
  rcases (mem_sharedEdges G s e i).mp hi with he | hl | hr
  · subst i
    exact (mem_seen_succ G s v e).mpr
      (endpoint_mem_region G e s ((incident_iff_mem G v e).mp hv))
  · rcases hv with hv | hv
    · exact seen_mono G (Nat.le_succ s) v (hv ▸ hl)
    · exact seen_neighbor G (hv ▸ (endpoint_adj G e).symm) hl
  · rcases hv with hv | hv
    · exact seen_neighbor G (hv ▸ endpoint_adj G e) hr
    · exact seen_mono G (Nat.le_succ s) v (hv ▸ hr)
theorem seen_endpoint_overlap (s : ℕ) (e : G.edgeSet)
    (ht : ∀ i : G.edgeSet, (G.induce (edgeRegion G i s)).IsTree) :
    seen G (s+1) (edgeLeft G e) ∩ seen G (s+1) (edgeRight G e) ⊆ sharedEdges G s e := by
  intro i hi
  obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hi
  have hl' := (mem_seen_succ G s _ i).mp hl
  have hr' := (mem_seen_succ G s _ i).mp hr
  cases s with
  | zero =>
    have he := edge_eq_of_incident G (endpoint_adj G e).ne i
      ((incident_iff_mem G _ i).mpr hl') ((incident_iff_mem G _ i).mpr hr')
    exact (mem_sharedEdges G 0 e i).mpr (Or.inl (Subtype.ext (he.trans (edge_endpoints G e))))
  | succ s =>
    rcases adjacent_region_step G i s (ht i) hl' hr' (endpoint_adj G e) with hl | hr
    · exact (mem_sharedEdges G (s+1) e i).mpr
        (Or.inr (Or.inl ((mem_seen_succ G s _ i).mpr hl)))
    · exact (mem_sharedEdges G (s+1) e i).mpr
        (Or.inr (Or.inr ((mem_seen_succ G s _ i).mpr hr)))
theorem shared_branch_overlap (s : ℕ) (v : V) (e f : G.edgeSet) (hef : e ≠ f)
    (hve : edgeIncident (edgeLeft G) (edgeRight G) v e)
    (hvf : edgeIncident (edgeLeft G) (edgeRight G) v f)
    (ht : ∀ i : G.edgeSet, (G.induce (edgeRegion G i s)).IsTree) :
    sharedEdges G s e ∩ sharedEdges G s f ⊆ seen G s v := by
  intro i hi
  obtain ⟨he,hf⟩ := Finset.mem_inter.mp hi
  cases s with
  | zero =>
    have heq : i = e := by simpa [sharedEdges, seen] using he
    have hfq : i = f := by simpa [sharedEdges, seen] using hf
    exact False.elim (hef (heq.symm.trans hfq))
  | succ s =>
    by_contra hn
    have hvn : v ∉ edgeRegion G i s := fun h => hn ((mem_seen_succ G s v i).mpr h)
    have enters (a : G.edgeSet) (hva : edgeIncident (edgeLeft G) (edgeRight G) v a)
        (ha : i ∈ sharedEdges G (s+1) a) :
        ∃ w, w ∈ edgeRegion G i s ∧ G.Adj v w ∧ a.val = s(v,w) := by
      rcases (mem_sharedEdges G (s+1) a i).mp ha with hia | hl | hr
      · subst a
        exact False.elim (hvn (endpoint_mem_region G i s ((incident_iff_mem G v i).mp hva)))
      · have hw := (mem_seen_succ G s _ i).mp hl
        have hne : v ≠ edgeLeft G a := fun h => hvn (h ▸ hw)
        have hae := edge_eq_of_incident G hne a hva (Or.inl rfl)
        exact ⟨edgeLeft G a,hw,by simpa only [hae, SimpleGraph.mem_edgeSet] using a.property,hae⟩
      · have hw := (mem_seen_succ G s _ i).mp hr
        have hne : v ≠ edgeRight G a := fun h => hvn (h ▸ hw)
        have hae := edge_eq_of_incident G hne a hva (Or.inr rfl)
        exact ⟨edgeRight G a,hw,by simpa only [hae, SimpleGraph.mem_edgeSet] using a.property,hae⟩
    obtain ⟨w,hw,hvw,heq⟩ := enters e hve he
    obtain ⟨z,hz,hvz,hfq⟩ := enters f hvf hf
    have hwz := unique_neighbor_in_region G i s (ht i) hvn hw hz hvw hvz
    exact hef (Subtype.ext (heq.trans (by rw [hwz, hfq])))
theorem incident_card_eq_degree (v : V) :
    (Finset.univ.filter (edgeIncident (edgeLeft G) (edgeRight G) v)).card = G.degree v := by
  let f : {e : G.edgeSet // edgeIncident (edgeLeft G) (edgeRight G) v e} ≃ G.incidenceSet v :=
    { toFun := fun e => ⟨e.val.val,e.val.property,(incident_iff_mem G v e.val).mp e.property⟩
      invFun := fun e => ⟨⟨e.val,e.property.1⟩,(incident_iff_mem G v _).mpr e.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr f, G.card_incidenceSet_eq_degree]
omit [DecidableEq V] in
theorem regular_edge_count (d : ℕ) (hreg : ∀ v, G.degree v = d+1) :
    2*Fintype.card G.edgeSet = (d+1)*Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul, G.edgeFinset_card] at h
  simpa only [Nat.mul_comm] using h.symm
def graphSourceCharge (d n s : ℕ) (hs : s ≤ n+1)
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree) :
    SourceCharge (edgeLeft G) (edgeRight G) (seen G (n+1)) (seen G s)
      (sharedEdges G s) d := by
  let root : ∀ i : G.edgeSet, {v // i ∈ seen G (n+1) v} := fun i =>
    ⟨edgeLeft G i,(mem_seen_succ G n _ i).mpr (endpoint_mem_region G i n
      ((incident_iff_mem G _ i).mp (Or.inl rfl)))⟩
  apply sourceChargeOfReaderTrees G (seen G (n+1)) (seen G s) (sharedEdges G s) d
    root (fun i => i)
  · intro i
    have hset : {v | i ∈ seen G (n+1) v} = edgeRegion G i n :=
      Set.ext (fun v => mem_seen_succ G n v i)
    rw [hset]
    exact induced_region_tree G i (Nat.le_succ n) (ht i)
  · intro i
    exact (incident_iff_mem G _ i).mp (Or.inl rfl)
  · intro v
    rw [incident_card_eq_degree G v, hreg v]
  · exact seen_mono G hs
  · intro i v hv
    cases s with
    | zero => exact False.elim (Finset.notMem_empty i hv)
    | succ s =>
      constructor
      · exact (mem_seen_succ G s _ i).mpr (endpoint_mem_region G i s
          ((incident_iff_mem G _ i).mp (Or.inl rfl)))
      · have hc := connected_inside G (edgeRegion_mono G i (show s ≤ n by omega))
          (edgeRegion_connected G i s)
        have hsets (t : ℕ) : {v | i ∈ seen G (t+1) v} = edgeRegion G i t :=
          Set.ext (fun v => mem_seen_succ G t v i)
        change ((G.induce {v | i ∈ seen G (n+1) v}).induce
          {w | w.val ∈ {v | i ∈ seen G (s+1) v}}).Connected
        rw [hsets n, hsets s]
        exact hc
  · intro i e hi
    rcases (mem_sharedEdges G s e i).mp hi with he | hl | hr
    · exact Or.inr (Or.inr he.symm)
    · exact Or.inl hl
    · exact Or.inr (Or.inl hr)
  · exact seen_into_shared G s
def graphInputGeometry (d n : ℕ) (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree) :
    ProductInputGeometry G.edgeSet V G.edgeSet d (n+1) where
  left := edgeLeft G
  right := edgeRight G
  noLoop := fun e => (endpoint_adj G e).ne.symm
  degree := fun v => (incident_card_eq_degree G v).trans (hreg v)
  edgeCount := regular_edge_count G d hreg
  readers := seen G (n+1)
  vertex := fun j => seen G (n+1-j)
  shared := fun j => sharedEdges G (n+1-j)
  vertex_readers := fun j v _ => seen_mono G (Nat.sub_le _ _) v
  nested := fun j v _ => seen_mono G (by omega) v
  empty_last := fun v => by simp [seen]
  contains := fun j v e _ => seen_into_shared G (n+1-j) v e
  shared_inside := by
    intro j v e hj hve
    have he : n+1-j = (n+1-(j+1))+1 := by omega
    rw [he]
    exact shared_inside_seen G _ v e hve
  endpoint_overlap := by
    intro j e hj
    have he : n+1-j = (n+1-(j+1))+1 := by omega
    rw [he]
    exact seen_endpoint_overlap G _ e (fun i => induced_region_tree G i (by omega) (ht i))
  branch_overlap := fun j v e f _ hef hve hvf => shared_branch_overlap G _ v e f hef hve hvf
    (fun i => induced_region_tree G i (Nat.sub_le _ _) (ht i))
  initial_reader_overlap := by
    intro e i hi
    exact seen_into_shared G (n+1) _ e (Or.inl rfl) (Finset.mem_inter.mp hi).1
  initial_shared_overlap := fun _ _ _ _ hi => (Finset.mem_inter.mp hi).1
  charge := fun j _ => graphSourceCharge G d n (n+1-j) (Nat.sub_le _ _) hreg ht
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
def ProductInputGeometry.withPrivate {I V E : Type*}
    [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d r : ℕ} (g : ProductInputGeometry I V E d r) :
    ProductInputGeometry (I ⊕ V) V E d r where
  left := g.left
  right := g.right
  noLoop := g.noLoop
  degree := g.degree
  edgeCount := g.edgeCount
  readers := privateReads g.readers
  vertex := fun j v => rawView (g.vertex j v)
  shared := fun j e => rawView (g.shared j e)
  vertex_readers := by
    intro j v hj
    exact (Finset.map_subset_map.mpr (g.vertex_readers j v hj)).trans Finset.subset_union_left
  nested := fun j v hj => Finset.map_subset_map.mpr (g.nested j v hj)
  empty_last := fun v => by simp [g.empty_last, rawView]
  contains := fun j v e hj hv => Finset.map_subset_map.mpr (g.contains j v e hj hv)
  shared_inside := fun j v e hj hv => Finset.map_subset_map.mpr (g.shared_inside j v e hj hv)
  endpoint_overlap := by
    intro j e hj i hi
    cases i with
    | inl i =>
      have h : i ∈ g.vertex j (g.left e) ∩ g.vertex j (g.right e) := by simpa [rawView] using hi
      simpa [rawView] using g.endpoint_overlap j e hj h
    | inr v => simp [rawView] at hi
  branch_overlap := by
    intro j v e f hj hef hve hvf i hi
    cases i with
    | inl i =>
      have h : i ∈ g.shared j e ∩ g.shared j f := by simpa [rawView] using hi
      simpa [rawView] using g.branch_overlap j v e f hj hef hve hvf h
    | inr v => simp [rawView] at hi
  initial_reader_overlap := by
    intro e i hi
    cases i with
    | inl i =>
      have h : i ∈ g.readers (g.left e) ∩ g.readers (g.right e) := by
        simpa [privateReads, rawView] using hi
      simpa [rawView] using g.initial_reader_overlap e h
    | inr v =>
      have h : v = g.left e ∧ v = g.right e := by simpa [privateReads, rawView] using hi
      exact False.elim (g.noLoop e (h.2.symm.trans h.1))
  initial_shared_overlap := by
    intro v e hv i hi
    cases i with
    | inl i =>
      have h : i ∈ g.readers v ∩ g.shared 0 e := by simpa [privateReads, rawView] using hi
      simpa [rawView] using g.initial_shared_overlap v e hv h
    | inr v => simp [privateReads, rawView] at hi
  charge := fun j hj => (g.charge j hj).withPrivate g.degree (g.contains j · · hj)
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem pi_map_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] (P : ∀ i, FiniteProb (T i)) (i : I) :
    (pi P).map (fun x => x i) = P i := by
  ext a
  change (pi P).expect (fun x => bit (x i = a)) = _
  rw [pi_expect_coordinate P i (fun b => bit (b=a))]
  simp [expect, bit]
end FiniteProb
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev matrixPrivateType (k : ℕ) (Q : V → Type) : G.edgeSet ⊕ V → Type :=
  Sum.elim (fun _ => Fin k × Fin k → Bool) Q
def matrixPrivateProbability (k : ℕ) {Q : V → Type} [∀ v, Fintype (Q v)]
    (R : ∀ v, FiniteProb (Q v)) :
    ∀ i, FiniteProb (matrixPrivateType G k Q i) :=
  FiniteProb.sumProb (fun _ => FiniteProb.fairBits (Fin k × Fin k)) R
theorem graph_occupancy {d n k : ℕ}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (n+1))).IsTree)
    {Q : V → Type} [∀ v, Fintype (Q v)] (R : ∀ v, FiniteProb (Q v))
    (U : V → (∀ i, matrixPrivateType G k Q i) → Option (Fin k))
    (hlocal : ∀ v, ReadsOnly (U v) (privateReads (seen G (n+1)) v))
    (hhom : ViewHomogeneous (FiniteProb.pi (matrixPrivateProbability G k R)) U
      (fun j v => observeInputs (rawView (V := V) (seen G (n+1-j) v)))
      (fun j e => observeInputs (rawView (V := V) (sharedEdges G (n+1-j) e)))
      (edgeLeft G) (edgeRight G))
    (e₀ : G.edgeSet)
    (hzero : (FiniteProb.pi (matrixPrivateProbability G k R)).prob (fun ω =>
      selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e₀),U (edgeLeft G e₀) ω,U (edgeRight G e₀) ω)) = 0)
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ k)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log (k:ℝ))
    (hupper : Real.log (k:ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (FiniteProb.pi (matrixPrivateProbability G k R)).prob
      (fun ω => U (edgeLeft G e₀) ω ≠ none) ≤ occupancyCap (n+1) ((d+1:ℕ):ℝ) := by
  let g := (graphInputGeometry G d n hreg ht).withPrivate
  let P := matrixPrivateProbability G k R
  let decode := fun (_ : ℕ) (y : ∀ i, Option (matrixPrivateType G k Q i)) =>
    (y (Sum.inl e₀)).getD (fun _ => false)
  have hd (j : ℕ) (_ : j ≤ n+1) (ω : ∀ i, matrixPrivateType G k Q i) :
      decode j (g.sharedObservation j e₀ ω) = ω (Sum.inl e₀) := by
    have he : e₀ ∈ sharedEdges G (n+1-j) e₀ := Finset.mem_insert_self _ _
    simp only [decode, g, ProductInputGeometry.sharedObservation,
      ProductInputGeometry.withPrivate, graphInputGeometry, observeInputs,
      rawView, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
      exists_eq_right, he, if_true, Option.getD_some]
    try rfl
  exact FiniteProb.finite_occupancy P g U hlocal hhom e₀ (fun ω => ω (Sum.inl e₀))
    decode hd (FiniteProb.pi_map_coordinate P (Sum.inl e₀)) hzero hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
namespace MISLocal
variable {V : Type*} (G : SimpleGraph V)
def repair (S : Set V) : Set V :=
  {v | v ∈ S ∧ ∀ w, G.Adj v w → w ∉ S}
theorem repair_subset (S : Set V) : repair G S ⊆ S :=
  fun _ h => h.1
theorem repair_independent (S : Set V) : G.IsIndepSet (repair G S) := by
  intro v hv w hw _ hAdj
  exact hv.2 w hAdj hw.1
theorem repair_of_independent {S : Set V} (hS : G.IsIndepSet S) :
    repair G S = S := by
  apply Set.Subset.antisymm (repair_subset G S)
  intro v hv
  exact ⟨hv, fun w hvw hw => hS hv hw hvw.ne hvw⟩
theorem repair_local {S S' : Set V} {v : V}
    (hv : v ∈ S ↔ v ∈ S')
    (hn : ∀ w, G.Adj v w → (w ∈ S ↔ w ∈ S')) :
    v ∈ repair G S ↔ v ∈ repair G S' := by
  constructor
  · rintro ⟨hs, hns⟩
    exact ⟨hv.mp hs, fun w hw hsw => hns w hw ((hn w hw).mpr hsw)⟩
  · rintro ⟨hs, hns⟩
    exact ⟨hv.mpr hs, fun w hw hsw => hns w hw ((hn w hw).mp hsw)⟩
def Occupies (C S : Set V) : Prop := ∃ v, v ∈ C ∧ v ∈ S
theorem occupies_repair_of_independent {C S : Set V} (hS : G.IsIndepSet S) :
    Occupies C (repair G S) ↔ Occupies C S := by
  rw [repair_of_independent G hS]
theorem clique_independent_at_most_one {C S : Set V}
    (hC : G.IsClique C) (hS : G.IsIndepSet S)
    {v w : V} (hvC : v ∈ C) (hvS : v ∈ S)
    (hwC : w ∈ C) (hwS : w ∈ S) : v = w := by
  by_contra hne
  exact hS hvS hwS hne (hC hvC hwC hne)
theorem maximal_independent_dominates {S : Set V}
    (hS : Maximal G.IsIndepSet S) {v : V} (hv : v ∉ S) :
    ∃ w, w ∈ S ∧ G.Adj v w := by
  classical
  by_contra h
  have hn : ∀ w ∈ S, ¬G.Adj v w := by
    simpa only [not_exists, not_and] using h
  have hi : G.IsIndepSet (insert v S) := by
    intro x hx y hy hxy hAdj
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact G.irrefl hAdj
      · exact hn y hy hAdj
    · rcases hy with rfl | hy
      · exact hn x hx hAdj.symm
      · exact hS.1 hx hy hxy hAdj
  have hsub : insert v S ⊆ S := hS.2 hi (Set.subset_insert v S)
  exact hv (hsub (Set.mem_insert v S))
def ExternallyDominatable (C : Set V) : Prop :=
  ∃ S : Set V, G.IsIndepSet S ∧ Disjoint C S ∧
    ∀ v ∈ C, ∃ w ∈ S, G.Adj v w
theorem maximal_occupies_of_not_externally_dominatable {C S : Set V}
    (hNo : ¬ExternallyDominatable G C)
    (hS : Maximal G.IsIndepSet S) : Occupies C S := by
  classical
  by_contra h
  have hd : Disjoint C S := Set.disjoint_left.mpr (by
    intro v hvC hvS
    exact h ⟨v, hvC, hvS⟩)
  apply hNo
  refine ⟨S, hS.1, hd, ?_⟩
  intro v hvC
  exact maximal_independent_dominates G hS
    (fun hvS => h ⟨v, hvC, hvS⟩)
theorem repair_occupancy_agrees {C S candidates : Set V}
    (hS : G.IsIndepSet S)
    (hlocal : ∀ v ∈ C, ∀ w, w = v ∨ G.Adj v w →
      (w ∈ candidates ↔ w ∈ S)) :
    Occupies C (repair G candidates) ↔ Occupies C S := by
  have heq : ∀ v ∈ C, v ∈ repair G candidates ↔ v ∈ S := by
    intro v hv
    rw [← repair_of_independent G hS]
    exact repair_local G (hlocal v hv v (Or.inl rfl))
      (fun w hw => hlocal v hv w (Or.inr hw))
  constructor
  · rintro ⟨v, hv, hs⟩
    exact ⟨v, hv, (heq v hv).mp hs⟩
  · rintro ⟨v, hv, hs⟩
    exact ⟨v, hv, (heq v hv).mpr hs⟩
end MISLocal
end
section
open scoped BigOperators
open scoped Classical
namespace MISLocal
noncomputable section
theorem exists_id_completion {n : ℕ} (U : Set (Fin n)) (f : Fin n → Fin n)
    (hinj : Set.InjOn f U) :
    ∃ e : Equiv.Perm (Fin n), ∀ v ∈ U, e v = f v := by
  classical
  let i : U ↪ Fin n := ⟨fun x => f x, fun x y h =>
    Subtype.ext (hinj x.property y.property h)⟩
  let e : U ≃ Set.range i := Equiv.ofInjective i i.injective
  refine ⟨e.extendSubtype, ?_⟩
  intro v hv
  exact e.extendSubtype_apply_of_mem v hv
def completeIDs {n : ℕ} (U : Set (Fin n)) (f : Fin n → Fin n) :
    Equiv.Perm (Fin n) :=
  if h : Set.InjOn f U then (exists_id_completion U f h).choose else Equiv.refl _
theorem completeIDs_agrees {n : ℕ} (U : Set (Fin n)) (f : Fin n → Fin n)
    (hinj : Set.InjOn f U) (v : Fin n) (hv : v ∈ U) :
    completeIDs U f v = f v := by
  classical
  simp only [completeIDs, dif_pos hinj]
  exact (exists_id_completion U f hinj).choose_spec v hv
theorem completeIDs_bijective {n : ℕ} (U : Set (Fin n)) (f : Fin n → Fin n) :
    Function.Bijective (completeIDs U f) := (completeIDs U f).bijective
def reindexTapes {V ID Tape : Type*} (ids : V ≃ ID) : (ID → Tape) ≃ (V → Tape) where
  toFun W v := W (ids v)
  invFun W i := W (ids.symm i)
  left_inv W := by funext i; simp
  right_inv W := by funext v; simp
theorem tape_product_weight {V ID Tape : Type*} [Fintype V] [Fintype ID]
    (ids : V ≃ ID) (weight : Tape → ℝ) (W : ID → Tape) :
    (∏ v, weight (reindexTapes ids W v)) = ∏ i, weight (W i) := by
  exact ids.prod_comp (fun i => weight (W i))
theorem tape_weighted_sum_reindex {V ID Tape : Type*}
    [Fintype V] [Fintype ID] [Fintype Tape]
    (ids : V ≃ ID) (weight : Tape → ℝ) (test : (V → Tape) → ℝ) :
    (∑ W : ID → Tape, (∏ i, weight (W i)) * test (reindexTapes ids W)) =
      ∑ W : V → Tape, (∏ v, weight (W v)) * test W := by
  convert (reindexTapes (Tape := Tape) ids).sum_comp
    (fun W => (∏ v, weight (W v)) * test W) using 1
  apply Finset.sum_congr rfl
  intro W _
  rw [tape_product_weight]
theorem modulo_fiber_card_le_two {n m : ℕ} (hn : 0 < n) (hm : m ≤ 2 * n)
    (a : Fin n) :
    Fintype.card {x : Fin m // x.val % n = a.val} ≤ 2 := by
  let q : {x : Fin m // x.val % n = a.val} → Fin 2 :=
    fun x => ⟨x.val.val / n, (Nat.div_lt_iff_lt_mul hn).mpr
      (lt_of_lt_of_le x.val.isLt (by simpa [Nat.mul_comm] using hm))⟩
  have hq : Function.Injective q := by
    intro x y h
    have heq : x.val.val / n = y.val.val / n := congrArg Fin.val h
    have hx := Nat.mod_add_div x.val.val n
    have hy := Nat.mod_add_div y.val.val n
    rw [x.property] at hx
    rw [y.property, ← heq] at hy
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa using Fintype.card_le_of_injective q hq
theorem modulo_point_probability {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ m) (hm : m ≤ 2 * n) (a : Fin n) :
    letI : NeZero m := ⟨by omega⟩
    (FiniteProb.uniform (Fin m)).prob (fun x => x.val % n = a.val) ≤ 2 / (n : ℝ) := by
  classical
  letI : NeZero m := ⟨by omega⟩
  rw [FiniteProb.uniform_prob_eq_card, Fintype.card_fin]
  have hc : (Fintype.card {x : Fin m // x.val % n = a.val} : ℝ) ≤ 2 := by
    exact_mod_cast modulo_fiber_card_le_two hn hm a
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le hn hnm
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hratio := (div_le_div_of_nonneg_right hc hm'.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hn' hnm')
  simpa using hratio
end
end MISLocal
end
section
namespace MISLocal
noncomputable section
def InBall {V : Type*} (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, v, u => u = v
  | t+1, v, u => u = v ∨ ∃ w, G.Adj v w ∧ InBall G t w u
theorem inBall_self {V : Type*} (G : SimpleGraph V) (t : ℕ) (v : V) : InBall G t v v := by
  cases t <;> simp [InBall]
theorem inBall_mono_succ {V : Type*} (G : SimpleGraph V) (t : ℕ) (v u : V) :
    InBall G t v u → InBall G (t+1) v u := by
  induction t generalizing v u with
  | zero => intro h; exact Or.inl h
  | succ t ih =>
    rintro (h | ⟨w, hvw, hwu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hvw, ih w u hwu⟩
structure LocalProtocol {V : Type*} (G : SimpleGraph V) (Input State : Type*) where
  init : V → Input → State
  step : (t : ℕ) → (v : V) → Input → State → (G.neighborSet v → State) → State
namespace LocalProtocol
variable {V Input State : Type*} {G : SimpleGraph V}
def run (A : LocalProtocol G Input State) (input : V → Input) : ℕ → V → State
  | 0, v => A.init v (input v)
  | t+1, v => A.step t v (input v) (A.run input t v)
      (fun w => A.run input t w.val)
theorem run_local (A : LocalProtocol G Input State) (t : ℕ) (v : V)
    (x y : V → Input) (h : ∀ u, InBall G t v u → x u = y u) :
    A.run x t v = A.run y t v := by
  induction t generalizing v with
  | zero => simp only [run, h v (inBall_self G 0 v)]
  | succ t ih =>
    have hv := h v (inBall_self G (t+1) v)
    have hself := ih v (fun u hu => h u (inBall_mono_succ G t v u hu))
    have hn : (fun w : G.neighborSet v => A.run x t w.val) =
        (fun w : G.neighborSet v => A.run y t w.val) := by
      funext w
      apply ih w.val
      intro u hu
      exact h u (Or.inr ⟨w.val, w.property, hu⟩)
    simp only [run, hv, hself, hn]
def candidates (A : LocalProtocol G Input State) (out : V → State → Prop)
    (t : ℕ) (x : V → Input) : Set V := {v | out v (A.run x t v)}
theorem repair_local (A : LocalProtocol G Input State) (out : V → State → Prop)
    (t : ℕ) (v : V) (x y : V → Input)
    (h : ∀ u, InBall G (t+1) v u → x u = y u) :
    v ∈ repair G (A.candidates out t x) ↔ v ∈ repair G (A.candidates out t y) := by
  have hself := A.run_local t v x y (fun u hu => h u (inBall_mono_succ G t v u hu))
  have hn (w : V) (hw : G.Adj v w) : A.run x t w = A.run y t w :=
    A.run_local t w x y (fun u hu => h u (Or.inr ⟨w,hw,hu⟩))
  simp only [repair, Set.mem_setOf_eq, candidates, hself]
  constructor
  · rintro ⟨hv, hh⟩
    refine ⟨hv, fun w hw => ?_⟩
    simpa only [← hn w hw] using hh w hw
  · rintro ⟨hv, hh⟩
    refine ⟨hv, fun w hw => ?_⟩
    simpa only [hn w hw] using hh w hw
end LocalProtocol
theorem completed_ID_simulation {n : ℕ} {Tape State : Type*} (G : SimpleGraph (Fin n))
    (A : LocalProtocol G (Fin n × Tape) State) (t : ℕ) (v : Fin n)
    (ids : Fin n → Fin n) (W : Fin n → Tape)
    (hinj : Set.InjOn ids {u | InBall G t v u}) :
    A.run (fun u => (completeIDs {u | InBall G t v u} ids u,
        W (completeIDs {u | InBall G t v u} ids u))) t v =
      A.run (fun u => (ids u,W (ids u))) t v := by
  apply A.run_local
  intro u hu
  rw [completeIDs_agrees _ ids hinj u hu]
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
abbrev OutsideNeighbor (K : Set V) (v : K) := {w : V // G.Adj v.val w ∧ w ∉ K}
def neighborSplit (K : Set V) (v : K) :
    G.neighborSet v.val ≃ (G.induce K).neighborSet v ⊕ OutsideNeighbor G K v where
  toFun w := if h : w.val ∈ K then Sum.inl ⟨⟨w.val,h⟩,w.property⟩
    else Sum.inr ⟨w.val,w.property,h⟩
  invFun w := match w with
    | Sum.inl w => ⟨w.val.val,w.property⟩
    | Sum.inr w => ⟨w.val,w.property.1⟩
  left_inv w := by by_cases h : w.val ∈ K <;> simp only [h, dite_true, dite_false]
  right_inv w := by cases w with
    | inl w => simp only [w.val.property, dite_true]
    | inr w => simp only [w.property.2, dite_false]
omit [DecidableEq V] in
theorem outside_card {K L : Set V} (f : G.induce K ≃g G.induce L)
    {D : ℕ} (hreg : ∀ v, G.degree v = D) (v : K) :
    Fintype.card (OutsideNeighbor G K v) = Fintype.card (OutsideNeighbor G L (f v)) := by
  have hK := Fintype.card_congr (neighborSplit G K v)
  have hL := Fintype.card_congr (neighborSplit G L (f v))
  have hi := Fintype.card_congr (f.mapNeighborSet v)
  rw [Fintype.card_sum, G.card_neighborSet_eq_degree, hreg] at hK hL
  omega
abbrev ExpandCode (K : Set V) := K ⊕ Σ v : K, OutsideNeighbor G K v
def expandDecode (K : Set V) : ExpandCode G K → expand G K
  | Sum.inl v => ⟨v.val,Or.inl v.property⟩
  | Sum.inr ⟨v,w⟩ => ⟨w.val,Or.inr ⟨v.val,v.property,w.property.1.symm⟩⟩
theorem expandDecode_bijective (K : Set V)
    (ht : (G.induce (expand G K)).IsTree) (hc : (G.induce K).Connected) :
    Function.Bijective (expandDecode G K) := by
  have uniq {x a b : V} (hx : x ∉ K) (ha : a ∈ K) (hb : b ∈ K)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : a = b := by
    have hxW : x ∈ expand G K := Or.inr ⟨a,ha,hxa⟩
    exact congrArg Subtype.val (unique_neighbor_into_connected_set
      (G.induce (expand G K)) ht {v | v.val ∈ K}
      (connected_inside G (subset_expand G K) hc)
      (v := ⟨x,hxW⟩) (w := ⟨a,Or.inl ha⟩) (z := ⟨b,Or.inl hb⟩)
      hx ha hb hxa hxb)
  constructor
  · intro a b hab
    have hv := congrArg Subtype.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hv)
      | inr b => exact False.elim (b.2.property.2 (hv ▸ a.property))
    | inr a =>
      cases b with
      | inl b => exact False.elim (a.2.property.2 (hv.symm ▸ b.property))
      | inr b =>
        have hp : a.1 = b.1 := Subtype.ext
          (uniq a.2.property.2 a.1.property b.1.property
            a.2.property.1.symm (hv.symm ▸ b.2.property.1.symm))
        obtain ⟨a,w⟩ := a
        obtain ⟨b,z⟩ := b
        dsimp at hp
        subst b
        exact congrArg Sum.inr (congrArg (Sigma.mk a) (Subtype.ext hv))
  · rintro ⟨v,hv⟩
    rcases hv with hv | ⟨w,hw,hvw⟩
    · exact ⟨Sum.inl ⟨v,hv⟩,rfl⟩
    · by_cases h : v ∈ K
      · exact ⟨Sum.inl ⟨v,h⟩,rfl⟩
      · exact ⟨Sum.inr ⟨⟨w,hw⟩,⟨v,hvw.symm,h⟩⟩,rfl⟩
def expandCodeEquiv (K : Set V) (ht : (G.induce (expand G K)).IsTree)
    (hc : (G.induce K).Connected) : ExpandCode G K ≃ expand G K :=
  Equiv.ofBijective (expandDecode G K) (expandDecode_bijective G K ht hc)
theorem expand_adj_code (K : Set V) (ht : (G.induce (expand G K)).IsTree)
    (hc : (G.induce K).Connected) (a b : ExpandCode G K) :
    G.Adj (expandDecode G K a).val (expandDecode G K b).val ↔
    match a,b with
    | Sum.inl v,Sum.inl w => G.Adj v.val w.val
    | Sum.inl v,Sum.inr w => v = w.1
    | Sum.inr v,Sum.inl w => v.1 = w
    | Sum.inr _,Sum.inr _ => False := by
  have uniq {x a b : V} (hx : x ∉ K) (ha : a ∈ K) (hb : b ∈ K)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : a = b := by
    exact congrArg Subtype.val (unique_neighbor_into_connected_set
      (G.induce (expand G K)) ht {v | v.val ∈ K}
      (connected_inside G (subset_expand G K) hc)
      (v := ⟨x,Or.inr ⟨a,ha,hxa⟩⟩) (w := ⟨a,Or.inl ha⟩) (z := ⟨b,Or.inl hb⟩)
      hx ha hb hxa hxb)
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      constructor
      · intro h
        exact Subtype.ext (uniq b.2.property.2 a.property b.1.property h.symm
          b.2.property.1.symm)
      · intro h; subst a; exact b.2.property.1
  | inr a =>
    cases b with
    | inl b =>
      constructor
      · intro h
        exact Subtype.ext (uniq a.2.property.2 a.1.property b.property
          a.2.property.1.symm h)
      · intro h; subst b; exact a.2.property.1.symm
    | inr b =>
      exact iff_false_intro (outer_layer_independent (G.induce (expand G K)) ht
        {v | v.val ∈ K} (connected_inside G (subset_expand G K) hc)
        (v := expandDecode G K (Sum.inr a)) (w := expandDecode G K (Sum.inr b))
        (Or.inr ⟨⟨a.1.val,Or.inl a.1.property⟩,a.1.property,a.2.property.1.symm⟩)
        (Or.inr ⟨⟨b.1.val,Or.inl b.1.property⟩,b.1.property,b.2.property.1.symm⟩)
        a.2.property.2 b.2.property.2)
def expandIso {K L : Set V} (f : G.induce K ≃g G.induce L)
    {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hK : (G.induce (expand G K)).IsTree) (hL : (G.induce (expand G L)).IsTree)
    (hcK : (G.induce K).Connected) (hcL : (G.induce L).Connected) :
    G.induce (expand G K) ≃g G.induce (expand G L) := by
  let child := fun v => Fintype.equivOfCardEq (outside_card G f hreg v)
  let c := Equiv.sumCongr f.toEquiv (Equiv.sigmaCongr f.toEquiv child)
  let a := expandCodeEquiv G K hK hcK
  let b := expandCodeEquiv G L hL hcL
  refine { toEquiv := a.symm.trans (c.trans b), map_rel_iff' := ?_ }
  intro v w
  obtain ⟨v,rfl⟩ := a.surjective v
  obtain ⟨w,rfl⟩ := a.surjective w
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change G.Adj (b (c v)).val (b (c w)).val ↔ G.Adj (a v).val (a w).val
  rw [show (a v).val = (expandDecode G K v).val from rfl,
    show (a w).val = (expandDecode G K w).val from rfl,
    show (b (c v)).val = (expandDecode G L (c v)).val from rfl,
    show (b (c w)).val = (expandDecode G L (c w)).val from rfl]
  rw [expand_adj_code G L hL hcL, expand_adj_code G K hK hcK]
  cases v with
  | inl v =>
    cases w with
    | inl w => exact f.map_rel_iff
    | inr w => simp [c, Equiv.sigmaCongr, Equiv.sigmaCongrLeft]
  | inr v =>
    cases w with
    | inl w => simp [c, Equiv.sigmaCongr, Equiv.sigmaCongrLeft]
    | inr w => rfl
theorem expandIso_old {K L : Set V} (f : G.induce K ≃g G.induce L)
    {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hK : (G.induce (expand G K)).IsTree) (hL : (G.induce (expand G L)).IsTree)
    (hcK : (G.induce K).Connected) (hcL : (G.induce L).Connected) (v : K) :
    (expandIso G f hreg hK hL hcK hcL ⟨v.val,Or.inl v.property⟩).val = (f v).val := by
  have h := (expandCodeEquiv G K hK hcK).symm_apply_apply (Sum.inl v)
  change (expandCodeEquiv G K hK hcK).symm ⟨v.val,Or.inl v.property⟩ = Sum.inl v at h
  change (expandCodeEquiv G L hL hcL
    ((Equiv.sumCongr f.toEquiv (Equiv.sigmaCongr f.toEquiv
      (fun v => Fintype.equivOfCardEq (outside_card G f hreg v))))
      ((expandCodeEquiv G K hK hcK).symm ⟨v.val,Or.inl v.property⟩))).val = _
  rw [h]
  rfl
def orientedRoot (e : G.edgeSet) (b : Bool) : V :=
  endpoint (edgeLeft G) (edgeRight G) e b
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem orientedRoot_mem (e : G.edgeSet) (b : Bool) : orientedRoot G e b ∈ e.val := by
  rw [← edge_endpoints G e]
  cases b <;> simp [orientedRoot, endpoint]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem orientedRoot_adj (e : G.edgeSet) (b : Bool) :
    G.Adj (orientedRoot G e b) (orientedRoot G e (!b)) := by
  cases b
  · exact endpoint_adj G e
  · exact (endpoint_adj G e).symm
def pairCode (e : G.edgeSet) (b : Bool) : Bool ≃ edgeRegion G e 0 :=
  Equiv.ofBijective (fun q =>
    ⟨orientedRoot G e (if q then !b else b),orientedRoot_mem G e _⟩) (by
      constructor
      · intro q p h
        have hv := congrArg Subtype.val h
        cases q <;> cases p
        · rfl
        · exact False.elim ((orientedRoot_adj G e b).ne hv)
        · exact False.elim ((orientedRoot_adj G e b).ne hv.symm)
        · rfl
      · rintro ⟨v,hv⟩
        change v ∈ e.val at hv
        rw [← edge_endpoints G e, Sym2.mem_iff] at hv
        cases b <;> rcases hv with hv | hv <;> subst v
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem pairCode_adj (e : G.edgeSet) (b q p : Bool) :
    G.Adj (pairCode G e b q).val (pairCode G e b p).val ↔ q ≠ p := by
  have h1 := orientedRoot_adj G e b
  have h2 := (orientedRoot_adj G e b).symm
  cases q <;> cases p <;>
    simp only [pairCode, Equiv.ofBijective_apply, Bool.false_eq_true, if_false, if_true,
      ne_eq, not_true_eq_false, not_false_eq_true, iff_true, iff_false, Bool.true_eq_false,
      SimpleGraph.irrefl, not_false_iff] <;> first | exact h1 | exact h2 | exact G.irrefl
def pairIso (e f : G.edgeSet) (b c : Bool) :
    G.induce (edgeRegion G e 0) ≃g G.induce (edgeRegion G f 0) where
  toEquiv := (pairCode G e b).symm.trans (pairCode G f c)
  map_rel_iff' := by
    intro v w
    obtain ⟨q,rfl⟩ := (pairCode G e b).surjective v
    obtain ⟨p,rfl⟩ := (pairCode G e b).surjective w
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change G.Adj (pairCode G f c q).val (pairCode G f c p).val ↔
      G.Adj (pairCode G e b q).val (pairCode G e b p).val
    rw [pairCode_adj, pairCode_adj]
structure OrientedRegionIso (e f : G.edgeSet) (b c : Bool) (r : ℕ) where
  iso : G.induce (edgeRegion G e r) ≃g G.induce (edgeRegion G f r)
  first : (iso ⟨orientedRoot G e b,endpoint_mem_region G e r (orientedRoot_mem G e b)⟩).val =
    orientedRoot G f c
  second : (iso ⟨orientedRoot G e (!b),endpoint_mem_region G e r (orientedRoot_mem G e (!b))⟩).val =
    orientedRoot G f (!c)
def regularRegionIso {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (r : ℕ) (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e r)).IsTree)
    (e f : G.edgeSet) (b c : Bool) : OrientedRegionIso G e f b c r := by
  induction r with
  | zero =>
    refine ⟨pairIso G e f b c,?_,?_⟩
    · have h := (pairCode G e b).symm_apply_apply false
      change (pairCode G e b).symm
        ⟨orientedRoot G e b,orientedRoot_mem G e b⟩ = false at h
      change ((pairCode G f c) ((pairCode G e b).symm _)).val = _
      rw [h]; rfl
    · have h := (pairCode G e b).symm_apply_apply true
      change (pairCode G e b).symm
        ⟨orientedRoot G e (!b),orientedRoot_mem G e (!b)⟩ = true at h
      change ((pairCode G f c) ((pairCode G e b).symm _)).val = _
      rw [h]; rfl
  | succ r ih =>
    let prev := ih (fun e => induced_region_tree G e (Nat.le_succ r) (ht e))
    let next := expandIso G prev.iso hreg (ht e) (ht f)
      (edgeRegion_connected G e r) (edgeRegion_connected G f r)
    refine ⟨next,?_,?_⟩
    · exact (expandIso_old G prev.iso hreg (ht e) (ht f)
        (edgeRegion_connected G e r) (edgeRegion_connected G f r) _).trans prev.first
    · exact (expandIso_old G prev.iso hreg (ht e) (ht f)
        (edgeRegion_connected G e r) (edgeRegion_connected G f r) _).trans prev.second
end TreeGeometry
end
end MISLocal
end


