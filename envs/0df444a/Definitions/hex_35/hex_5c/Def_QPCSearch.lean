-- Prove2me | Definitions.hex_35.hex_5c.Def_QPCSearch
-- name    : QPCSearch
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:38:34.278273+00:00
-- url     : https://prove2.me/theorems/355ce75b-cab7-5a26-9410-30c4d2704ad7
-- title:
--   Recognizing strict coherent and private information bounds
-- statement:
--   For a specified rational threshold, finite rational input data and certified entropy estimates can witness a strict inequality for a block of channel uses. The search ranges over all blocklengths and allows mixed states in private ensembles.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.BlockSearch, Positivity.Density, Positivity.RationalMatrix, Positivity.Evaluate, Positivity.Entropy.

import Definitions.hex_41.hex_91.Def_QPCCoding
import Definitions.hex_c4.hex_70.Def_QPCProblem
import Definitions.hex_95.hex_05.Def_QPCRates
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/- Positivity.BlockSearch -/
section
/-!
# Turning finite rational checks into a search over all blocks

Only the encoded power is passed to the verifier. Its environment and the
input realizing a strict inequality are never part of the program input.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Encodable

theorem search_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr
    ⟨_, Primrec.and.to_comp.comp hf hg, funext fun x => propext (by simp)⟩

theorem block_search {W : Type} [Primcodable W] [Inhabited W]
    (A : Channel → Prop) (R : ℕ → Channel → Prop)
    (test : MatrixCode → ℕ → W → Prop)
    (ht : ComputablePred (fun z : MatrixCode × ℕ × W => test z.1 z.2.1 z.2.2))
    (hA : ∀ T, A T ↔ ∃ n, R n (T.power n))
    (hR : ∀ s T n, Encodes s T → (R n T ↔ ∃ w, test s n w)) :
    RecognizableOn unrestricted A := by
  let d := fun k : ℕ => (decode (α := ℕ × W) k).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let pair := fun z : MatrixCode × ℕ =>
    ((z.1.power (d z.2).1).rebuild, d z.2)
  have hp : Computable pair := by
    have hw := hd.comp (Computable.snd (α := MatrixCode))
    exact (MatrixCode.rebuild_rec.to_comp.comp
      (MatrixCode.power_rec.to_comp.comp Computable.fst (Computable.fst.comp hw))).pair hw
  refine ⟨_, search_re (comp_pred ht hp), fun s T h _ => ?_⟩
  rw [hA]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(d k).1, (hR _ _ _ (h.power (d k).1)).mpr ⟨(d k).2, hk⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨w, hw⟩ := (hR _ _ _ (h.power n)).mp hn
    exact ⟨encode (n,w), by simpa only [pair, d, encodek, Option.getD_some] using hw⟩

theorem quantum_blocks (T : Channel) (r : ℝ) :
    r < T.Q ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < (T.power n).q 0 := by
  rw [lt_Q_iff]
  refine exists_congr fun n => ?_
  rw [T.q_power, grouped, mul_comm r, mul_lt_mul_iff_right₀ (by positivity), lt_q_iff, mul_comm r]

theorem private_blocks (T : Channel) (r : ℝ) :
    r < T.P ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < (T.power n).p 0 := by
  rw [lt_P_iff]
  refine exists_congr fun n => ?_
  rw [T.p_power, grouped, mul_comm r, mul_lt_mul_iff_right₀ (by positivity), lt_p_iff, mul_comm r]

end CapacityPositivity
end

/- Positivity.Density -/
section
/-!
# Rational approximants to inputs and finite ensembles

Approximate a square root of the input entrywise, form its Gram matrix,
then normalize. The trace converges to one, so a single shift removes
all zero denominators. The rational factors allow enumeration without
a test for positive semidefiniteness.
-/

noncomputable section

namespace CapacityPositivity

open Nonadditivity Entropy Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type*}

/-- Rationality of both parts of every entry, in the given basis. -/
def RationalEntries (X : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ∃ a b : ℚ, (X i j).re = (a : ℝ) ∧ (X i j).im = (b : ℝ)

private def gaussian (z : ℂ) : Prop :=
  ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ)

private theorem gaussian.mul {z w : ℂ} (hz : gaussian z) (hw : gaussian w) : gaussian (z * w) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  exact ⟨a * c - b * d, a * d + b * c, by simp [Complex.mul_re, ha, hb, hc, hd],
    by simp [Complex.mul_im, ha, hb, hc, hd]⟩

private theorem gaussian.star {z : ℂ} (hz : gaussian z) : gaussian (star z) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  exact ⟨a, -b, by simp [ha], by simp [hb]⟩

private theorem gaussian.sum [Fintype κ] {z : κ → ℂ} (h : ∀ i, gaussian (z i)) :
    gaussian (∑ i, z i) := by
  unfold gaussian at h
  choose a b ha hb using h
  exact ⟨∑ i, a i, ∑ i, b i, by simp [Complex.re_sum, ha], by simp [Complex.im_sum, hb]⟩

private theorem real_approx (x : ℝ) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨a, _, _, ha⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (fun _ _ h => Rat.cast_le.mpr h) x
  exact ⟨a, ha⟩

private theorem complex_approx (z : ℂ) :
    ∃ u : ℕ → ℂ, (∀ n, gaussian (u n)) ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨a, ha⟩ := real_approx z.re
  obtain ⟨b, hb⟩ := real_approx z.im
  refine ⟨fun n => ((a n : ℝ) : ℂ) + ((b n : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · intro n
    exact ⟨a n, b n, by simp, by simp⟩
  · have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul_const Complex.I)
    rw [Complex.re_add_im] at h
    exact h

private theorem matrix_approx (X : Matrix ι ι ℂ) :
    ∃ A : ℕ → Matrix ι ι ℂ, (∀ n, RationalEntries (A n)) ∧ Tendsto A atTop (𝓝 X) := by
  choose u hu ht using fun i j => complex_approx (X i j)
  refine ⟨fun n => Matrix.of (fun i j => u i j n), fun n i j => hu i j n, ?_⟩
  change Tendsto (fun n i j => u i j n) atTop (𝓝 (fun i j => X i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j

variable [Fintype ι]

theorem RationalEntries.gram {A : Matrix ι ι ℂ} (hA : RationalEntries A) :
    RationalEntries (A * Aᴴ) := by
  intro i j
  rw [Matrix.mul_apply]
  apply gaussian.sum
  intro k
  rw [conjTranspose_apply]
  exact gaussian.mul (hA i k) (gaussian.star (hA j k))

theorem RationalEntries.normalize {M : Matrix ι ι ℂ} (hM : RationalEntries M) :
    RationalEntries ((((M.trace.re)⁻¹ : ℝ) : ℂ) • M) := by
  have ht : gaussian M.trace := gaussian.sum (fun i => hM i i)
  obtain ⟨a, _, ha, _⟩ := ht
  have hc : gaussian ((((M.trace.re)⁻¹ : ℝ) : ℂ)) :=
    ⟨a⁻¹, 0, by simp [ha], by simp⟩
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (hM i j)

variable [DecidableEq ι]

/-- Normalize the Gram matrix of any factor with strictly positive trace. -/
def gramState (A : Matrix ι ι ℂ) (hA : 0 < (A * Aᴴ).trace.re) : DensityMatrix ι where
  matrix := ((((A * Aᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A * Aᴴ)
  positive := (posSemidef_self_mul_conjTranspose A).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr hA.le))
  normalized := by
    have him := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg).2
    have he : (A * Aᴴ).trace = ((A * Aᴴ).trace.re : ℂ) :=
      Complex.ext rfl him.symm
    rw [trace_smul, smul_eq_mul, Complex.ofReal_inv]
    exact (congrArg (fun z : ℂ => ((A * Aᴴ).trace.re : ℂ)⁻¹ * z) he).trans
      (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hA.ne'))

/-- Dense rational Gram states with explicit factors for enumeration. -/
theorem exists_rational_gram_states (ρ : DensityMatrix ι) :
    ∃ (A : ℕ → Matrix ι ι ℂ) (σ : ℕ → DensityMatrix ι),
      (∀ n, RationalEntries (A n) ∧ 0 < (A n * (A n)ᴴ).trace.re ∧
        (σ n).matrix = ((((A n * (A n)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A n * (A n)ᴴ) ∧
        RationalEntries (σ n).matrix) ∧
      Tendsto (fun n => (σ n).matrix) atTop (𝓝 ρ.matrix) := by
  let X := CFC.sqrt ρ.matrix
  have hx : X * Xᴴ = ρ.matrix := by
    have hX : X.IsHermitian := (CFC.sqrt_nonneg ρ.matrix).posSemidef.isHermitian
    rw [hX.eq]
    exact CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg
  obtain ⟨A, hA, ht⟩ := matrix_approx X
  have hG : Tendsto (fun n => A n * (A n)ᴴ) atTop (𝓝 ρ.matrix) := by
    rw [← hx]
    exact ht.mul ht.star
  have htrace : Tendsto (fun n => (A n * (A n)ᴴ).trace.re) atTop (𝓝 1) := by
    have hc : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    simpa only [Function.comp_def, ρ.normalized, Complex.one_re] using
      (hc.tendsto _).comp hG
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htrace.eventually_const_lt zero_lt_one)
  refine ⟨fun n => A (n + k), fun n => gramState (A (n + k)) (hk _ (Nat.le_add_left _ _)),
    fun n => ⟨hA _, hk _ (Nat.le_add_left _ _), rfl, (hA _).gram.normalize⟩, ?_⟩
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (htrace.inv₀ one_ne_zero)).smul hG
  rw [inv_one, Complex.ofReal_one, one_smul] at h
  exact h.comp (tendsto_add_atTop_nat k)

theorem exists_rational_states (ρ : DensityMatrix ι) :
    ∃ σ : ℕ → DensityMatrix ι, (∀ n, RationalEntries (σ n).matrix) ∧
      Tendsto (fun n => (σ n).matrix) atTop (𝓝 ρ.matrix) := by
  obtain ⟨_, σ, hσ, ht⟩ := exists_rational_gram_states ρ
  exact ⟨σ, fun n => (hσ n).2.2.2, ht⟩

variable [Fintype κ]

/-- Rational probability laws converging coordinatewise to a fixed finite law. -/
theorem exists_rational_probabilities (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ q : ℕ → κ → ℚ, (∀ n i, 0 ≤ q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      ∀ i, Tendsto (fun n => (q n i : ℝ)) atTop (𝓝 (p i)) := by
  choose a ha using fun i => real_approx (p i)
  let u (n : ℕ) (i : κ) := |a i n|
  let z (n : ℕ) := ∑ i, u n i
  have hu (i : κ) : Tendsto (fun n => (u n i : ℝ)) atTop (𝓝 (p i)) := by
    simpa only [u, Rat.cast_abs, abs_of_nonneg (hp i)] using (ha i).abs
  have hz : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 1) := by
    simpa only [z, Rat.cast_sum, hs] using tendsto_finsetSum Finset.univ (fun i _ => hu i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hz.eventually_const_lt zero_lt_one)
  have hk' (n : ℕ) : 0 < z (n + k) := by exact_mod_cast hk (n + k) (Nat.le_add_left _ _)
  refine ⟨fun n i => u (n + k) i / z (n + k), fun n i => div_nonneg (abs_nonneg _) (hk' n).le,
    fun n => ?_, fun i => ?_⟩
  · rw [← Finset.sum_div]
    exact div_self (hk' n).ne'
  · simpa only [Function.comp_def, Pi.div_apply, div_one, Rat.cast_div] using
      ((hu i).div hz one_ne_zero).comp (tendsto_add_atTop_nat k)

/-- Simultaneous approximation of every state, the probability law and the
average input. The finite label type and the quantum dimension stay fixed. -/
theorem exists_rational_ensembles (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : κ → DensityMatrix ι) :
    ∃ (q : ℕ → κ → ℚ) (A : ℕ → κ → Matrix ι ι ℂ) (σ : ℕ → κ → DensityMatrix ι),
      (∀ n i, 0 ≤ q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      (∀ n i, RationalEntries (A n i) ∧ 0 < (A n i * (A n i)ᴴ).trace.re ∧
        (σ n i).matrix = ((((A n i * (A n i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
          (A n i * (A n i)ᴴ) ∧ RationalEntries (σ n i).matrix) ∧
      (∀ i, Tendsto (fun n => (q n i : ℝ)) atTop (𝓝 (p i))) ∧
      (∀ i, Tendsto (fun n => (σ n i).matrix) atTop (𝓝 (ρ i).matrix)) ∧
      Tendsto (fun n => ∑ i, (q n i : ℂ) • (σ n i).matrix) atTop
        (𝓝 (DensityMatrix.mixture p hp hs ρ).matrix) := by
  obtain ⟨q, hq, hsum, hqt⟩ := exists_rational_probabilities p hp hs
  choose A σ hσ ht using fun i => exists_rational_gram_states (ρ i)
  refine ⟨q, fun n i => A i n, fun n i => σ i n, hq, hsum, fun n i => hσ i n, hqt, ht, ?_⟩
  rw [DensityMatrix.mixture_matrix]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have h : Tendsto (fun n => (q n i : ℂ)) atTop (𝓝 (p i : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_ratCast] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hqt i)
  exact h.smul (ht i)

end CapacityPositivity
end
end

/- Positivity.RationalMatrix -/
section
/-!
# Exact matrix moments for entropy bounds

The machine takes a dimension and a finite table. Every complex rational has
independent signed real and imaginary fractions. A missing entry decodes as
zero, so the arithmetic is total on all input codes. Neither positivity nor a
normalization promise is needed to compute the moments.
-/

namespace CapacityPositivity.RationalMatrix
open Noncomputability

abbrev Gaussian := Fraction × Fraction
abbrev Table := List (List Gaussian)
abbrev Input := ℕ × Table

def zero : Gaussian := ((0,0,0), (0,0,0))
def one : Gaussian := ((1,0,0), (0,0,0))

def add (x y : Gaussian) : Gaussian := (x.1.plus y.1, x.2.plus y.2)
def neg (x : Gaussian) : Gaussian := (x.1.flip, x.2.flip)
def conj (x : Gaussian) : Gaussian := (x.1, x.2.flip)
def mul (x y : Gaussian) : Gaussian :=
  ((x.1.times y.1).plus (x.2.times y.2).flip, (x.1.times y.2).plus (x.2.times y.1))

noncomputable def eval (x : Gaussian) : ℂ := ⟨x.1.val, x.2.val⟩

theorem val_times (x y : Fraction) : (x.times y).val = x.val * y.val := by
  simp only [Fraction.val, Fraction.rat_times, Rat.cast_mul]

@[simp] theorem eval_zero : eval zero = 0 := by
  apply Complex.ext <;> simp [eval, zero, Fraction.val_eq]

@[simp] theorem eval_one : eval one = 1 := by
  apply Complex.ext <;> simp [eval, one, Fraction.val_eq]

@[simp] theorem eval_add (x y : Gaussian) : eval (add x y) = eval x + eval y := by
  apply Complex.ext <;> simp [eval, add, Fraction.val_plus]

@[simp] theorem eval_neg (x : Gaussian) : eval (neg x) = -eval x := by
  apply Complex.ext <;> simp [eval, neg, Fraction.val_flip]

@[simp] theorem eval_conj (x : Gaussian) : eval (conj x) = star (eval x) := by
  apply Complex.ext <;> simp [eval, conj, Fraction.val_flip]

@[simp] theorem eval_mul (x y : Gaussian) : eval (mul x y) = eval x * eval y := by
  apply Complex.ext <;>
    simp [eval, mul, Fraction.val_plus, Fraction.val_flip, val_times, sub_eq_add_neg]

def total (n : ℕ) (f : ℕ → Gaussian) : Gaussian :=
  Nat.rec (motive := fun _ => Gaussian) zero (fun i acc => add acc (f i)) n

theorem eval_total (n : ℕ) (f : ℕ → Gaussian) :
    eval (total n f) = ∑ i : Fin n, eval (f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show total (n+1) f = add (total n f) (f n) from rfl, eval_add, ih]
    rfl

def entry (t : Table) (i j : ℕ) := (t.getD i []).getD j zero

noncomputable def matrix (n : ℕ) (t : Table) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => eval (entry t i j)

def pack (n : ℕ) (f : ℕ → ℕ → Gaussian) : Table :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

def product (n : ℕ) (a b : Table) : Table :=
  pack n fun i j => total n fun k => mul (entry a i k) (entry b k j)

def complement (s : Input) : Table :=
  pack s.1 fun i j => add (if i = j then one else zero) (neg (entry s.2 i j))

/-- Right multiplication by `1 - X` once per step, starting from `X`. -/
def iterate (s : Input) (k : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) s.2 (fun _ t => product s.1 t (complement s)) k

def moment (s : Input) (k : ℕ) : Gaussian :=
  total s.1 fun i => entry (iterate s (k+1)) i i

/-- The first `r` terms of the entropy series in nats. -/
def entropySum (s : Input) (r : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0)
    (fun k acc => acc.plus ((moment s k).1.times (1,0,k))) r

theorem entry_pack (n : ℕ) (f : ℕ → ℕ → Gaussian) (i j : Fin n) :
    entry (pack n f) i j = f i j := by
  simp [entry, pack, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

theorem matrix_product (n : ℕ) (a b : Table) :
    matrix n (product n a b) = matrix n a * matrix n b := by
  ext i j : 1
  simp only [matrix, Matrix.of_apply, product, entry_pack, eval_total, eval_mul, Matrix.mul_apply]

theorem matrix_complement (n : ℕ) (t : Table) :
    matrix n (complement (n,t)) = 1 - matrix n t := by
  ext i j : 1
  simp only [matrix, Matrix.of_apply, complement, entry_pack, eval_add, eval_neg,
    Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg]
  by_cases h : i = j
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

theorem matrix_iterate (n : ℕ) (t : Table) (k : ℕ) :
    matrix n (iterate (n,t) k) = matrix n t * (1 - matrix n t) ^ k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    change matrix n (product n (iterate (n,t) k) (complement (n,t))) = _
    rw [matrix_product, ih, matrix_complement, mul_assoc, pow_succ]

theorem eval_moment (n : ℕ) (t : Table) (k : ℕ) :
    eval (moment (n,t) k) = (matrix n t * (1 - matrix n t) ^ (k + 1)).trace := by
  rw [← matrix_iterate, moment, eval_total]
  rfl

theorem val_entropySum (n : ℕ) (t : Table) (r : ℕ) :
    (entropySum (n,t) r).val = ∑ k ∈ Finset.range r,
      (matrix n t * (1 - matrix n t) ^ (k+1)).trace.re / (k + 1 : ℝ) := by
  induction r with
  | zero => simp [entropySum, Fraction.val_eq]
  | succ r ih =>
    change ((entropySum (n,t) r).plus ((moment (n,t) r).1.times (1,0,r))).val = _
    have hm : (moment (n,t) r).1.val = (matrix n t * (1 - matrix n t) ^ (r+1)).trace.re :=
      congrArg Complex.re (eval_moment n t r)
    rw [Fraction.val_plus, val_times, ih, hm, Finset.sum_range_succ]
    simp [Fraction.val_eq, div_eq_mul_inv]

section
open Primrec

variable {α : Type} [Primcodable α]

theorem add_rec : Primrec₂ add :=
  (Fraction.plus_rec.comp (fst.comp fst) (fst.comp snd)).pair
    (Fraction.plus_rec.comp (snd.comp fst) (snd.comp snd))

theorem neg_rec : Primrec neg :=
  (Fraction.flip_rec.comp fst).pair (Fraction.flip_rec.comp snd)

theorem conj_rec : Primrec conj := fst.pair (Fraction.flip_rec.comp snd)

theorem mul_rec : Primrec₂ mul :=
  (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (fst.comp snd))
    (Fraction.flip_rec.comp (Fraction.times_rec.comp (snd.comp fst) (snd.comp snd)))).pair
    (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (snd.comp snd))
      (Fraction.times_rec.comp (snd.comp fst) (fst.comp snd)))

theorem total_rec {n : α → ℕ} {f : α → ℕ → Gaussian} (hn : Primrec n)
    (hf : Primrec₂ f) : Primrec fun a => total (n a) (f a) :=
  nat_rec' (β := Gaussian) (h := fun a v => add v.2 (f a v.1)) hn (const zero)
    (add_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

theorem entry_rec {t : α → Table} {i j : α → ℕ} (ht : Primrec t) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => entry (t a) (i a) (j a) :=
  (list_getD zero).comp ((list_getD []).comp ht hi) hj

theorem pack_rec {n : α → ℕ} {f : α → ℕ → ℕ → Gaussian} (hn : Primrec n)
    (hf : Primrec fun a : (α × ℕ) × ℕ => f a.1.1 a.1.2 a.2) :
    Primrec fun a => pack (n a) (f a) :=
  list_map (list_range.comp hn) (list_map (list_range.comp (hn.comp fst)) hf.to₂).to₂

theorem product_rec {n : α → ℕ} {a b : α → Table} (hn : Primrec n) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => product (n x) (a x) (b x) := by
  unfold product
  refine pack_rec hn ?_
  refine total_rec (hn.comp (fst.comp fst)) ?_
  exact (mul_rec.comp
    (entry_rec (ha.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (entry_rec (hb.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))).to₂

theorem complement_rec : Primrec complement := by
  unfold complement
  refine pack_rec fst ?_
  exact add_rec.comp (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const one) (const zero))
    (neg_rec.comp (entry_rec (snd.comp (fst.comp fst)) (snd.comp fst) snd))

theorem iterate_rec : Primrec₂ iterate :=
  nat_rec (g := fun (s : Input) u => product s.1 u.2 (complement s)) snd
    (product_rec (fst.comp fst) (snd.comp snd) (complement_rec.comp fst)).to₂

theorem moment_rec : Primrec₂ moment := by
  change Primrec (fun p : Input × ℕ => moment p.1 p.2)
  unfold moment
  refine total_rec (fst.comp fst) ?_
  exact (entry_rec (iterate_rec.comp (fst.comp fst) (succ.comp (snd.comp fst))) snd snd).to₂

theorem entropySum_rec : Primrec₂ entropySum :=
  nat_rec (g := fun s v => Fraction.plus v.2 ((moment s v.1).1.times (1,0,v.1))) (const (0,0,0))
    (Fraction.plus_rec.comp (snd.comp snd) (Fraction.times_rec.comp
      (fst.comp (moment_rec.comp fst (fst.comp snd)))
      ((const 1).pair ((const 0).pair (fst.comp snd))))).to₂

end

/-- Every complex matrix with rational coordinates has a finite table, and conversely. -/
theorem table_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (∃ t, matrix n t = X) ↔
      ∀ i j, ∃ a b : ℚ, (X i j).re = (a : ℝ) ∧ (X i j).im = (b : ℝ) := by
  constructor
  · rintro ⟨t, rfl⟩ i j
    exact ⟨(entry t i j).1.rat, (entry t i j).2.rat, rfl, rfl⟩
  · intro h
    have hex (i j : Fin n) : ∃ u : Gaussian, eval u = X i j := by
      obtain ⟨a, b, ha, hb⟩ := h i j
      obtain ⟨u, rfl⟩ := Fraction.rat_surjective a
      obtain ⟨v, rfl⟩ := Fraction.rat_surjective b
      exact ⟨(u,v), Complex.ext ha.symm hb.symm⟩
    choose f hf using hex
    refine ⟨List.ofFn fun i => List.ofFn fun j => f i j, ?_⟩
    ext i j : 1
    simp [matrix, entry, List.getD_eq_getElem?_getD, hf]

/-- One primitive recursive procedure computes the full complex trace for
every matrix dimension and exponent. -/
theorem primitive_moment :
    ∃ m : Input → ℕ → Gaussian, Primrec₂ m ∧ ∀ n t k,
      eval (m (n,t) k) = (matrix n t * (1 - matrix n t) ^ (k+1)).trace :=
  ⟨moment, moment_rec, eval_moment⟩

/-- The real part of the weighted sum also has a uniform exact fraction code. -/
theorem primitive_entropySum :
    ∃ f : Input → ℕ → Fraction, Primrec₂ f ∧ ∀ n t r,
      (f (n,t) r).val = ∑ k ∈ Finset.range r,
        (matrix n t * (1 - matrix n t) ^ (k+1)).trace.re / (k + 1 : ℝ) :=
  ⟨entropySum, entropySum_rec, val_entropySum⟩

end CapacityPositivity.RationalMatrix
end

/- Positivity.Evaluate -/
section
/-!
# Rational evaluation from the given Choi table

A nonzero amplitude table gives an input state by Gram normalization. The
receiver and joint calculations accept the state table directly, so they also
apply to the mean of an ensemble without taking a rational square root.

The joint calculation returns a product of the Choi matrix and a transposed
input factor. It need not be Hermitian. Its purpose is to compute traces of
powers in receiver-reference order.
-/

namespace CapacityPositivity.Evaluate

open Noncomputability RationalMatrix
open scoped Matrix

/-- Exact reciprocal of a signed fraction, including the conventional inverse of zero. -/
def inverse (q : Fraction) : Fraction :=
  if q.2.1 < q.1 then (q.2.2 + 1, 0, q.1 - q.2.1 - 1)
  else if q.1 < q.2.1 then (0, q.2.2 + 1, q.2.1 - q.1 - 1)
  else (0,0,0)

def real (q : Fraction) : Gaussian := (q, (0,0,0))

def adjoint (s : Input) : Table :=
  pack s.1 fun i j => conj (entry s.2 j i)

def gram (s : Input) : Table := product s.1 s.2 (adjoint s)

def mass (s : Input) : Fraction :=
  (total s.1 fun i => entry (gram s) i i).1

def normalize (s : Input) : Table :=
  pack s.1 fun i j => mul (real (inverse (mass s))) (entry (gram s) i j)

/-- The Choi action on a given input matrix, indexed by the output basis. -/
def receiver (s : MatrixCode) (t : Table) : Table :=
  pack s.2.1 fun x y => total s.1 fun i => total s.1 fun j =>
    mul (entry t i j) (real (s.entry i x j y))

/-- The trace surrogate, indexed by pairs (receiver, reference) in that order. -/
def joint (s : MatrixCode) (t : Table) : Table :=
  pack (s.2.1 * s.1) fun p q => total s.1 fun b =>
    mul (real (s.entry (p % s.1) (p / s.1) b (q / s.1))) (entry t (q % s.1) b)

theorem val_inverse (q : Fraction) : (inverse q).val = q.val⁻¹ := by
  obtain ⟨a,b,c⟩ := q
  simp only [inverse, Fraction.val_eq, inv_div]
  split
  next h =>
    have hs : (↑(a - b - 1) : ℝ) + 1 = (a : ℝ) - b := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_sub h.le]
    simp [hs]
  next h =>
    split
    next h' =>
      have hs : (↑(b - a - 1) : ℝ) + 1 = (b : ℝ) - a := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_sub h'.le]
      simp only [hs, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub]
      rw [neg_div, ← div_neg, neg_sub]
    next h' =>
      have : a = b := by omega
      simp [this]

theorem eval_real (q : Fraction) : eval (real q) = (q.val : ℂ) := by
  apply Complex.ext
  · rfl
  · change Fraction.val (0,0,0) = 0
    simp [Fraction.val_eq]

theorem matrix_adjoint (n : ℕ) (t : Table) :
    matrix n (adjoint (n,t)) = (matrix n t)ᴴ := by
  ext i j : 1
  simp only [adjoint, matrix, Matrix.of_apply, entry_pack, eval_conj, Matrix.conjTranspose_apply]

theorem matrix_gram (n : ℕ) (t : Table) :
    matrix n (gram (n,t)) = matrix n t * (matrix n t)ᴴ := by
  rw [gram, matrix_product, matrix_adjoint]

theorem val_mass (n : ℕ) (t : Table) :
    (mass (n,t)).val = (matrix n t * (matrix n t)ᴴ).trace.re := by
  rw [← matrix_gram]
  exact congrArg Complex.re (eval_total n (fun i => entry (gram (n,t)) i i))

theorem matrix_normalize (n : ℕ) (t : Table) :
    matrix n (normalize (n,t)) =
      ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ) := by
  rw [← val_mass, ← matrix_gram]
  ext i j : 1
  simp only [matrix, Matrix.of_apply, normalize, entry_pack, eval_mul, eval_real,
    val_inverse, Matrix.smul_apply, smul_eq_mul]

variable {s : MatrixCode} {N : Channel}

private theorem channel_expansion (N : Channel) (X : Matrix (Fin N.input) (Fin N.input) ℂ)
    (x y : Fin N.output) :
    N.kraus.map X x y = ∑ i, ∑ j, X i j * N.choi (i,x) (j,y) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    simp only [Nonadditivity.Channels.KrausChannel.map_add, Matrix.add_apply,
      hX, hY, add_mul, Finset.sum_add_distrib]
  | h_std_basis i j c =>
    have he : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, N.kraus.map_smul]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply, Channel.choi]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

private theorem entry_choi (h : Encodes s N) (i j : Fin N.input) (x y : Fin N.output) :
    eval (real (s.entry i x j y)) = N.choi (i,x) (j,y) := by
  rw [eval_real, Fraction.val, Complex.ofReal_ratCast]
  exact (h.entry i j x y).symm

theorem matrix_receiver (h : Encodes s N) (t : Table) :
    matrix N.output (receiver s t) = N.kraus.map (matrix N.input t) := by
  ext x y : 1
  rw [channel_expansion]
  simp only [receiver, h.dims.1, h.dims.2, matrix, Matrix.of_apply,
    entry_pack, eval_total, eval_mul, entry_choi h]

theorem matrix_joint (h : Encodes s N) (t : Table) (x y : Fin N.output) (i j : Fin N.input) :
    matrix (N.output * N.input) (joint s t) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      ∑ b : Fin N.input, N.choi (i,x) (b,y) * matrix N.input t j b := by
  simp only [joint, h.dims.1, h.dims.2, matrix, Matrix.of_apply, entry_pack, eval_total, eval_mul]
  have div (u : Fin N.output) (v : Fin N.input) :
      (finProdFinEquiv (u,v)).val / N.input = u.val :=
    congrArg (fun p => p.1.val) (finProdFinEquiv.symm_apply_apply (u,v))
  have mod (u : Fin N.output) (v : Fin N.input) :
      (finProdFinEquiv (u,v)).val % N.input = v.val :=
    congrArg (fun p => p.2.val) (finProdFinEquiv.symm_apply_apply (u,v))
  simp only [div, mod, entry_choi h]

section
open Primrec

theorem inverse_rec : Primrec inverse := by
  have a : Primrec fun x : Fraction => x.1 := fst
  have b : Primrec fun x : Fraction => x.2.1 := fst.comp snd
  have c : Primrec fun x : Fraction => x.2.2 + 1 := succ.comp (snd.comp snd)
  exact Primrec.ite (nat_lt.comp b a)
    (c.pair ((const 0).pair (nat_sub.comp (nat_sub.comp a b) (const 1))))
    (Primrec.ite (nat_lt.comp a b)
      ((const 0).pair (c.pair (nat_sub.comp (nat_sub.comp b a) (const 1))))
      (const (0,0,0)))

theorem real_rec : Primrec real := Primrec.id.pair (const (0,0,0))

theorem adjoint_rec : Primrec adjoint := by
  unfold adjoint
  refine pack_rec fst ?_
  exact conj_rec.comp (entry_rec (snd.comp (fst.comp fst)) snd (snd.comp fst))

theorem gram_rec : Primrec gram := product_rec fst snd adjoint_rec

theorem mass_rec : Primrec mass := by
  unfold mass
  refine Primrec.comp fst ?_
  refine total_rec fst ?_
  exact (entry_rec (gram_rec.comp fst) snd snd).to₂

theorem normalize_rec : Primrec normalize := by
  unfold normalize
  refine pack_rec fst ?_
  exact mul_rec.comp (real_rec.comp (inverse_rec.comp (mass_rec.comp (fst.comp fst))))
    (entry_rec (gram_rec.comp (fst.comp fst)) (snd.comp fst) snd)

theorem receiver_rec : Primrec₂ receiver := by
  change Primrec fun z : MatrixCode × Table => receiver z.1 z.2
  unfold receiver
  refine pack_rec (fst.comp (snd.comp fst)) ?_
  let B := ((MatrixCode × Table) × ℕ) × ℕ
  have hs : Primrec fun a : B => a.1.1.1 := fst.comp (fst.comp fst)
  have ht : Primrec fun a : B => a.1.1.2 := snd.comp (fst.comp fst)
  refine total_rec (fst.comp hs) ?_
  apply Primrec₂.mk
  refine total_rec (fst.comp (hs.comp fst)) ?_
  exact (mul_rec.comp (entry_rec (ht.comp (fst.comp fst)) (snd.comp fst) snd)
    (real_rec.comp (MatrixCode.entry_rec (hs.comp (fst.comp fst))
      (snd.comp fst) (snd.comp (fst.comp (fst.comp fst))) snd
      (snd.comp (fst.comp fst))))).to₂

theorem joint_rec : Primrec₂ joint := by
  change Primrec fun z : MatrixCode × Table => joint z.1 z.2
  unfold joint
  refine pack_rec (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp fst)) ?_
  let B := ((MatrixCode × Table) × ℕ) × ℕ
  have hs : Primrec fun a : B => a.1.1.1 := fst.comp (fst.comp fst)
  have ht : Primrec fun a : B => a.1.1.2 := snd.comp (fst.comp fst)
  have hp : Primrec fun a : B × ℕ => a.1.1.2 := snd.comp (fst.comp fst)
  have hq : Primrec fun a : B × ℕ => a.1.2 := snd.comp fst
  have hd : Primrec fun a : B × ℕ => a.1.1.1.1.1 := fst.comp (hs.comp fst)
  refine total_rec (fst.comp hs) ?_
  exact (mul_rec.comp (real_rec.comp (MatrixCode.entry_rec (hs.comp fst)
    (nat_mod.comp hp hd) (nat_div.comp hp hd) snd (nat_div.comp hq hd)))
    (entry_rec (ht.comp fst) (nat_mod.comp hq hd) snd)).to₂

end

/-- The squared norm and normalized input can both be computed from the amplitudes. -/
theorem primitive_normalize :
    ∃ (m : Input → Fraction) (f : Input → Table), Primrec m ∧ Primrec f ∧ ∀ n t,
      (m (n,t)).val = (matrix n t * (matrix n t)ᴴ).trace.re ∧
      matrix n (f (n,t)) =
        ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ) :=
  ⟨mass, normalize, mass_rec, normalize_rec, fun n t => ⟨val_mass n t, matrix_normalize n t⟩⟩

/-- One uniform algorithm handles every real rational Choi code. -/
theorem primitive_receiver :
    ∃ f : MatrixCode → Table → Table, Primrec₂ f ∧ ∀ (s : MatrixCode) (N : Channel),
      Encodes s N → ∀ t, matrix N.output (f s t) = N.kraus.map (matrix N.input t) :=
  ⟨receiver, receiver_rec, fun _ _ h => matrix_receiver h⟩

/-- The joint trace surrogate needs only the Choi code and the state table. -/
theorem primitive_joint :
    ∃ f : MatrixCode → Table → Table, Primrec₂ f ∧ ∀ (s : MatrixCode) (N : Channel),
      Encodes s N → ∀ t (x y : Fin N.output) (i j : Fin N.input),
        matrix (N.output * N.input) (f s t) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
          ∑ b : Fin N.input, N.choi (i,x) (b,y) * matrix N.input t j b :=
  ⟨joint, joint_rec, fun _ _ h => matrix_joint h⟩

end CapacityPositivity.Evaluate
end

/- Positivity.Entropy -/
section
/-!
# Uniform polynomial bounds for entropy in nats

The r-term sum uses traces of matrix powers. Each trace uses just field
operations on entries, so no choice of eigenvectors is needed for evaluation.
The error estimate includes zero eigenvalues.
-/

noncomputable section
namespace CapacityPositivity
open Nonadditivity.Entropy
open Finset
open scoped ComplexOrder

def scalarEntropySum (x : ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ range r, x * ((1 - x) ^ (k + 1) / ((k : ℝ) + 1))

theorem scalarEntropySum_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (r : ℕ) :
    0 ≤ -(x * Real.log x) - scalarEntropySum x r ∧
      -(x * Real.log x) - scalarEntropySum x r ≤ 1 / ((r : ℝ) + 1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [scalarEntropySum]
    positivity
  have hm := sub_nonneg.mpr hx'
  have hz : |1 - x| < 1 := by rw [abs_of_nonneg hm]; exact sub_lt_self _ h
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left x
  rw [sub_sub_cancel, mul_neg] at hs
  have ht := (hasSum_nat_add_iff' r).mpr hs
  have hg := (hasSum_geometric_of_abs_lt_one hz).mul_left (x / ((r : ℝ) + 1))
  rw [sub_sub_cancel, show x / ((r : ℝ) + 1) * x⁻¹ = 1 / ((r : ℝ) + 1) by field_simp] at hg
  refine ⟨ht.nonneg (fun i => by positivity), hasSum_le (fun i => ?_) ht hg⟩
  rw [mul_div_assoc', div_mul_eq_mul_div]
  have hpow : (1 - x) ^ (i + r + 1) ≤ (1 - x) ^ i :=
    pow_le_pow_of_le_one hm (sub_le_self 1 hx) (by omega)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hx)
    (by positivity) (by push_cast; linarith)

variable {I : Type*} [Fintype I] [DecidableEq I]

def entropySum (A : Matrix I I ℂ) (r : ℕ) : ℝ :=
  ∑ k ∈ range r, (A * (1 - A) ^ (k + 1)).trace.re / ((k : ℝ) + 1)

private theorem trace_term (ρ : DensityMatrix I) (k : ℕ) :
    (ρ.matrix * (1 - ρ.matrix) ^ k).trace.re =
      ∑ i, ρ.weights i * (1 - ρ.weights i) ^ k := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hs : ρ.matrix = f D := ρ.positive.isHermitian.spectral_theorem
  have ht : (ρ.matrix * (1 - ρ.matrix) ^ k).trace = (D * (1 - D) ^ k).trace := by
    have hf : ρ.matrix * (1 - ρ.matrix) ^ k = f (D * (1 - D) ^ k) := by
      rw [map_mul, map_pow, map_sub, map_one, ← hs]
    rw [hf, show f = Unitary.conjStarAlgAut ℂ _ U from rfl, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hd : 1 - D = Matrix.diagonal (fun i => 1 - (ρ.weights i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [D, h]
  rw [ht, hd, Matrix.diagonal_pow]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Pi.pow_apply,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem entropySum_eq (ρ : DensityMatrix I) (r : ℕ) :
    entropySum ρ.matrix r = ∑ i, scalarEntropySum (ρ.weights i) r := by
  unfold entropySum scalarEntropySum
  simp only [trace_term, Finset.sum_div, mul_div_assoc]
  exact Finset.sum_comm

/-- The entropy lies in a closed interval of width d/(r+1) in dimension d. -/
theorem entropySum_bounds (ρ : DensityMatrix I) (r : ℕ) :
    0 ≤ ρ.vonNeumann - entropySum ρ.matrix r ∧
      ρ.vonNeumann - entropySum ρ.matrix r ≤ (Fintype.card I : ℝ) / ((r : ℝ) + 1) := by
  have h (i : I) := scalarEntropySum_bounds (ρ.weights_nonneg i)
    (show ρ.weights i ≤ 1 from (single_le_sum (f := ρ.weights)
      (fun j _ => ρ.weights_nonneg j) (mem_univ i)).trans_eq ρ.weights_sum) r
  rw [entropySum_eq, DensityMatrix.vonNeumann, shannon, ← sum_neg_distrib, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun i _ => (h i).1, ?_⟩
  have b := sum_le_sum (s := univ) (fun i _ => (h i).2)
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one] using b

end CapacityPositivity
end
end

/- Positivity.Continuity -/
section
/-!
# Stability of strict block witnesses

All convergence statements use entrywise convergence on a fixed finite
register. In particular a convergent sequence of inputs need not have
constant rank, and the limiting state may be singular.
-/

noncomputable section
namespace CapacityPositivity
open Nonadditivity Entropy Channels
open Noncomputability.Channel
open Filter Topology

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

theorem entropySum_continuous (r : ℕ) :
    Continuous (fun A : Matrix I I ℂ => entropySum A r) := by
  unfold entropySum
  exact continuous_finsetSum _ fun k _ =>
    (Complex.continuous_re.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).pow (k + 1))).matrix_trace).div_const _

theorem entropySum_tendsto (ρ : DensityMatrix I) :
    Tendsto (entropySum ρ.matrix) atTop (𝓝 ρ.vonNeumann) := by
  have ht : Tendsto (fun n : ℕ => (Fintype.card I : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card I : ℝ))
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (entropySum_bounds ρ n).1) (fun n => (entropySum_bounds ρ n).2)
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := ρ.vonNeumann)).sub he

theorem entropy_tendsto {α : Type*} {l : Filter α} {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => (σ j).vonNeumann) l (𝓝 ρ.vonNeumann) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => (Fintype.card I : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card I : ℝ))
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have hpoly := ((entropySum_continuous r).tendsto ρ.matrix).comp h
  filter_upwards [Metric.tendsto_nhds.mp hpoly (ε/2) (half_pos hε)] with i hi
  change dist (entropySum (σ i).matrix r) (entropySum ρ.matrix r) < ε / 2 at hi
  rw [Real.dist_eq, abs_lt] at hi ⊢
  have ha := entropySum_bounds ρ r
  have hb := entropySum_bounds (σ i) r
  constructor <;> linarith

omit [DecidableEq K] in
theorem output_tendsto (N : KrausChannel I O K) {α : Type*} {l : Filter α}
    {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => (N.output (σ j)).matrix) l (𝓝 (N.output ρ).matrix) := by
  have hc : Continuous N.map := by
    unfold KrausChannel.map
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (hc.tendsto ρ.matrix).comp h

theorem coherent_tendsto (N : KrausChannel I O K) {α : Type*} {l : Filter α}
    {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => coherent N (σ j)) l (𝓝 (coherent N ρ)) :=
  (entropy_tendsto (output_tendsto N h)).sub
    (entropy_tendsto (output_tendsto N.complementary h))

end CapacityPositivity
end
end

/- Positivity.Complement -/
section
/-!
# Estimating complementary entropy without computing a dilation

Contracting a Choi matrix with the input gives a generally non-Hermitian
matrix on the receiver and reference indices. Its nonconstant trace moments
are those of the environment. A second rectangular factorization bounds
the approximation error in terms of the two dimensions available to the
algorithm, regardless of the environment dimension.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section Rectangular
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem entropySum_mul_comm (A : Matrix I J ℂ) (B : Matrix J I ℂ) (r : ℕ) :
    entropySum (A * B) r = entropySum (B * A) r := by
  have slide (k : ℕ) : B * (1 - A * B) ^ k = (1 - B * A) ^ k * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : B * (1 - A * B) = (1 - B * A) * B := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, step, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_assoc, slide, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

theorem entropySum_reindex (A : Matrix I I ℂ) (e : I ≃ J) (r : ℕ) :
    entropySum (Matrix.reindex e e A) r = entropySum A r := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  change entropySum (f A) r = _
  apply Finset.sum_congr rfl
  intro k _
  have hf : f A * (1 - f A) ^ (k+1) = f (A * (1 - A) ^ (k+1)) := by
    rw [map_mul, map_pow, map_sub, map_one]
  have ht (X : Matrix I I ℂ) : (f X).trace = X.trace := e.symm.sum_comp fun i => X i i
  rw [hf, ht]

end Rectangular

/-- The matrix entries needed to compute entropy polynomials of the environment. -/
def choiProduct (T : Channel) (X : Matrix (Fin T.input) (Fin T.input) ℂ) :
    Matrix (Fin T.output × Fin T.input) (Fin T.output × Fin T.input) ℂ :=
  Matrix.of fun p q => ∑ b, T.choi (p.2, p.1) (b, q.1) * X q.2 b

private theorem choi_sum (T : Channel) (i j : Fin T.input) (x y : Fin T.output) :
    T.choi (i,x) (j,y) = ∑ e, T.kraus.kraus e x i * star (T.kraus.kraus e y j) := by
  rw [choi, Matrix.of_apply, KrausChannel.map, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

/-- The trace formula is exact for every truncation order. -/
theorem entropySum_choiProduct (T : Channel) (ρ : DensityMatrix (Fin T.input)) (r : ℕ) :
    entropySum (choiProduct T ρ.matrix) r =
      entropySum (T.kraus.complementary.output ρ).matrixᵀ r := by
  let A : Matrix (Fin T.output × Fin T.input) (Fin T.env) ℂ :=
    Matrix.of fun p e => T.kraus.kraus e p.1 p.2
  let B : Matrix (Fin T.env) (Fin T.output × Fin T.input) ℂ :=
    Matrix.of fun e q => ∑ b, ρ.matrix q.2 b * star (T.kraus.kraus e q.1 b)
  have left : choiProduct T ρ.matrix = A * B := by
    ext p q
    simp only [choiProduct, Matrix.of_apply, choi_sum, Matrix.mul_apply, A, B,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  have right : (T.kraus.complementary.output ρ).matrixᵀ = B * A := by
    ext e f
    rw [Matrix.transpose_apply, KrausChannel.output_matrix, KrausChannel.complementary_map_entry]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Finset.sum_mul, A, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [left, right, entropySum_mul_comm]

/-- The error uses input times output dimension. Neither a Kraus table nor
an environment dimension is part of the classical description. -/
theorem complementary_bounds (T : Channel) (ρ : DensityMatrix (Fin T.input)) (r : ℕ) :
    let err := (T.kraus.complementary.output ρ).vonNeumann - entropySum (choiProduct T ρ.matrix) r
    0 ≤ err ∧ err ≤ (↑(T.output * T.input) : ℝ) / ((r : ℝ) + 1) := by
  let W := CFC.sqrt ρ.matrix
  have hs : Wᴴ = W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  have hw : W * Wᴴ = ρ.matrix := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg
  let G : Matrix (Fin T.output × Fin T.input) (Fin T.env) ℂ :=
    Matrix.of fun p e => (T.kraus.kraus e * W) p.1 p.2
  have he : (T.kraus.complementary.output ρ).matrix = (Gᴴ * G)ᵀ := by
    ext e f
    rw [KrausChannel.output_matrix, ← hw, KrausChannel.complementary_map_entry,
      ← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
    simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, G, Matrix.of_apply, mul_comm]
  have ht := (T.kraus.complementary.output ρ).normalized
  rw [he, Matrix.trace_transpose, Matrix.trace_mul_comm] at ht
  have hS : (T.kraus.complementary.output ρ).vonNeumann = (bipartiteLeft G ht).vonNeumann := by
    rw [bipartite_physical_reductions_entropy_eq]
    exact congrArg DensityMatrix.vonNeumann (DensityMatrix.ext he)
  dsimp only
  rw [hS, entropySum_choiProduct, he, Matrix.transpose_transpose, entropySum_mul_comm]
  simpa only [bipartiteLeft, Fintype.card_prod, Fintype.card_fin] using entropySum_bounds (bipartiteLeft G ht) r

end CapacityPositivity
end
end

/- Positivity.Approximation -/
section
/-!
# Computable enclosures for coherent information

The two estimates use the same rational input table. The lower estimate
subtracts the error on the reference and receiver system and the upper
one adds the error on the receiver. No environment data enters the search.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

def estimate (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  (RationalMatrix.entropySum (s.2.1, Evaluate.receiver s t) k).val -
    (RationalMatrix.entropySum (s.2.1 * s.1, Evaluate.joint s t) k).val

def lower (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k - (↑(s.2.1 * s.1) : ℝ) / ((k : ℝ) + 1)

def upper (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k + (s.2.1 : ℝ) / ((k : ℝ) + 1)

section Programs
variable {α : Type} [Primcodable α] {s : α → MatrixCode} {t : α → Table} {k : α → ℕ}

theorem estimate_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => estimate (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have hprod := Primrec.nat_mul.to_comp.comp ho hi
  have a := RationalMatrix.entropySum_rec.to_comp.comp
    (ho.pair (Evaluate.receiver_rec.to_comp.comp hs ht)) hk
  have b := RationalMatrix.entropySum_rec.to_comp.comp
    (hprod.pair (Evaluate.joint_rec.to_comp.comp hs ht)) hk
  exact Named.sub ⟨_, a, fun _ => rfl⟩ ⟨_, b, fun _ => rfl⟩

theorem lower_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => lower (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have h := Named.nat (Primrec.nat_mul.to_comp.comp ho hi)
  simpa only [lower, Nat.cast_succ] using
    (estimate_named hs ht hk).sub (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

theorem upper_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => upper (s x) (t x) (k x) := by
  have h := Named.nat (Computable.fst.comp (Computable.snd.comp hs))
  simpa only [upper, Nat.cast_succ] using
    (estimate_named hs ht hk).add (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

end Programs

variable {T : Channel} {s : MatrixCode} {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (he : Encodes s T) (hρ : ρ.matrix = matrix T.input t)

include he hρ in
theorem estimate_eq (k : ℕ) :
    estimate s t k = entropySum (T.kraus.output ρ).matrix k -
      entropySum (choiProduct T ρ.matrix) k := by
  have hj : matrix (T.output * T.input) (Evaluate.joint s t) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (choiProduct T ρ.matrix) := by
    ext a b : 1
    obtain ⟨⟨x,i⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective a
    obtain ⟨⟨y,j⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective b
    rw [Evaluate.matrix_joint he]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      choiProduct, Matrix.of_apply, hρ]
  have hm (d : ℕ) (u : Table) : (RationalMatrix.entropySum (d,u) k).val =
      entropySum (matrix d u) k := RationalMatrix.val_entropySum d u k
  rw [estimate, he.dims.1, he.dims.2, hm, hm, Evaluate.matrix_receiver he,
    ← hρ, hj, entropySum_reindex, KrausChannel.output_matrix]

include he hρ in
theorem coherent_enclosure (k : ℕ) :
    lower s t k ≤ coherent T.kraus ρ ∧ coherent T.kraus ρ ≤ upper s t k := by
  rw [lower, upper, estimate_eq he hρ, he.dims.1, he.dims.2, coherent]
  have hb := entropySum_bounds (T.kraus.output ρ) k
  rw [Fintype.card_fin] at hb
  have hc := complementary_bounds T ρ k
  dsimp only at hc
  constructor <;> linarith

include he hρ in
theorem coherent_limits :
    Tendsto (lower s t) atTop (𝓝 (coherent T.kraus ρ)) ∧
    Tendsto (upper s t) atTop (𝓝 (coherent T.kraus ρ)) := by
  have zero (d : ℕ) : Tendsto (fun k : ℕ => (d : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have hw : Tendsto (fun k => upper s t k - lower s t k) atTop (𝓝 0) := by
    simpa only [upper, lower, add_sub_sub_cancel, add_zero] using
      (zero s.2.1).add (zero (s.2.1 * s.1))
  have h := coherent_enclosure he hρ
  constructor
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).sub hw
    rw [sub_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
      (fun k => by have := (h k).2; dsimp; linarith) (fun k => (h k).1)
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).add hw
    rw [add_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun k => (h k).2) (fun k => by have := (h k).1; dsimp; linarith)

end CapacityPositivity
end
end

/- Positivity.LogTwo -/
section
/-!
# Rational upper bounds for the conversion from bits to nats

The maximally mixed qubit has entropy `log 2` in nats. Its rational matrix
allows exact evaluation of every entropy polynomial. The dimension-two
remainder bound gives a sequence of upper approximations.
-/

noncomputable section
namespace CapacityPositivity

open Filter Topology Noncomputability Nonadditivity.Entropy

def logUpper (k : ℕ) : ℝ :=
  entropySum (maximallyMixed (Fin 2)).matrix k + 2 / ((k : ℝ) + 1)

private theorem qubit_table :
    ∃ t, RationalMatrix.matrix 2 t = (maximallyMixed (Fin 2)).matrix := by
  apply (RationalMatrix.table_iff _).mpr
  intro i j
  by_cases h : i = j
  · refine ⟨1 / 2, 0, ?_⟩
    norm_num [maximallyMixed, Matrix.one_apply, h]
  · refine ⟨0, 0, ?_⟩
    norm_num [maximallyMixed, Matrix.one_apply, h]

theorem logUpper_named : Named logUpper := by
  obtain ⟨t, ht⟩ := qubit_table
  have approx : Named (entropySum (maximallyMixed (Fin 2)).matrix) := by
    refine ⟨RationalMatrix.entropySum (2,t),
      RationalMatrix.entropySum_rec.to_comp.comp (Computable.const (2,t)) Computable.id, ?_⟩
    intro k
    rw [RationalMatrix.val_entropySum, ht]
    rfl
  have error : Named (fun k : ℕ => 2 / ((k : ℝ) + 1)) := by
    refine ⟨fun k => (2,0,k), (Computable.const 2).pair
      ((Computable.const 0).pair Computable.id), ?_⟩
    intro k
    simp [Fraction.val_eq]
  exact approx.add error

theorem log_le_logUpper (k : ℕ) : Real.log 2 ≤ logUpper k := by
  have h := (entropySum_bounds (maximallyMixed (Fin 2)) k).2
  simpa [logUpper, maximallyMixed_entropy] using sub_le_iff_le_add'.mp h

theorem logUpper_tendsto : Tendsto logUpper atTop (𝓝 (Real.log 2)) := by
  have h : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  unfold logUpper
  simpa [maximallyMixed_entropy] using
    (entropySum_tendsto (maximallyMixed (Fin 2))).add h

/-- Upper approximation in the sense of exact computable rational output codes. -/
theorem exists_logUpper :
    ∃ f : ℕ → ℝ, Named f ∧ (∀ k, Real.log 2 ≤ f k) ∧ Tendsto f atTop (𝓝 (Real.log 2)) :=
  ⟨logUpper, logUpper_named, log_le_logUpper, logUpper_tendsto⟩

end CapacityPositivity
end
end

/- Positivity.QuantumSearch -/
section
/-!
# Recognition of strict lower bounds on quantum capacity

A witness consists of a block index, a matrix of Gaussian rational numbers,
and an order of truncation. The test checks that the matrix has positive
Gram trace before treating its normalized Gram matrix as a state.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

theorem strict_limit_test {x y : ℝ} {u : ℕ → ℝ} (hx : 0 ≤ x)
    (hu : ∀ k, u k ≤ y) (ht : Tendsto u atTop (𝓝 y)) :
    x * Real.log 2 < y ↔ ∃ k, x * logUpper k < u k := by
  constructor
  · intro h
    have hd := ht.sub ((tendsto_const_nhds (x := x)).mul logUpper_tendsto)
    obtain ⟨k,hk⟩ := (hd.eventually_const_lt (sub_pos.mpr h)).exists
    exact ⟨k, sub_pos.mp hk⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_logUpper k) hx) (hk.trans_le (hu k))

theorem price_named {α : Type} [Primcodable α] (r : ℚ) {n k : α → ℕ}
    (hn : Computable n) (hk : Computable k) :
    Named fun a => (r : ℝ) * (↑(n a + 1 : ℕ) : ℝ) * logUpper (k a) := by
  obtain ⟨z,hz⟩ := Fraction.rat_surjective r
  have hr : Named (fun _ : α => (r : ℝ)) :=
    ⟨_, Computable.const z, fun _ => by rw [Fraction.val, hz]⟩
  exact (hr.mul (Named.nat (Computable.succ.comp hn))).mul (logUpper_named.comp hk)

def quantumTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : Table × ℕ) : Prop :=
  0 < (Evaluate.mass (s.1,w.1)).val ∧
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 <
      lower s (Evaluate.normalize (s.1,w.1)) w.2

theorem quantumTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × Table × ℕ =>
      quantumTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × Table × ℕ
  have hs : Computable (fun z : X => z.1) := Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  exact search_and (h0.lt hm) ((price_named r hn hk).lt
    (lower_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk))

theorem quantumTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0 ↔ ∃ w, quantumTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_q_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ ρ, x * Real.log 2 < coherent T.kraus ρ) ↔ _
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨A,σ,hA,ht⟩ := exists_rational_gram_states ρ
    obtain ⟨j,hj⟩ := ((coherent_tendsto T.kraus ht).eventually_const_lt hρ).exists
    obtain ⟨t,ht'⟩ := (RationalMatrix.table_iff _).mpr (hA j).1
    have hm : (σ j).matrix = matrix T.input (Evaluate.normalize (T.input,t)) := by
      rw [Evaluate.matrix_normalize, ht']
      exact (hA j).2.2.1
    obtain ⟨k,hk⟩ := (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mp hj
    refine ⟨(t,k), ?_⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass, ht']
    exact ⟨(hA j).2.1, hk⟩
  · rintro ⟨⟨t,k⟩, hw⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass] at hw
    let ρ := gramState (matrix T.input t) hw.1
    have hm : ρ.matrix = matrix T.input (Evaluate.normalize (T.input,t)) :=
      (Evaluate.matrix_normalize T.input t).symm
    exact ⟨ρ, (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mpr ⟨k, hw.2⟩⟩

/-- Semidecision for the strict quantum threshold, on every valid input code. -/
theorem recognizable_quantum (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.Q) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0)
    (quantumTest r) (quantumTest_computable r) (fun T => quantum_blocks T r)
    (fun _ _ n h => quantumTest_iff h hr n)

end CapacityPositivity
end
end

/- Positivity.PrivateWitness -/
section
/-!
# Strict private-information witnesses with rational factors

The mean input is fixed by the probabilities and signal states. In particular
it cannot be chosen independently when testing the strict inequality.
-/

noncomputable section
namespace CapacityPositivity

open Nonadditivity Entropy Channels StateEnsembles
open Noncomputability.Channel
open Filter Topology Matrix

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

/-- Signals with a probability law given over the rationals. -/
def rationalSignals {m : ℕ} (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (σ : Fin m → DensityMatrix I) : Signals I where
  size := m
  weight i := p i
  weight_nonneg i := by exact_mod_cast hp i
  weight_sum := by exact_mod_cast hs
  state := σ
  state_mem _ := Set.mem_univ _

theorem rationalSignals_average {m : ℕ} (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (σ : Fin m → DensityMatrix I) :
    (rationalSignals p hp hs σ).average.matrix = ∑ i, (p i : ℂ) • (σ i).matrix := by
  change (∑ i, ((p i : ℝ) : ℂ) • (σ i).matrix) = _
  simp only [Complex.ofReal_ratCast]

/-- One can search using a finite rational probability vector and a finite
list of Gaussian-rational Gram factors. The original number of labels
suffices and the average input has the specified matrix. -/
theorem private_witness_iff (N : KrausChannel I O K) (x : ℝ) :
    (∃ e : Signals I, x < privateDifference N e) ↔
      ∃ (m : ℕ) (p : Fin m → ℚ) (A : Fin m → Matrix I I ℂ)
        (σ : Fin m → DensityMatrix I) (ρ : DensityMatrix I),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, RationalEntries (A i) ∧ 0 < (A i * (A i)ᴴ).trace.re ∧
          (σ i).matrix = ((((A i * (A i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A i * (A i)ᴴ) ∧
          RationalEntries (σ i).matrix) ∧
        ρ.matrix = ∑ i, (p i : ℂ) • (σ i).matrix ∧
        x < coherent N ρ - ∑ i, (p i : ℝ) * coherent N (σ i) := by
  constructor
  · rintro ⟨e, hx⟩
    obtain ⟨p, A, σ, hp, hs, hA, hpt, hσ, hρ⟩ :=
      exists_rational_ensembles e.weight e.weight_nonneg e.weight_sum e.state
    let f (n : ℕ) := rationalSignals (p n) (hp n) (hs n) (σ n)
    have hmean : Tendsto (fun n => (f n).average.matrix) atTop (𝓝 e.average.matrix) := by
      simp only [f, rationalSignals_average]
      exact hρ
    have hsum : Tendsto (fun n => ∑ i, (p n i : ℝ) * coherent N (σ n i)) atTop
        (𝓝 (∑ i, e.weight i * coherent N (e.state i))) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact (hpt i).mul (coherent_tendsto N (hσ i))
    rw [privateDifference_eq] at hx
    obtain ⟨n, hn⟩ := (((coherent_tendsto N hmean).sub hsum).eventually_const_lt hx).exists
    exact ⟨e.size, p n, A n, σ n, (f n).average, hp n, hs n, hA n,
      rationalSignals_average _ _ _ _, hn⟩
  · rintro ⟨m, p, A, σ, ρ, hp, hs, _, hρ, hx⟩
    let e := rationalSignals p hp hs σ
    have he : e.average = ρ := DensityMatrix.ext
      ((rationalSignals_average p hp hs σ).trans hρ.symm)
    refine ⟨e, ?_⟩
    rw [privateDifference_eq, he]
    exact hx

end CapacityPositivity
end
end

/- Positivity.EnsembleCode -/
section
/-!
# Codes for finite input ensembles

A list entry encodes a probability and a rational Gram factor. Exact fraction
arithmetic suffices to check the probability law, all the normalization
denominators and every entry of the mean input.
-/

namespace CapacityPositivity.EnsembleCode

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open RationalMatrix Evaluate

abbrev Code := List (Fraction × Table)

def item (c : Code) (i : ℕ) : Fraction × Table := c.getD i ((0,0,0), [])

theorem item_get (c : Code) (i : Fin c.length) : item c i = c.get i := by
  simp [item, List.getD_eq_getElem?_getD, i.isLt]

/-- A valid code has a probability law and every Gram factor has positive mass. -/
def Valid (n : ℕ) (c : Code) : Prop :=
  (∀ t ∈ c, 0 ≤ t.1.val ∧ 0 < (mass (n, t.2)).val) ∧
  (∑ i : Fin c.length, (c.get i).1.val) = 1

private def weightTotal (c : Code) : Fraction :=
  (total c.length fun k => real (item c k).1).1

private theorem val_weightTotal (c : Code) :
    (weightTotal c).val = ∑ i : Fin c.length, (c.get i).1.val := by
  have h := congrArg Complex.re (eval_total c.length (fun k => real (item c k).1))
  simp only [Complex.re_sum, eval_real, Complex.ofReal_re, item_get] at h
  exact h

/-- The exact finite table of the mean input. -/
def average (n : ℕ) (c : Code) : Table :=
  pack n fun i j => total c.length fun k =>
    mul (real (item c k).1) (entry (Evaluate.normalize (n, (item c k).2)) i j)

theorem matrix_average (n : ℕ) (c : Code) :
    matrix n (average n c) =
      ∑ i : Fin c.length, ((c.get i).1.val : ℂ) •
        matrix n (Evaluate.normalize (n, (c.get i).2)) := by
  ext i j : 1
  simp only [average, matrix, Matrix.of_apply, entry_pack, eval_total, item_get, eval_mul,
    eval_real, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

section
open Primrec

theorem item_rec : Primrec₂ item := list_getD _

private theorem weightTotal_rec : Primrec weightTotal := by
  unfold weightTotal
  refine Primrec.comp fst ?_
  refine total_rec list_length ?_
  exact (real_rec.comp (fst.comp (item_rec.comp fst snd))).to₂

theorem valid_rec : PrimrecRel Valid := by
  have hz : Fraction.val (0,0,0) = 0 := by simp [Fraction.val_eq]
  have ho : Fraction.val (1,0,0) = 1 := by simp [Fraction.val_eq]
  have ok : PrimrecRel (fun (t : Fraction × Table) (n : ℕ) =>
      0 ≤ t.1.val ∧ 0 < (mass (n, t.2)).val) := by
    change PrimrecPred fun z : (Fraction × Table) × ℕ =>
      0 ≤ z.1.1.val ∧ 0 < (mass (z.2, z.1.2)).val
    refine ((Fraction.lt_rec.comp (fst.comp fst) (const (0,0,0))).not.and
      (Fraction.lt_rec.comp (const (0,0,0)) (mass_rec.comp (snd.pair (snd.comp fst))))).of_eq ?_
    intro z
    rw [hz, not_lt]
  have unit : PrimrecPred (fun c : Code => (∑ i : Fin c.length, (c.get i).1.val) = 1) := by
    refine ((Fraction.lt_rec.comp weightTotal_rec (const (1,0,0))).not.and
      (Fraction.lt_rec.comp (const (1,0,0)) weightTotal_rec).not).of_eq ?_
    intro c
    rw [ho, not_lt, not_lt, val_weightTotal, and_comm, le_antisymm_iff]
  exact (ok.forall_mem_list.comp snd fst).and (unit.comp snd)

theorem average_rec : Primrec₂ average := by
  change Primrec fun z : ℕ × Code => average z.1 z.2
  unfold average
  refine pack_rec fst ?_
  let B := ((ℕ × Code) × ℕ) × ℕ
  have hn : Primrec fun z : B => z.1.1.1 := fst.comp (fst.comp fst)
  have hc : Primrec fun z : B => z.1.1.2 := snd.comp (fst.comp fst)
  refine total_rec (list_length.comp hc) ?_
  have hi := item_rec.comp (hc.comp fst) (snd (α := B) (β := ℕ))
  exact (mul_rec.comp (real_rec.comp (fst.comp hi))
    (entry_rec (normalize_rec.comp ((hn.comp fst).pair (snd.comp hi)))
      (snd.comp (fst.comp fst)) (snd.comp fst))).to₂

end

variable {n : ℕ} {c : Code}

/-- Every accepted code supplies actual states for the entries and their mean. -/
theorem valid_states (hc : Valid n c) :
    ∃ (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
      (∀ i, (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2))) ∧
      ρ.matrix = matrix n (average n c) := by
  have hp (i : Fin c.length) := (hc.1 _ (c.get_mem i)).1
  have hm (i : Fin c.length) := (hc.1 _ (c.get_mem i)).2
  simp only [val_mass] at hm
  let σ (i : Fin c.length) := gramState (matrix n (c.get i).2) (hm i)
  have hσ (i : Fin c.length) : (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2)) :=
    (matrix_normalize _ _).symm
  refine ⟨σ, DensityMatrix.mixture (fun i => (c.get i).1.val) hp hc.2 σ, hσ, ?_⟩
  simp only [DensityMatrix.mixture_matrix, matrix_average, hσ]

private theorem list_of_signals {m : ℕ} (f : Fin m → Fraction × Table) :
    ∃ (c : Code) (h : c.length = m), ∀ i, c.get i = f (Fin.cast h i) :=
  ⟨List.ofFn f, List.length_ofFn, List.get_ofFn f⟩

variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]

/-- A single finite code captures every strict private-information witness. -/
theorem private_code_iff (N : KrausChannel (Fin n) O K) (x : ℝ) :
    (∃ e : Signals (Fin n), x < privateDifference N e) ↔
      ∃ (c : Code) (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
        Valid n c ∧ (∀ i, (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2))) ∧
        ρ.matrix = matrix n (average n c) ∧
        x < coherent N ρ - ∑ i, (c.get i).1.val * coherent N (σ i) := by
  rw [private_witness_iff]
  constructor
  · rintro ⟨m, p, A, σ, ρ, hp, hs, hA, hρ, hx⟩
    choose w hw using fun i => Fraction.rat_surjective (p i)
    choose t ht using fun i => (table_iff (A i)).mpr (hA i).1
    obtain ⟨c, hlen, hget⟩ := list_of_signals (fun i => (w i, t i))
    subst m
    have hw' (i : Fin c.length) : (c.get i).1.val = (p i : ℝ) := by
      rw [hget]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hw i)
    have ht' (i : Fin c.length) : matrix n (c.get i).2 = A i := by rw [hget]; exact ht i
    have hσ (i : Fin c.length) : (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2)) := by
      rw [matrix_normalize, ht']
      exact (hA i).2.2.1
    refine ⟨c, σ, ρ, ⟨?_, ?_⟩, hσ, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      rw [hw', val_mass, ht']
      exact ⟨Rat.cast_nonneg.mpr (hp i), (hA i).2.1⟩
    · simp only [hw', ← Rat.cast_sum, hs, Rat.cast_one]
    · rw [matrix_average, hρ]
      simp only [hw', Complex.ofReal_ratCast, ← hσ]
    · simpa only [hw'] using hx
  · rintro ⟨c, σ, ρ, hc, hσ, hρ, hx⟩
    refine ⟨c.length, fun i => (c.get i).1.rat, fun i => matrix n (c.get i).2,
      σ, ρ, ?_, ?_, ?_, ?_, hx⟩
    · intro i
      exact Rat.cast_nonneg.mp (hc.1 _ (c.get_mem i)).1
    · have h := hc.2
      rw [show (∑ i : Fin c.length, (c.get i).1.val) =
        ((∑ i : Fin c.length, (c.get i).1.rat : ℚ) : ℝ) by simp [Fraction.val]] at h
      exact_mod_cast h
    · intro i
      refine ⟨(table_iff _).mp ⟨_, rfl⟩, ?_, (hσ i).trans (matrix_normalize _ _),
        (table_iff _).mp ⟨_, (hσ i).symm⟩⟩
      rw [← val_mass]
      exact (hc.1 _ (c.get_mem i)).2
    · rw [hρ, matrix_average]
      simp only [hσ, Fraction.val, Complex.ofReal_ratCast]

open scoped Matrix in
/-- A uniform procedure validates the code and computes all state tables
used to test the strict threshold. -/
theorem primitive_private_witness :
    ∃ (ok : ℕ → Code → Prop) (f : Input → Table) (avg : ℕ → Code → Table),
      PrimrecRel ok ∧ Primrec f ∧ Primrec₂ avg ∧
      (∀ n c, ok n c ↔
        (∀ t ∈ c, 0 ≤ t.1.val ∧ 0 < (matrix n t.2 * (matrix n t.2)ᴴ).trace.re) ∧
          (∑ i : Fin c.length, (c.get i).1.val) = 1) ∧
      (∀ n t, matrix n (f (n,t)) =
        ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ)) ∧
      (∀ n c, matrix n (avg n c) =
        ∑ i : Fin c.length, ((c.get i).1.val : ℂ) • matrix n (f (n, (c.get i).2))) ∧
      (∀ n c, ok n c →
        ∃ (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
          (∀ i, (σ i).matrix = matrix n (f (n, (c.get i).2))) ∧
          ρ.matrix = matrix n (avg n c)) ∧
      ∀ (n : ℕ) {R E : Type} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
        (N : KrausChannel (Fin n) R E) (x : ℝ),
        (∃ e : Signals (Fin n), x < privateDifference N e) ↔
          ∃ (c : Code) (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
            ok n c ∧ (∀ i, (σ i).matrix = matrix n (f (n, (c.get i).2))) ∧
            ρ.matrix = matrix n (avg n c) ∧
            x < coherent N ρ - ∑ i, (c.get i).1.val * coherent N (σ i) := by
  refine ⟨Valid, Evaluate.normalize, average, valid_rec, normalize_rec, average_rec, ?_,
    matrix_normalize, matrix_average, fun _ _ hc => valid_states hc, ?_⟩
  · intro n c
    simp only [Valid, val_mass]
  · intro n R E _ _ _ _ N x
    exact private_code_iff N x

end CapacityPositivity.EnsembleCode
end

/- Positivity.PrivateSearch -/
section
/-!
# Recognition of strict lower bounds on private capacity

The search uses one ensemble code and one truncation order. A lower bound
on coherent information at the mean input is reduced by a weighted sum of
upper bounds at the signals. The validity check certifies the nonnegative
weights needed to preserve the direction of the inequalities.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy
open RationalMatrix (matrix)
open EnsembleCode
open Filter Topology

/-- Lower bound on the private difference for a valid ensemble. -/
def privateLower (s : MatrixCode) (c : EnsembleCode.Code) (k : ℕ) : ℝ :=
  lower s (average s.1 c) k -
    ∑ i : Fin c.length, (c.get i).1.val * upper s (Evaluate.normalize (s.1, (c.get i).2)) k

theorem privateLower_named {α : Type} [Primcodable α]
    {s : α → MatrixCode} {c : α → EnsembleCode.Code} {k : α → ℕ}
    (hs : Computable s) (hc : Computable c) (hk : Computable k) :
    Named fun a => privateLower (s a) (c a) (k a) := by
  have hd := Computable.fst.comp hs
  have hm := lower_named hs (average_rec.to_comp.comp hd hc) hk
  have hi : Computable (fun z : α × ℕ => item (c z.1) z.2) :=
    item_rec.to_comp.comp (hc.comp Computable.fst) Computable.snd
  have hp : Named (fun z : α × ℕ => (item (c z.1) z.2).1.val) :=
    ⟨_, Computable.fst.comp hi, fun _ => rfl⟩
  have ht := Evaluate.normalize_rec.to_comp.comp
    ((hd.comp Computable.fst).pair (Computable.snd.comp hi))
  have hu := upper_named (hs.comp Computable.fst) ht (hk.comp Computable.fst)
  have hsum := Named.finSum (Primrec.list_length.to_comp.comp hc) (hp.mul hu)
  simpa only [privateLower, item_get] using hm.sub hsum

/-- An exact finite test on the supplied Choi table and the coded ensemble. -/
def privateTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : EnsembleCode.Code × ℕ) : Prop :=
  Valid s.1 w.1 ∧ (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 < privateLower s w.1 w.2

theorem privateTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × EnsembleCode.Code × ℕ =>
      privateTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × EnsembleCode.Code × ℕ
  have hs : Primrec (fun z : X => z.1) := Primrec.fst
  have hn : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
  have hc := Primrec.fst.comp hw
  have hk := (Primrec.snd.comp hw).to_comp
  have hv := (valid_rec.comp (Primrec.fst.comp hs) hc).computablePred
  exact search_and hv ((price_named r hn.to_comp hk).lt (privateLower_named hs.to_comp hc.to_comp hk))

private theorem private_limit_test {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {x : ℝ} (hx : 0 ≤ x) {c : EnsembleCode.Code} (hc : Valid T.input c)
    {σ : Fin c.length → DensityMatrix (Fin T.input)} {ρ : DensityMatrix (Fin T.input)}
    (hσ : ∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)))
    (hρ : ρ.matrix = matrix T.input (average T.input c)) :
    x * Real.log 2 < coherent T.kraus ρ - ∑ i, (c.get i).1.val * coherent T.kraus (σ i) ↔
      ∃ k, x * logUpper k < privateLower s c k := by
  apply strict_limit_test hx
  · intro k
    rw [privateLower, he.dims.1]
    refine sub_le_sub (coherent_enclosure he hρ k).1 (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (coherent_enclosure he (hσ i) k).2 (hc.1 _ (c.get_mem i)).1
  · unfold privateLower
    rw [he.dims.1]
    refine (coherent_limits he hρ).1.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
    exact tendsto_const_nhds.mul (coherent_limits he (hσ i)).2

/-- The test succeeds at some truncation order exactly for a strict block witness. -/
theorem privateTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0 ↔ ∃ w, privateTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_p_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ e, x * Real.log 2 < privateDifference T.kraus e) ↔ _
  rw [private_code_iff]
  constructor
  · rintro ⟨c, σ, ρ, hc, hσ, hρ, h⟩
    obtain ⟨k, hk⟩ := (private_limit_test he hx hc hσ hρ).mp h
    exact ⟨(c,k), by simpa only [he.dims.1] using hc, hk⟩
  · rintro ⟨⟨c,k⟩, hw⟩
    have hc : Valid T.input c := by simpa only [he.dims.1] using hw.1
    obtain ⟨σ, ρ, hσ, hρ⟩ := valid_states hc
    exact ⟨c, σ, ρ, hc, hσ, hρ, (private_limit_test he hx hc hσ hρ).mpr ⟨k, hw.2⟩⟩

/-- Semidecision of a strict private threshold on every valid channel description. -/
theorem recognizable_private (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.P) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0)
    (privateTest r) (privateTest_computable r) (fun T => private_blocks T r)
    (fun _ _ n h => privateTest_iff h hr n)

end CapacityPositivity
end
end


