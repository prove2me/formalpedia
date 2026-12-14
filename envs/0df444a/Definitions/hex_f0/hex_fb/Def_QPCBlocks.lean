-- Prove2me | Definitions.hex_f0.hex_fb.Def_QPCBlocks
-- name    : QPCBlocks
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:35:14.25689+00:00
-- url     : https://prove2.me/theorems/f0fb03a8-97f3-52b1-8291-faa69321a44a
-- title:
--   Tensor powers and channel information
-- statement:
--   The normalized block quantities are invariant under changes of basis labels. The tensor product laws give the regularization limits and identify the effect of grouping successive channel uses into a single input. The same grouping acts computably on rational Choi codes.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Nonadditivity.ConditionalStates, Nonadditivity.ConjugateChannel, Nonadditivity.HolevoTensorSuperadditivity, Nonadditivity.HolevoRateLimit, Noncomputability.Channels.

import Definitions.hex_c4.hex_70.Def_QPCProblem
import Mathlib.Analysis.Subadditive

/- Nonadditivity.ConditionalStates -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-! # Normalizing subnormalized positive states

Zero-probability branches are handled explicitly. This is the matrix
decomposition needed when a classical input register is measured.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_real (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) = A.trace := by
  exact (Complex.eq_re_of_ofReal_le hA.trace_nonneg).symm

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_re_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- Conditional state of a positive matrix, with an arbitrary fixed state on
the zero-probability branch. -/
def normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : DensityMatrix ι :=
  if h : A.trace.re = 0 then maximallyMixed ι else
    { matrix := (((A.trace.re)⁻¹ : ℝ) : ℂ) • A
      positive := hA.smul (by exact_mod_cast inv_nonneg.mpr (positive_trace_re_nonneg A hA))
      normalized := by
        rw [Matrix.trace_smul, smul_eq_mul, ← positive_trace_real A hA]
        simp only [Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
          Complex.ofReal_one] }

/-- Renormalization exactly recovers the original positive matrix, including
the zero-trace case. -/
theorem trace_smul_normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) • (normalizePositive A hA).matrix = A := by
  by_cases h : A.trace.re = 0
  · have hz : A.trace = 0 := by rw [← positive_trace_real A hA, h]; simp
    have hzero := hA.trace_eq_zero_iff.mp hz
    simp [hzero]
  · simp only [normalizePositive, dif_neg h, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

end Nonadditivity.Entropy
end
end

/- Nonadditivity.ConjugateChannel -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open scoped Matrix ComplexOrder
open Nonadditivity.Entropy

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
@[ext] theorem ext {T S : KrausChannel ι ο κ} (h : T.kraus = S.kraus) : T = S := by
  cases T
  cases S
  cases h
  rfl
end Nonadditivity.Channels.KrausChannel
end
end

/- Nonadditivity.HolevoTensorSuperadditivity -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

/-- The independent product of two actual channel-output ensembles. -/
def productEnsemble (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    StateEnsembles.Ensemble (T.tensor S).outputs :=
  StateEnsembles.Ensemble.ofFinite (fun ab : Fin e.size × Fin f.size =>
    e.weight ab.1 * f.weight ab.2)
    (fun ab => mul_nonneg (e.weight_nonneg _) (f.weight_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum,
      e.weight_sum, f.weight_sum])
    (fun ab => (e.state ab.1).tensor (f.state ab.2))
    (fun ab => by
      obtain ⟨ρ, hρ⟩ := e.state_mem ab.1
      obtain ⟨σ, hσ⟩ := f.state_mem ab.2
      exact ⟨ρ.tensor σ, by rw [tensor_output, hρ, hσ]⟩)

theorem productEnsemble_average (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).average = e.average.tensor f.average := by
  unfold productEnsemble
  rw [StateEnsembles.Ensemble.ofFinite_average]
  apply DensityMatrix.ext
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [DensityMatrix.mixture_matrix, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply,
    StateEnsembles.Ensemble.average, smul_eq_mul, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The information of the product ensemble is the sum of the two informations. -/
theorem productEnsemble_information (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).information = e.information + f.information := by
  have hw : (∑ ab : Fin e.size × Fin f.size,
      (e.weight ab.1 * f.weight ab.2) *
        ((e.state ab.1).vonNeumann + (f.state ab.2).vonNeumann)) =
      (∑ a, e.weight a * (e.state a).vonNeumann) +
        (∑ b, f.weight b * (f.state b).vonNeumann) := by
    simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ a b, (e.weight a * f.weight b) * (e.state a).vonNeumann =
          (e.weight a * (e.state a).vonNeumann) * f.weight b by intros; ring]
      simp [← Finset.mul_sum, f.weight_sum]
    · simp_rw [mul_assoc]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, e.weight_sum, one_mul]
  have ha := productEnsemble_average T S e f
  unfold productEnsemble at ha ⊢
  rw [StateEnsembles.Ensemble.ofFinite_average] at ha
  rw [StateEnsembles.Ensemble.ofFinite_information, ha, DensityMatrix.tensor_entropy]
  simp_rw [DensityMatrix.tensor_entropy]
  rw [hw]
  unfold StateEnsembles.Ensemble.information
  ring
end Channels.KrausChannel
end Nonadditivity
end
end

/- Nonadditivity.HolevoRateLimit -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Entropy Channels Channels.KrausChannel ActualConsequences
open Filter Topology
open scoped Kronecker Matrix

universe u

/-- Split a positive tensor chain into two positive blocks. -/
def positiveTensorSplit (ι : Type u) (m : ℕ) : (n : ℕ) →
    PositiveTensorIndex ι (m + n + 1) ≃
      PositiveTensorIndex ι m × PositiveTensorIndex ι n
  | 0 => Equiv.refl _
  | n + 1 => ((positiveTensorSplit ι m n).prodCongr (Equiv.refl ι)).trans
      (Equiv.prodAssoc _ _ _)

variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- The concrete Kraus coefficients regroup under the tensor split. -/
theorem positiveTensorSplit_kraus (T : KrausChannel ι ο κ) (m n : ℕ)
    (k : PositiveTensorIndex κ (m + n + 1))
    (a : PositiveTensorIndex ο (m + n + 1))
    (b : PositiveTensorIndex ι (m + n + 1)) :
    (positiveTensorPower T (m + n + 1)).kraus k a b =
      ((positiveTensorPower T m).tensor (positiveTensorPower T n)).kraus
        (positiveTensorSplit κ m n k) (positiveTensorSplit ο m n a)
        (positiveTensorSplit ι m n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower T (m + n + 1)).kraus k.1 a.1 b.1 *
      T.kraus k.2 a.2 b.2 = _
    rw [ih]
    simp only [tensor, Matrix.kroneckerMap_apply, positiveTensorSplit,
      positiveTensorPower]
    exact mul_assoc _ _ _
end Nonadditivity.RegularizedHolevo
end
end

/- Noncomputability.Channels -/
section
noncomputable section
namespace Noncomputability
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
namespace Channel
open scoped ComplexOrder

section Block

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ] [DecidableEq κ]

variable (N : KrausChannel ι ο κ)

omit [DecidableEq κ] in
theorem average_image (e : Signals ι) :
    (imageEnsemble N e).average = N.output e.average := by
  apply DensityMatrix.ext
  change (∑ i, (e.weight i : ℂ) • N.linearMap (e.state i).matrix) =
    N.linearMap (∑ i, (e.weight i : ℂ) • (e.state i).matrix)
  rw [map_sum]
  simp only [map_smul]

theorem privateDifference_eq (e : Signals ι) :
    privateDifference N e = coherent N e.average -
      ∑ i, e.weight i * coherent N (e.state i) := by
  unfold privateDifference Ensemble.information
  rw [average_image, average_image]
  simp only [coherent, imageEnsemble, mul_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _

omit [DecidableEq κ] in
theorem image_nonneg (e : Signals ι) : 0 ≤ (imageEnsemble N e).information := by
  let y := imageEnsemble N e
  exact sub_nonneg.mpr (EntropyMixtures.densityMatrix_mixture_entropy_concave
    y.weight y.weight_nonneg y.weight_sum y.state)

theorem privateDifference_le [Nonempty ο] (e : Signals ι) :
    privateDifference N e ≤ N.holevo := by
  apply le_trans (sub_le_self _ (image_nonneg N.complementary e))
  exact le_csSup (information_bddAbove N.outputs) ⟨imageEnsemble N e, rfl⟩

/-- The spectral ensemble is indexed by the entire block input basis.
Its members need not be product vectors across uses. -/
def eigenstate (ρ : DensityMatrix ι) (i : ι) : DensityMatrix ι :=
  pureState (fun j => (ρ.positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) j i)
    (EntropyMixtures.unitaryWeights_col_sum ρ.positive.isHermitian.eigenvectorUnitary i)

def spectralSignals (ρ : DensityMatrix ι) : Signals ι :=
  Ensemble.ofFinite ρ.weights ρ.weights_nonneg ρ.weights_sum (eigenstate ρ)
    (fun _ => Set.mem_univ _)

theorem spectral_average (ρ : DensityMatrix ι) : (spectralSignals ρ).average = ρ := by
  unfold spectralSignals
  rw [Ensemble.ofFinite_average]
  apply DensityMatrix.ext
  ext i j
  rw [DensityMatrix.mixture_matrix, Matrix.sum_apply,
      EntropyMixtures.densityMatrix_spectral_entry ρ i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply, eigenstate, pureState, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  ring

/-- A pure decomposition of the given input realizes its coherent information. -/
theorem privateDifference_spectral (ρ : DensityMatrix ι) :
    privateDifference N (spectralSignals ρ) = coherent N ρ := by
  rw [privateDifference_eq, spectral_average]
  have h (i : ι) : coherent N (eigenstate ρ i) = 0 :=
    sub_eq_zero.mpr (N.pure_output_complementary_entropy_eq _ _)
  simp only [spectralSignals, Ensemble.ofFinite, Function.comp_apply, h, mul_zero,
    Finset.sum_const_zero, sub_zero]

theorem privateInfo_le_holevo [Nonempty ι] [Nonempty ο] : privateInfo N ≤ N.holevo := by
  have e := spectralSignals (maximallyMixed ι)
  refine csSup_le ?_ ?_
  · exact ⟨_, e, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact privateDifference_le N s

theorem private_bdd [Nonempty ο] : BddAbove (Set.range (privateDifference N)) := by
  refine ⟨N.holevo, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact privateDifference_le N s

theorem coherent_le_privateInfo [Nonempty ο] (ρ : DensityMatrix ι) :
    coherent N ρ ≤ privateInfo N :=
  le_csSup (private_bdd N) ⟨spectralSignals ρ, privateDifference_spectral N ρ⟩

theorem quantumInfo_le_privateInfo [Nonempty ι] [Nonempty ο] :
    quantumInfo N ≤ privateInfo N := by
  refine csSup_le ?_ ?_
  · exact ⟨_, maximallyMixed ι, rfl⟩
  rintro _ ⟨ρ, rfl⟩
  exact coherent_le_privateInfo N ρ

theorem coherent_le_quantumInfo [Nonempty ο] (ρ : DensityMatrix ι) :
    coherent N ρ ≤ quantumInfo N := by
  refine le_csSup ?_ ⟨ρ, rfl⟩
  refine ⟨privateInfo N, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact coherent_le_privateInfo N σ

theorem quantumInfo_nonneg [Nonempty ι] [Nonempty ο] : 0 ≤ quantumInfo N := by
  let i := Classical.arbitrary ι
  have h := coherent_le_quantumInfo N (eigenstate (maximallyMixed ι) i)
  unfold coherent eigenstate at h
  erw [N.pure_output_complementary_entropy_eq, sub_self] at h
  exact h

end Block

variable (T : Channel)

theorem q_le_p (n : ℕ) : T.q n ≤ T.p n := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero T.output := ⟨T.output_pos.ne'⟩
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (quantumInfo_le_privateInfo _) Scalar.log_two_pos.le)
    (by positivity)

theorem p_le_c (n : ℕ) : T.p n ≤ T.c n := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero T.output := ⟨T.output_pos.ne'⟩
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (privateInfo_le_holevo _) Scalar.log_two_pos.le)
    (by positivity)

theorem c_le_log_output (n : ℕ) : T.c n ≤ Scalar.log2 T.output := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero T.output := ⟨T.output_pos.ne'⟩
  simpa only [Fintype.card_fin] using! normalizedPowerHolevo_le T.kraus n

theorem c_le_C (n : ℕ) : T.c n ≤ T.C := by
  refine le_csSup ?_ ⟨n, rfl⟩
  refine ⟨Scalar.log2 T.output, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact T.c_le_log_output j

theorem p_le_P (n : ℕ) : T.p n ≤ T.P := by
  refine le_csSup ?_ ⟨n, rfl⟩
  refine ⟨T.C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (T.p_le_c j).trans (T.c_le_C j)

theorem q_le_Q (n : ℕ) : T.q n ≤ T.Q := by
  refine le_csSup ?_ ⟨n, rfl⟩
  refine ⟨T.P, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (T.q_le_p j).trans (T.p_le_P j)

theorem Q_le_P : T.Q ≤ T.P := by
  refine csSup_le (Set.range_nonempty T.q) ?_
  rintro _ ⟨j, rfl⟩
  exact (T.q_le_p j).trans (T.p_le_P j)

theorem q_nonneg (n : ℕ) : 0 ≤ T.q n := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero T.output := ⟨T.output_pos.ne'⟩
  exact div_nonneg (div_nonneg (quantumInfo_nonneg _) Scalar.log_two_pos.le) (by positivity)
end Channel
end Noncomputability
end
end

/- Noncomputability.PowerModel -/
section
/-! # Tensor powers in lexicographic coordinates -/

namespace Noncomputability.Channel
open Nonadditivity RegularizedHolevo

/-- Lexicographic radix-d encoding of the r+1 copies of a basis.
The newest coordinate is the least significant digit. -/
def flatten (d : ℕ) : (r : ℕ) → PositiveTensorIndex (Fin d) r ≃ Fin (d^(r+1))
  | 0 => finCongr (pow_one d).symm
  | r+1 => (((flatten d r).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv).trans
      (finCongr (pow_succ d (r+1)).symm)

@[simp] theorem flatten_zero (d : ℕ) (i : Fin d) :
    (flatten d 0 i).val = i.val := rfl

@[simp] theorem flatten_succ (d r : ℕ) (x : PositiveTensorIndex (Fin d) r) (i : Fin d) :
    (flatten d (r+1) (x,i)).val = i.val + d * (flatten d r x).val := rfl

noncomputable section

variable (T : Channel)

/-- A channel whose single use is r+1 parallel uses of T. -/
def power (r : ℕ) : Channel where
  input := T.input^(r+1)
  output := T.output^(r+1)
  env := T.env^(r+1)
  input_pos := pow_pos T.input_pos _
  output_pos := pow_pos T.output_pos _
  kraus := ((positiveTensorPower T.kraus r).reindex (flatten _ r) (flatten _ r)).reindexKraus
    (flatten _ r)

theorem power_dim (r : ℕ) : (T.power r).dim = T.dim^(r+1) := by
  unfold dim power
  dsimp
  rcases le_total T.input T.output with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h _)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h _)]

end
end Noncomputability.Channel
end

/- Noncomputability.ChoiPower -/
section
/-!
# Computing exact Choi descriptions of positive tensor powers

The algorithm operates entirely on natural numbers and finite lists. Each
new radix digit is the last tensor factor. The proof compares its entries
with the reindexed Kraus channel on every matrix unit, including off-diagonal
ones. The algorithm takes no Kraus or complementary-channel data.
-/

namespace Noncomputability

namespace Fraction

/-- Multiplication of signed fractions without cancellation or gcd. -/
def times (x y : Fraction) : Fraction :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, x.2.2 * (y.2.2 + 1) + y.2.2)

theorem rat_times (x y : Fraction) : (x.times y).rat = x.rat * y.rat := by
  simp only [rat, times, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

open Primrec in
theorem times_rec : Primrec₂ times := by
  have a : Primrec (fun x : Fraction => x.1) := fst
  have b : Primrec (fun x : Fraction => x.2.1) := fst.comp snd
  have c : Primrec (fun x : Fraction => x.2.2) := snd.comp snd
  exact (nat_add.comp (nat_mul.comp (a.comp fst) (a.comp snd))
      (nat_mul.comp (b.comp fst) (b.comp snd))).pair
    ((nat_add.comp (nat_mul.comp (a.comp fst) (b.comp snd))
      (nat_mul.comp (b.comp fst) (a.comp snd))).pair
    (nat_add.comp (nat_mul.comp (c.comp fst) (succ.comp (c.comp snd))) (c.comp snd)))

end Fraction

namespace MatrixCode

/-- Default values outside the table make the code transformation total. -/
def entry (s : MatrixCode) (i x j y : ℕ) : Fraction :=
  ((((s.2.2.getD i []).getD x []).getD j []).getD y (0, 0, 0))

def pack (d e : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Fraction) : MatrixCode :=
  (d, e, (List.range d).map fun i => (List.range e).map fun x =>
    (List.range d).map fun j => (List.range e).map fun y => f i x j y)

def tensor (s t : MatrixCode) : MatrixCode :=
  pack (s.1 * t.1) (s.2.1 * t.2.1) fun i x j y =>
    (s.entry (i / t.1) (x / t.2.1) (j / t.1) (y / t.2.1)).times
      (t.entry (i % t.1) (x % t.2.1) (j % t.1) (y % t.2.1))

/-- At index zero a single use is requested. -/
def power (s : MatrixCode) (r : ℕ) : MatrixCode :=
  Nat.rec (motive := fun _ => MatrixCode) s (fun _ u => tensor u s) r

section
open Primrec

variable {α : Type} [Primcodable α]

theorem entry_rec {s : α → MatrixCode} {i x j y : α → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hx : Primrec x) (hj : Primrec j) (hy : Primrec y) :
    Primrec fun a => (s a).entry (i a) (x a) (j a) (y a) :=
  (list_getD (0, 0, 0)).comp
    ((list_getD []).comp
      ((list_getD []).comp
        ((list_getD []).comp (snd.comp (snd.comp hs)) hi) hx) hj) hy

theorem pack_rec {d e : α → ℕ} {f : α → ℕ → ℕ → ℕ → ℕ → Fraction}
    (hd : Primrec d) (he : Primrec e)
    (hf : Primrec fun a : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      f a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2) :
    Primrec fun a => pack (d a) (e a) (f a) :=
  hd.pair (he.pair (list_map (list_range.comp hd) (to₂
    (list_map (list_range.comp (he.comp fst)) (to₂
      (list_map (list_range.comp (hd.comp (fst.comp fst))) (to₂
        (list_map (list_range.comp (he.comp (fst.comp (fst.comp fst)))) hf.to₂))))))))

theorem tensor_rec : Primrec₂ tensor := by
  unfold Primrec₂
  change Primrec fun z : MatrixCode × MatrixCode => tensor z.1 z.2
  unfold tensor
  refine pack_rec (nat_mul.comp (fst.comp fst) (fst.comp snd))
    (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))) ?_
  let A := ((((MatrixCode × MatrixCode) × ℕ) × ℕ) × ℕ) × ℕ
  have hs : Primrec (fun a : A => a.1.1.1.1.1) := fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have ht : Primrec (fun a : A => a.1.1.1.1.2) := snd.comp (fst.comp (fst.comp (fst.comp fst)))
  have di := fst.comp ht
  have de := fst.comp (snd.comp ht)
  exact Fraction.times_rec.comp
    (entry_rec hs (nat_div.comp (snd.comp (fst.comp (fst.comp fst))) di)
      (nat_div.comp (snd.comp (fst.comp fst)) de)
      (nat_div.comp (snd.comp fst) di) (nat_div.comp snd de))
    (entry_rec ht (nat_mod.comp (snd.comp (fst.comp (fst.comp fst))) di)
      (nat_mod.comp (snd.comp (fst.comp fst)) de)
      (nat_mod.comp (snd.comp fst) di) (nat_mod.comp snd de))

theorem power_rec : Primrec₂ power :=
  nat_rec (g := fun s u => tensor u.2 s) .id
    (tensor_rec.comp (snd.comp snd) fst).to₂

end

private theorem range_map_eq {α : Type} (d : ℕ) (f : ℕ → α) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h k
  simp

theorem pack_eq (d e : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Fraction) :
    pack d e f = (d, e, List.ofFn fun i : Fin d => List.ofFn fun x : Fin e =>
       List.ofFn fun j : Fin d => List.ofFn fun y : Fin e => f i x j y) := by
  simp only [pack, range_map_eq]

private theorem lookup {α : Type} {d : ℕ} {f : Fin d → α} (x : Fin d) (a : α) :
    (List.ofFn f).getD x.val a = f x := by
  simp [List.getD_eq_getElem?_getD, x.isLt]

theorem entry_ofFn {d e : ℕ} (f : Fin d → Fin e → Fin d → Fin e → Fraction)
    (i : Fin d) (x : Fin e) (j : Fin d) (y : Fin e) :
    entry (d, e, List.ofFn fun a => List.ofFn fun b => List.ofFn fun c =>
      List.ofFn fun u => f a b c u) i x j y = f i x j y := by
  simp only [entry, lookup]

theorem entry_pack {d e : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Fraction} {i x j y : ℕ}
    (hi : i < d) (hx : x < e) (hj : j < d) (hy : y < e) :
    (pack d e f).entry i x j y = f i x j y := by
  rw [pack_eq]
  exact entry_ofFn (fun a b c u => f a b c u) ⟨i, hi⟩ ⟨x, hx⟩ ⟨j, hj⟩ ⟨y, hy⟩

theorem power_dims (s : MatrixCode) (r : ℕ) :
    (s.power r).1 = s.1 ^ (r+1) ∧ (s.power r).2.1 = s.2.1 ^ (r+1) := by
  induction r with
  | zero => simp [power]
  | succ r ih =>
    change (s.power r).1 * s.1 = _ ∧ (s.power r).2.1 * s.2.1 = _
    rw [ih.1, ih.2, ← pow_succ, ← pow_succ]
    exact ⟨rfl, rfl⟩

def rebuild (s : MatrixCode) : MatrixCode := pack s.1 s.2.1 s.entry

theorem rebuild_rec : Primrec rebuild := by
  open Primrec in
    exact pack_rec fst (fst.comp snd) (entry_rec (fst.comp (fst.comp (fst.comp fst)))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd)

end MatrixCode

open Nonadditivity RegularizedHolevo Channels
open scoped Kronecker

namespace Channel

private theorem relabel_single {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (i j : α) :
    Matrix.single (e i) (e j) (1 : ℂ) =
      Matrix.reindex e e (Matrix.single i j (1 : ℂ)) := by
  ext x y
  simp [Matrix.single_apply, Matrix.reindex_apply, e.apply_eq_iff_eq_symm_apply]

/-- Undo all three basis permutations in the Choi matrix. -/
theorem choi_power_flatten (N : Channel) (r : ℕ)
    (i j : PositiveTensorIndex (Fin N.input) r)
    (x y : PositiveTensorIndex (Fin N.output) r) :
    (N.power r).choi (flatten _ r i, flatten _ r x) (flatten _ r j, flatten _ r y) =
      (positiveTensorPower N.kraus r).map (Matrix.single i j 1) x y := by
  change (((positiveTensorPower N.kraus r).reindex (flatten _ r) (flatten _ r)).reindexKraus
    (flatten _ r)).map (Matrix.single (flatten _ r i) (flatten _ r j) 1)
      (flatten _ r x) (flatten _ r y) = _
  rw [KrausChannel.reindexKraus_map, relabel_single, KrausChannel.reindex_map]
  simp [Matrix.reindex_apply]

private theorem power_entry_succ (N : Channel) (r : ℕ)
    (i j : PositiveTensorIndex (Fin N.input) r)
    (x y : PositiveTensorIndex (Fin N.output) r)
    (a b : Fin N.input) (u v : Fin N.output) :
    (positiveTensorPower N.kraus (r+1)).map (Matrix.single (i,a) (j,b) 1) (x,u) (y,v) =
      (positiveTensorPower N.kraus r).map (Matrix.single i j 1) x y *
        N.kraus.map (Matrix.single a b 1) u v := by
  have h := (positiveTensorPower N.kraus r).tensor_map N.kraus
    (Matrix.single i j 1) (Matrix.single a b 1)
  rw [Matrix.single_kronecker_single, one_mul] at h
  exact congrArg (fun M => M (x,u) (y,v)) h

end Channel

theorem Encodes.entry {N : Channel} {s : MatrixCode} (h : Encodes s N)
    (i j : Fin N.input) (x y : Fin N.output) :
    N.kraus.map (Matrix.single i j 1) x y = ((s.entry i x j y).rat : ℂ) := by
  obtain ⟨f, rfl, hf⟩ := h
  rw [MatrixCode.entry_ofFn f]
  exact hf i x j y

theorem Encodes.dims {N : Channel} {s : MatrixCode} (h : Encodes s N) :
    s.1 = N.input ∧ s.2.1 = N.output := by
  obtain ⟨f, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

open Channel

theorem Encodes.power_entry {N : Channel} {s : MatrixCode} (h : Encodes s N) (r : ℕ)
    (i j : PositiveTensorIndex (Fin N.input) r)
    (x y : PositiveTensorIndex (Fin N.output) r) :
    (positiveTensorPower N.kraus r).map (Matrix.single i j 1) x y =
      (((s.power r).entry (flatten _ r i) (flatten _ r x)
        (flatten _ r j) (flatten _ r y)).rat : ℂ) := by
  induction r with
  | zero => exact h.entry i j x y
  | succ r ih =>
    obtain ⟨i, a⟩ := i
    obtain ⟨j, b⟩ := j
    obtain ⟨x, u⟩ := x
    obtain ⟨y, v⟩ := y
    rw [Channel.power_entry_succ, ih, h.entry a b u v]
    have de := s.power_dims r
    have hi (z : PositiveTensorIndex (Fin N.input) (r+1)) :
        (flatten _ _ z).val < (s.power r).1 * s.1 := by
      rw [de.1, h.dims.1, ← pow_succ]
      exact (flatten _ _ z).isLt
    have ho (z : PositiveTensorIndex (Fin N.output) (r+1)) :
        (flatten _ _ z).val < (s.power r).2.1 * s.2.1 := by
      rw [de.2, h.dims.2, ← pow_succ]
      exact (flatten _ _ z).isLt
    have step : s.power (r+1) = (s.power r).tensor s := rfl
    rw [step, MatrixCode.tensor, MatrixCode.entry_pack
      (hi (i,a)) (ho (x,u)) (hi (j,b)) (ho (y,v))]
    simp only [Fraction.rat_times, Rat.cast_mul, flatten_succ, h.dims.1, h.dims.2,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ N.input_pos,
      Nat.add_mul_div_left _ _ N.output_pos, Nat.mod_eq_of_lt (Fin.isLt _),
      Nat.div_eq_of_lt (Fin.isLt _), zero_add]

/-- A proof that the calculated entries have the precise input and output
dimensions of the physical power, in the required nested list order. -/
theorem Encodes.power {N : Channel} {s : MatrixCode} (h : Encodes s N) (r : ℕ) :
    Encodes (s.power r).rebuild (N.power r) := by
  refine ⟨fun i x j y => (s.power r).entry i x j y, ?_, ?_⟩
  · rw [MatrixCode.rebuild, (s.power_dims r).1, (s.power_dims r).2, h.dims.1, h.dims.2]
    exact MatrixCode.pack_eq _ _ _
  · intro i x j y
    obtain ⟨i, rfl⟩ := (flatten N.input r).surjective i
    obtain ⟨x, rfl⟩ := (flatten N.output r).surjective x
    obtain ⟨j, rfl⟩ := (flatten N.input r).surjective j
    obtain ⟨y, rfl⟩ := (flatten N.output r).surjective y
    rw [Channel.choi_power_flatten]
    exact h.power_entry r i j x y

theorem encodes_power {α : Type} [Primcodable α] (N : α → Channel) (s : α → MatrixCode)
    (hs : Computable s) (enc : ∀ i, Encodes (s i) (N i)) :
    ∃ z : α × ℕ → MatrixCode, Computable z ∧ ∀ t, Encodes (z t) ((N t.1).power t.2) :=
  ⟨_, MatrixCode.rebuild_rec.to_comp.comp
    (MatrixCode.power_rec.to_comp.comp (hs.comp Computable.fst) Computable.snd),
    fun t => (enc t.1).power t.2⟩

end Noncomputability
end

/- Noncomputability.ChoiInvariant -/
section
namespace Noncomputability
open Nonadditivity Entropy Channels RegularizedHolevo

namespace Channel

variable {I O K E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype E] (N : KrausChannel I O K) (M : KrausChannel I O E)

omit [DecidableEq O] in
/-- Equality on matrix units determines the channel map, independently of its dilation. -/
theorem map_eq_of_units
    (h : ∀ i j, N.map (Matrix.single i j 1) = M.map (Matrix.single i j 1))
    (X : Matrix I I ℂ) : N.map X = M.map X := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [N.map_zero, M.map_zero]
  | h_add X Y hX hY => rw [N.map_add, M.map_add, hX, hY]
  | h_std_basis i j c =>
    have hs : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, N.map_smul, M.map_smul, h]
end Channel
end Noncomputability
end

/- Noncomputability.Limits -/
section
namespace Noncomputability.Channel

open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open Filter Topology

noncomputable section

section Blocks
variable {I O K J P R A B D : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

/-- Simultaneous change of the three finite bases. -/
structure Relabel (N : KrausChannel I O K) (M : KrausChannel J P R) where
  input : I ≃ J
  output : O ≃ P
  env : K ≃ R
  eq : ∀ k b a, N.kraus k b a = M.kraus (env k) (output b) (input a)

variable {N : KrausChannel I O K} {M : KrausChannel J P R} {U : KrausChannel A B D}

namespace Relabel

def symm (e : Relabel N M) : Relabel M N where
  input := e.input.symm
  output := e.output.symm
  env := e.env.symm
  eq k b a := by simpa using (e.eq (e.env.symm k) (e.output.symm b) (e.input.symm a)).symm

def trans (e : Relabel N M) (d : Relabel M U) : Relabel N U where
  input := e.input.trans d.input
  output := e.output.trans d.output
  env := e.env.trans d.env
  eq k b a := (e.eq k b a).trans (d.eq _ _ _)

def tensor {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
    {V : KrausChannel X Y Z} (e : Relabel N M) (d : Relabel U V) :
    Relabel (N.tensor U) (M.tensor V) where
  input := e.input.prodCongr d.input
  output := e.output.prodCongr d.output
  env := e.env.prodCongr d.env
  eq k b a := congrArg₂ (· * ·) (e.eq k.1 b.1 a.1) (d.eq k.2 b.2 a.2)

def compl (e : Relabel N M) : Relabel N.complementary M.complementary where
  input := e.input
  output := e.env
  env := e.output
  eq k b a := e.eq b k a

omit [DecidableEq O] [DecidableEq K] [DecidableEq P] [DecidableEq R] in
theorem channel_eq (e : Relabel N M) :
    (N.reindex e.input e.output).reindexKraus e.env = M := by
  apply KrausChannel.ext
  funext k
  ext b a
  exact (e.symm.eq k b a).symm

omit [DecidableEq K] [DecidableEq R] in
theorem state (e : Relabel N M) (ρ : DensityMatrix I) :
    M.output (ρ.reindex e.input) = (N.output ρ).reindex e.output := by
  apply DensityMatrix.ext
  refine (congrArg (fun L => L.map (ρ.reindex e.input).matrix) e.channel_eq).symm.trans ?_
  rw [KrausChannel.reindexKraus_map]
  exact N.reindex_map e.input e.output ρ.matrix

omit [DecidableEq K] [DecidableEq R] in
theorem entropy (e : Relabel N M) (ρ : DensityMatrix I) :
    (M.output (ρ.reindex e.input)).vonNeumann = (N.output ρ).vonNeumann := by
  rw [e.state, DensityMatrix.reindex_entropy]

theorem coherent_eq (e : Relabel N M) (ρ : DensityMatrix I) :
    coherent M (ρ.reindex e.input) = coherent N ρ :=
  congrArg₂ (· - ·) (e.entropy ρ) (e.compl.entropy ρ)

theorem quantum_le [Nonempty I] [Nonempty P] (e : Relabel N M) :
    quantumInfo N ≤ quantumInfo M := by
  refine csSup_le ?_ ?_
  · exact ⟨_, maximallyMixed I, rfl⟩
  rintro _ ⟨ρ, rfl⟩
  rw [← e.coherent_eq ρ]
  exact coherent_le_quantumInfo _ _

theorem quantum_eq [Nonempty I] [Nonempty J] [Nonempty O] [Nonempty P] (e : Relabel N M) :
    quantumInfo N = quantumInfo M :=
  le_antisymm e.quantum_le e.symm.quantum_le

def signals (e : Relabel N M) (s : Signals I) : Signals J where
  size := s.size
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  weight_sum := s.weight_sum
  state i := (s.state i).reindex e.input
  state_mem _ := Set.mem_univ _

theorem private_eq (e : Relabel N M) (s : Signals I) :
    privateDifference M (e.signals s) = privateDifference N s := by
  have ha : (e.signals s).average = s.average.reindex e.input := s.reindex_average _
  rw [privateDifference_eq, privateDifference_eq, ha, e.coherent_eq]
  exact congrArg (coherent N s.average - ·)
    (Finset.sum_congr rfl fun i _ => congrArg (s.weight i * ·) (e.coherent_eq _))

theorem private_le [Nonempty I] [Nonempty P] (e : Relabel N M) :
    privateInfo N ≤ privateInfo M := by
  refine csSup_le ?_ ?_
  · exact ⟨_, spectralSignals (maximallyMixed I), rfl⟩
  rintro _ ⟨s, rfl⟩
  exact le_csSup (private_bdd M) ⟨e.signals s, e.private_eq s⟩

theorem privateInfo_eq [Nonempty I] [Nonempty J] [Nonempty O] [Nonempty P] (e : Relabel N M) :
    privateInfo N = privateInfo M :=
  le_antisymm e.private_le e.symm.private_le

end Relabel

def split (N : KrausChannel I O K) (m n : ℕ) :
    Relabel (positiveTensorPower N (m+n+1))
      ((positiveTensorPower N m).tensor (positiveTensorPower N n)) where
  input := positiveTensorSplit I m n
  output := positiveTensorSplit O m n
  env := positiveTensorSplit K m n
  eq := positiveTensorSplit_kraus N m n

/-- Independent ensembles are legal test ensembles for the joint channel. -/
def productSignals (e : Signals I) (f : Signals J) : Signals (I × J) :=
  Ensemble.ofFinite (fun ab : Fin e.size × Fin f.size => e.weight ab.1 * f.weight ab.2)
    (fun _ => mul_nonneg (e.weight_nonneg _) (f.weight_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum, e.weight_sum, f.weight_sum])
    (fun ab => (e.state ab.1).tensor (f.state ab.2))
    (fun _ => Set.mem_univ _)

omit [DecidableEq K] [DecidableEq R] in
theorem image_product (N : KrausChannel I O K) (M : KrausChannel J P R)
    (e : Signals I) (f : Signals J) :
    imageEnsemble (N.tensor M) (productSignals e f) =
      N.productEnsemble M (imageEnsemble N e) (imageEnsemble M f) := by
  simp only [imageEnsemble, productSignals, KrausChannel.productEnsemble,
    Ensemble.ofFinite, Function.comp_def, KrausChannel.tensor_output]
  rfl

theorem private_product (N : KrausChannel I O K) (M : KrausChannel J P R)
    (e : Signals I) (f : Signals J) :
    privateDifference (N.tensor M) (productSignals e f) =
    privateDifference N e + privateDifference M f := by
  have he : (N.tensor M).complementary = N.complementary.tensor M.complementary := rfl
  unfold privateDifference
  rw [he, image_product, image_product, KrausChannel.productEnsemble_information,
    KrausChannel.productEnsemble_information]
  exact add_sub_add_comm _ _ _ _

theorem coherent_product (N : KrausChannel I O K) (M : KrausChannel J P R)
    (ρ : DensityMatrix I) (σ : DensityMatrix J) :
    coherent (N.tensor M) (ρ.tensor σ) = coherent N ρ + coherent M σ := by
  have he : (N.tensor M).complementary = N.complementary.tensor M.complementary := rfl
  unfold coherent
  rw [he, KrausChannel.tensor_output, KrausChannel.tensor_output,
    DensityMatrix.tensor_entropy, DensityMatrix.tensor_entropy]
  exact add_sub_add_comm _ _ _ _

private theorem sup_add_le {a b : Type} {u : a → ℝ} {v : b → ℝ} {w : ℝ}
    (x : a) (y : b) (h : ∀ i j, u i + v j ≤ w) :
    sSup (Set.range u) + sSup (Set.range v) ≤ w := by
  apply le_sub_iff_add_le.mp
  refine csSup_le ⟨_, x, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩
  apply le_sub_comm.mp
  refine csSup_le ⟨_, y, rfl⟩ ?_
  rintro _ ⟨j, rfl⟩
  rw [le_sub_iff_add_le, add_comm]
  exact h i j

theorem quantum_tensor [Nonempty I] [Nonempty J] [Nonempty O] [Nonempty P]
    (N : KrausChannel I O K) (M : KrausChannel J P R) :
    quantumInfo N + quantumInfo M ≤ quantumInfo (N.tensor M) := by
  refine sup_add_le (maximallyMixed I) (maximallyMixed J) ?_
  intro ρ σ
  rw [← coherent_product]
  exact coherent_le_quantumInfo _ _

theorem private_tensor [Nonempty I] [Nonempty J] [Nonempty O] [Nonempty P]
    (N : KrausChannel I O K) (M : KrausChannel J P R) :
    privateInfo N + privateInfo M ≤ privateInfo (N.tensor M) := by
  refine sup_add_le (spectralSignals (maximallyMixed I)) (spectralSignals (maximallyMixed J)) ?_
  intro e f
  exact le_csSup (private_bdd _) ⟨productSignals e f, private_product _ _ _ _⟩

end Blocks

variable (T : Channel)

/-- Number of original uses minus one in (n+1) blocks of size (r+1). -/
def grouped (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => grouped r n + r + 1

theorem grouped_succ (r n : ℕ) : grouped r n + 1 = (r+1)*(n+1) := by
  induction n with
  | zero => simp [grouped]
  | succ n ih =>
    rw [grouped, Nat.mul_succ (r+1) (n+1)]
    omega

def power_relabel (r : ℕ) : Relabel (T.power r).kraus (positiveTensorPower T.kraus r) where
  input := (flatten T.input r).symm
  output := (flatten T.output r).symm
  env := (flatten T.env r).symm
  eq _ _ _ := rfl

def regroup (r : ℕ) : (n : ℕ) →
    Relabel (positiveTensorPower (T.power r).kraus n)
      (positiveTensorPower T.kraus (grouped r n))
  | 0 => T.power_relabel r
  | n+1 => ((regroup r n).tensor (T.power_relabel r)).trans
      (split T.kraus (grouped r n) r).symm

private theorem normalize_regroup (r n : ℕ) (x : ℝ) :
    x / (↑(n+1 : ℕ) : ℝ) =
      (↑(r+1 : ℕ) : ℝ) * (x / (↑(grouped r n + 1) : ℝ)) := by
  rw [grouped_succ, Nat.cast_mul]
  have h : (↑(r+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

section Powers

local instance inputNe (T : Channel) : NeZero T.input := ⟨T.input_pos.ne'⟩
local instance outputNe (T : Channel) : NeZero T.output := ⟨T.output_pos.ne'⟩

theorem q_power (r n : ℕ) :
    (T.power r).q n = (↑(r+1 : ℕ) : ℝ) * T.q (grouped r n) := by
  unfold q
  rw [(T.regroup r n).quantum_eq]
  exact normalize_regroup _ _ _

theorem p_power (r n : ℕ) :
    (T.power r).p n = (↑(r+1 : ℕ) : ℝ) * T.p (grouped r n) := by
  unfold p
  rw [(T.regroup r n).privateInfo_eq]
  exact normalize_regroup _ _ _

end Powers

private def zeroExtend (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

private theorem normalized_converges {f a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, a n = f n / (↑(n+1 : ℕ) : ℝ))
    (hsub : ∀ m n, f (m+n+1) ≤ f m + f n)
    (hl : ∀ n, L ≤ a n) (hglb : ∀ t, (∀ n, t ≤ a n) → t ≤ L) :
    Tendsto a atTop (𝓝 L) := by
  have hs : Subadditive (zeroExtend f) := by
    intro m n
    cases m with
    | zero => simp [zeroExtend]
    | succ m =>
      cases n with
      | zero => simp [zeroExtend]
      | succ n =>
        rw [Nat.succ_add, zeroExtend, zeroExtend, zeroExtend]
        exact hsub m n
  have hb : BddBelow (Set.range fun n => zeroExtend f n / (n : ℝ)) := by
    refine ⟨min 0 L, ?_⟩
    rintro _ ⟨_ | n, rfl⟩
    · simp [zeroExtend]
    · change min 0 L ≤ f n / (↑(n+1 : ℕ) : ℝ)
      rw [← ha]
      exact (min_le_right _ _).trans (hl n)
  have hc : Tendsto a atTop (𝓝 hs.lim) := by
    have h := (hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)
    exact h.congr (fun n => (ha n).symm)
  have he : hs.lim = L := by
    refine le_antisymm (hglb _ fun n => ?_) (ge_of_tendsto' hc hl)
    rw [ha]
    exact hs.lim_le_div hb (n := n+1) (by omega)
  rwa [he] at hc

private theorem normalized_max_converges {f a : ℕ → ℝ}
    (ha : ∀ n, a n = f n / (↑(n+1 : ℕ) : ℝ))
    (hsup : ∀ m n, f m + f n ≤ f (m+n+1))
    (hl : ∀ n, a n ≤ sSup (Set.range a)) :
    Tendsto a atTop (𝓝 (sSup (Set.range a))) := by
  have h : Tendsto (fun n => -a n) atTop (𝓝 (-sSup (Set.range a))) := by
    apply normalized_converges (f := fun n => -f n)
    · intro n
      rw [ha, neg_div]
    · intro m n
      simpa only [← neg_add, neg_le_neg_iff] using hsup m n
    · exact fun n => neg_le_neg (hl n)
    · intro t ht
      apply le_neg.mpr
      refine csSup_le (Set.range_nonempty a) ?_
      rintro _ ⟨n, rfl⟩
      exact le_neg.mp (ht n)
  simpa using h.neg

attribute [local instance] inputNe outputNe

theorem q_tendsto_Q : Tendsto T.q atTop (𝓝 T.Q) := by
  apply normalized_max_converges
    (f := fun n => quantumInfo (positiveTensorPower T.kraus n) / Real.log 2)
  · exact fun _ => rfl
  · intro m n
    rw [(split T.kraus m n).quantum_eq, ← add_div]
    exact div_le_div_of_nonneg_right (quantum_tensor _ _) Scalar.log_two_pos.le
  · exact T.q_le_Q

theorem p_tendsto_P : Tendsto T.p atTop (𝓝 T.P) := by
  apply normalized_max_converges
    (f := fun n => privateInfo (positiveTensorPower T.kraus n) / Real.log 2)
  · exact fun _ => rfl
  · intro m n
    rw [(split T.kraus m n).privateInfo_eq, ← add_div]
    exact div_le_div_of_nonneg_right (private_tensor _ _) Scalar.log_two_pos.le
  · exact T.p_le_P
end
end Noncomputability.Channel
end


