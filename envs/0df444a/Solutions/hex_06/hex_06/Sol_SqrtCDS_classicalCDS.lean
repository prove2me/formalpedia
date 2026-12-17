-- Prove2me | solution 1 for SqrtCDS.classicalCDS
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:48:06.942995+00:00
-- url     : https://prove2.me/submissions/35e7060f-8217-4660-8da2-6faaa35a8981

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Theorems.hex_b7.hex_55.Thm_QuantumCDS_recovery_bound

namespace QuantumCDS.Compression
end QuantumCDS.Compression

-- Quantum/Interfaces.lean

section

namespace QuantumCDS

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def classMean {n : ℕ} (b : Bool) (f : Word n → Word n → ℝ) : ℝ :=
  let cells := Finset.univ.filter fun z : Word n × Word n => ip z.1 z.2 = b
  (∑ z ∈ cells, f z.1 z.2) / cells.card

end
end QuantumCDS
end


-- Quantum/LossBasic.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma sn (M : Matrix I I ℂ) (i : I) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

lemma gram (M : Matrix I I ℂ) :
    (M * V M)ᴴ * (M * V M) = D (fun i => singular M i ^ 2) := by
  let h := posSemidef_conjTranspose_mul_self M
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (V M)ᴴ, show V M =
    (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ) from rfl, he]
  unfold D
  congr 1
  funext i
  simp only [singular, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  rfl

lemma sum_singular_of_gram {M U : Matrix I I ℂ} {s : I → ℝ}
    (hu : U * Uᴴ = 1) (hs : ∀ i, 0 ≤ s i)
    (h : (M * U)ᴴ * (M * U) = D (fun i => s i ^ 2)) (f : ℝ → ℝ) :
    ∑ i, f (singular M i) = ∑ i, f (s i) := by
  have hc : (Mᴴ * M).charpoly = (D (fun i => s i ^ 2)).charpoly := by
    rw [← h, conjTranspose_mul, mul_assoc, charpoly_mul_comm Uᴴ, mul_assoc, mul_assoc, hu, mul_one]
  have hr := (posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, D, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) hr.symm
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq (hs _)] at hh
    exact hh
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

lemma sum_singular_smul (c : ℂ) (M : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (c • M) i) = ∑ i, f (‖c‖ * singular M i) := by
  apply sum_singular_of_gram (V_star M) (fun i => mul_nonneg (norm_nonneg c) (sn M i))
  have hc : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [smul_mul_assoc, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hc, gram]
  ext i j
  by_cases h : i = j <;> simp [D, h, mul_pow]

end Loss

open Loss

lemma nuclear_smul (c : ℂ) (M : Matrix I I ℂ) : nuclear (c • M) = ‖c‖ * nuclear M := by
  simpa only [nuclear, Finset.mul_sum, id_eq] using sum_singular_smul c M id

end
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

theorem spectrum_mem (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (i : I) :
    hp.isHermitian.eigenvalues i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hp.eigenvalues_nonneg i,
    (single_le_sum (f := hp.isHermitian.eigenvalues) (fun j _ => hp.eigenvalues_nonneg j)
      (mem_univ i)).trans_eq (spectrum_sum hp ht)⟩

end QuantumCDS
end


-- Quantum/ProjectionNuclear.lean

section

namespace QuantumCDS

open Finset Matrix

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem one_sub_density (h : density M) : (1 - M).PosSemidef := by
  rcases h with ⟨hp, ht⟩
  let D := diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues : I → ℂ)
  have hd : (1 - D).PosSemidef := by
    unfold D
    rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    change (↑(hp.isHermitian.eigenvalues i) : ℂ) ≤ 1
    simpa [Complex.le_def] using (spectrum_mem hp ht i).2
  have hh := hd.mul_mul_conjTranspose_same
    (hp.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  rw [← Matrix.star_eq_conjTranspose, mul_sub, sub_mul, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self] at hh
  conv => arg 1; rhs; rw [hp.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact hh

theorem density_bounded {b : ℝ} (h : density M) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    boundedSpectrum M b := by
  have hs : (0:ℂ) ≤ (↑((2:ℝ)^b) : ℂ) - (Fintype.card I : ℂ) := by
    rw [sub_nonneg]
    exact_mod_cast hb
  have ht := (PosSemidef.one (n := I) (R := ℂ)).smul hs
  have hh := (one_sub_density h).smul (by positivity : 0 ≤ (Fintype.card I : ℂ))
  have hsum := ht.add hh
  rw [sub_smul, smul_sub, sub_add_sub_cancel] at hsum
  exact hsum

end QuantumCDS
end


-- Quantum/Inputs.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {n : ℕ}

def total (b : Bool) (f : Word n → Word n → ℝ) :=
  ∑ x, ∑ y, if ip x y = b then f x y else 0

def size (n : ℕ) (b : Bool) := total b (fun (_ _ : Word n) => 1)

def side (n : ℕ) : ℝ := 2^n

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_sq (n : ℕ) : side n ^ 2 = 4^n := by
  rw [side, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem total_add (f : Word n → Word n → ℝ) :
    total false f + total true f = ∑ x, ∑ y, f x y := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by cases ip x y <;> simp

private def flipAt (i : Fin n) (y : Word n) : Word n :=
  fun j => if i = j then !(y j) else y j

private theorem flip_twice (i : Fin n) (y : Word n) : flipAt i (flipAt i y) = y := by
  funext j
  by_cases h : i = j <;> simp [flipAt,h]

private theorem flip_false (x y : Word n) (i : Fin n) (hx : x i = true) (hy : y i = false) :
    ip x (flipAt i y) = !(ip x y) := by
  have he : (univ.filter fun j => x j && flipAt i y j) =
      insert i (univ.filter fun j => x j && y j) := by
    ext j
    by_cases h : i = j
    · subst j; simp [flipAt,hx,hy]
    · simp [flipAt,h,Ne.symm h]
  have hi : i ∉ (univ.filter fun j => x j && y j) := by simp [hy]
  unfold ip
  rw [he, card_insert_of_notMem hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem flip_ip (x y : Word n) (i : Fin n) (hx : x i = true) :
    ip x (flipAt i y) = !(ip x y) := by
  cases h : y i with
  | false => exact flip_false x y i hx h
  | true =>
    have he := flip_false x (flipAt i y) i hx (by simp [flipAt,h])
    rw [flip_twice] at he
    rw [he, Bool.not_not]

private theorem row_total (x : Word n) (c : ℝ) :
    (∑ y, if ip x y = false then c else 0) - (∑ y, if ip x y = true then c else 0) =
      if x = (fun _ => false) then side n * c else 0 := by
  by_cases h : x = (fun _ => false)
  · subst x
    simp [ip, side, Word]
  simp only [h, ↓reduceIte, sub_eq_zero]
  obtain ⟨i,hi⟩ : ∃ i, x i = true := by
    by_contra! h'
    exact h (funext fun i => Bool.eq_false_iff.mpr (h' i))
  let σ : Equiv.Perm (Word n) := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  rw [← Equiv.sum_comp σ (fun y => if ip x y = false then c else 0)]
  refine sum_congr rfl fun y _ => ?_
  change (if ip x (flipAt i y) = false then c else 0) = _
  rw [flip_ip _ _ _ hi]
  simp

theorem total_left (f : Word n → ℝ) :
    total false (fun x _ => f x) - total true (fun x _ => f x) =
      side n * f (fun _ => false) := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [row_total]
  simp

theorem size_gap (n : ℕ) : size n false - size n true = side n := by
  simpa [size] using total_left (fun _ : Word n => (1:ℝ))

theorem size_sum (n : ℕ) : size n false + size n true = 4^n := by
  unfold size
  rw [total_add, ← side_sq]
  simp [side, Word, sq]

theorem size_pos (hn : 1 ≤ n) (b : Bool) : 0 < size n b := by
  have hl : 1 < side n := one_lt_pow₀ (by norm_num) (by omega)
  have he := size_sum n
  rw [← side_sq] at he
  cases b <;> nlinarith [size_gap n]

theorem classMean_eq (b) (f : Word n → Word n → ℝ) : classMean b f = total b f / size n b := by
  have he : ((univ.filter fun z : Word n × Word n => ip z.1 z.2 = b).card : ℝ) =
      size n b := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  dsimp only [classMean]
  rw [he, sum_filter, Fintype.sum_prod_type]
  rfl

theorem size_classMean (hn : 1 ≤ n) (b) (f : Word n → Word n → ℝ) :
    size n b * classMean b f = total b f := by
  rw [classMean_eq, mul_div_cancel₀ _ (size_pos hn b).ne']

theorem size_false (n : ℕ) : size n false = (side n ^ 2 + side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem size_true (n : ℕ) : size n true = (side n ^ 2 - side n) / 2 := by
  linarith [size_gap n, size_sum n, side_sq n]

theorem bias_eq (f : Word n → Word n → ℝ) :
    bias f = (total false f - total true f) / 4^n := by
  unfold bias mean total
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by cases hxy : ip x y <;> simp [hxy]

/-- On uniform inputs, the all-zero row contributes a correction to
the difference of the two conditional means. -/
theorem bias_eq_classMeans (hn : 1 ≤ n) (f : Word n → Word n → ℝ) :
    bias f = (classMean false f - classMean true f) / 2 +
      (classMean false f + classMean true f) / (2 * side n) := by
  rw [bias_eq, ← size_classMean hn, ← size_classMean hn, size_false, size_true,
    ← side_sq]
  have hs := side_pos n
  field_simp
  ring

end
end QuantumCDS
end


-- Quantum/Reduction.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem mean_mono {f g : Word n → Word n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y)
    (by positivity)

@[simp] theorem mean_const (n : ℕ) (c : ℝ) :
    mean (fun (_ _ : Word n) => c) = c := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

theorem side_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 1 / side n ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1/ε)
  refine ⟨max 1 m, fun n hn => ⟨le_of_max_le_left hn, ?_⟩⟩
  have hs : (n : ℝ) ≤ side n := by
    unfold side
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [div_le_iff₀ (side_pos n), mul_comm]
  exact (div_le_iff₀ he).mp (hm.trans ((Nat.cast_le.mpr (le_of_max_le_right hn)).trans hs))

end
end QuantumCDS
end


-- Quantum/Dimension.lean

section

namespace QuantumCDS

open Finset Compression

open scoped ComplexOrder

noncomputable section

theorem bias_lipschitz {n : ℕ} {f g : Word n → Word n → ℝ} {t : ℝ}
    (h : ∀ x y, |f x y - g x y| ≤ t) : |bias f - bias g| ≤ t := by
  have cmp (a b : Word n → Word n → ℝ) (hab : ∀ x y, |a x y - b x y| ≤ t) :
      bias a - bias b ≤ t := by
    let d := fun x y => (if ip x y then -a x y else a x y) -
      (if ip x y then -b x y else b x y)
    have he : bias a - bias b = mean d := by
      unfold bias mean d
      rw [← sub_div, ← sum_sub_distrib]
      simp only [sum_sub_distrib]
    rw [he, ← mean_const n t]
    apply mean_mono
    intro x y
    have hh := abs_sub_le_iff.mp (hab x y)
    unfold d
    split <;> linarith only [hh.1, hh.2]
  exact abs_sub_le_iff.mpr ⟨cmp f g h, cmp g f (fun x y => by
    rw [abs_sub_comm]; exact h x y)⟩

end
end QuantumCDS
end


-- Quantum/MessageBudget.lean

section

namespace QuantumCDS

namespace Message

private theorem log_entries (n : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log (2 + 4*((2:ℝ)^n * D)^2) ≤ 6*(n+2)*D := by
  have hD' : 0 < D := by linarith
  have h1 : 1 ≤ ((2:ℝ)^n * D)^2 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD)
  calc
    _ ≤ Real.log (6 * ((2:ℝ)^n * D)^2) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 6 + 2 * (n * Real.log 2 + Real.log D) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hD'.ne', Real.log_pow]
      norm_num
    _ ≤ _ := by
      have hn : (0:ℝ) ≤ n := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ) < 2)) hn
      nlinarith [Real.log_le_sub_one_of_pos hD',
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem log_rank (n : ℕ) {D ξ r : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξ1 : ξ < 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1 + 256 * Real.log (2 + 4*((2:ℝ)^n * D)^2) / (ξ/D^2)^2) :
    Real.logb 2 (1+r) ≤ 64*(Real.logb 2 D + Real.logb 2 ((n:ℝ)+2) + Real.logb 2 (1/ξ)) := by
  have hD' : 0 < D := by linarith
  have hi : 1 ≤ 1/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have hn : (2:ℝ) ≤ n+2 := by simp
  have hproduct : 1 ≤ (n+2) * D^5 * (1/ξ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)) (one_le_pow₀ hi)
  have hbound : 1 + r ≤ 2^11 * (n+2) * D^5 * (1/ξ)^2 := by
    calc
      _ ≤ 1 + (1 + 256 * (6*(n+2)*D) / (ξ/D^2)^2) := by
        refine add_le_add_right (hr'.trans ?_) _
        gcongr
        exact log_entries n hD
      _ = 2 + 1536 * ((n+2) * D^5 * (1/ξ)^2) := by field_simp; ring
      _ ≤ _ := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le hb (by positivity) hbound
  have hself := Real.logb_self_eq_one hb
  have hlogn := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) hn
  rw [hself] at hlogn
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, hself] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb hi]

end Message
end QuantumCDS
end


-- Quantum/Budget.lean

section

namespace QuantumCDS

noncomputable section

open Real Filter

theorem overhead_small {δ : ℝ} (hd : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 + Real.logb 2 ((n:ℝ)+2) ≤ δ * Real.sqrt n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < δ * Real.log 2 / 4 by positivity)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.1 he
  obtain ⟨k,hk⟩ := exists_nat_ge x₀
  refine ⟨max 1 k, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
  have hn2 : x₀ ≤ (n:ℝ)+2 := by
    have := hk.trans (Nat.cast_le.mpr (le_of_max_le_right hn))
    linarith
  have h := h₀ _ hn2
  have hlog := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ (n:ℝ)+2)
  simp only [Real.norm_eq_abs, abs_of_pos (hl.trans_le hlog), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hs : Real.sqrt ((n:ℝ)+2) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [Real.logb, ← le_sub_iff_add_le', div_le_iff₀ hl]
  linarith

end
end QuantumCDS
end


-- Quantum/ChoiLipschitz.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

theorem nuclear_zero : nuclear (0 : Matrix K K ℂ) = 0 := by
  simpa using nuclear_smul (0:ℂ) (1 : Matrix K K ℂ)

end
end Choi
end QuantumCDS
end


-- Lower/Interfaces.lean

section

namespace ExplicitCDS

noncomputable section

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]

/-- Uniform mean over the input pairs with inner product b. -/
def classMean (b : Bool) (f : Word n → Word n → ℝ) : ℝ :=
  let cells := Finset.univ.filter fun z : Word n × Word n => ip z.1 z.2 = b
  (∑ z ∈ cells, f z.1 z.2) / cells.card

namespace Scheme

variable (p : Scheme n R A B)

def distance (x y : Word n) : ℝ :=
  (∑ z, |p.transcript x y false z - p.transcript x y true z|) / 2

/-- Information in bits about R given by the transcript at fixed inputs
and a fixed secret. Terms of zero mass contribute zero. -/
def info (x y : Word n) (s : Bool) : ℝ :=
  ∑ r, p.prior.mass r * ∑ z, p.localLaw x y s r z *
    Real.logb 2 (p.localLaw x y s r z / p.transcript x y s z)

/-- Conditional mutual information I(R ; A,B | X,Y,S) when the secret
is fair and the input pair is uniform conditional on inner product b. -/
def classInfo (b : Bool) : ℝ :=
  classMean b fun x y => (p.info x y false + p.info x y true) / 2

end Scheme

/-- Every fixed positive gap between the two class means of the
distinguishing distance forces all three lower bounds. -/
def InformationBound : Prop :=
  ∀ g : ℝ, 0 < g → g ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R A B : Type) [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B),
    g ≤ classMean true p.distance - classMean false p.distance →
      (∀ b, c * Real.sqrt n ≤ p.classInfo b) ∧
      c * Real.sqrt n ≤ p.communication ∧ c * Real.sqrt n ≤ p.tapeEntropy

/-- Fixed correctness and simulator errors with a positive distinguishing gap. -/
def FixedErrorBound : Prop :=
  ∀ e d : ℝ, 0 ≤ e → 0 ≤ d → e + d < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (R A B : Type) [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B),
    p.Errors e d →
      (∀ b, c * Real.sqrt n ≤ p.classInfo b) ∧
      c * Real.sqrt n ≤ p.communication ∧ c * Real.sqrt n ≤ p.tapeEntropy

end
end ExplicitCDS
end


-- Lower/Laws.lean

section

namespace ExplicitCDS.Law

open Finset

noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def avg (μ : Law I) (f : I → ℝ) : ℝ := ∑ i, μ.mass i * f i

@[simp] theorem avg_const (μ : Law I) (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_mono (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

theorem avg_congr (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i = g i) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

theorem avg_add (μ : Law I) (f g : I → ℝ) :
    μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (μ : Law I) (f g : I → ℝ) :
    μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (μ : Law I) (f : I → ℝ) (c : ℝ) :
    μ.avg (fun i => f i * c) = μ.avg f * c := by
  simp only [avg, ← mul_assoc, sum_mul]

theorem mul_avg (μ : Law I) (f : I → ℝ) (c : ℝ) :
    μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp_rw [mul_comm c, avg_mul]

theorem avg_sum (μ : Law I) (f : I → J → ℝ) :
    μ.avg (fun i => ∑ j, f i j) = ∑ j, μ.avg fun i => f i j := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem exists_le (μ : Law I) (f : I → ℝ) : ∃ i, μ.avg f ≤ f i := by
  have hn : (univ : Finset I).Nonempty := by
    by_contra h
    have := μ.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at this
    norm_num at this
  obtain ⟨i, _, hi⟩ := exists_max_image univ f hn
  exact ⟨i, (μ.avg_mono (g:=fun _ => f i) fun j => hi j (mem_univ _)).trans_eq (avg_const _ _)⟩

theorem nonempty (μ : Law I) : Nonempty I :=
  let ⟨i, _⟩ := μ.exists_le fun _ => 0
  ⟨i⟩

theorem mass_le_one (μ : Law I) (i : I) : μ.mass i ≤ 1 :=
  (single_le_sum (f:=μ.mass) (fun j _ => μ.nonneg j) (mem_univ i)).trans_eq μ.total

def prod (μ : Law I) (ν : Law J) : Law (I × J) where
  mass ij := μ.mass ij.1 * ν.mass ij.2
  nonneg ij := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, ν.total, mul_one, μ.total]

theorem prod_avg (μ : Law I) (ν : Law J) (f : I × J → ℝ) :
    (μ.prod ν).avg f = μ.avg fun i => ν.avg fun j => f (i,j) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

variable [DecidableEq X]

/-- Independent samples from a local law at every possible local input. -/
def table (μ : X → Law I) : Law (X → I) where
  mass a := ∏ x, (μ x).mass (a x)
  nonneg a := prod_nonneg fun x _ => (μ x).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun x i => (μ x).mass i)]
    simp [total]

theorem table_avg (μ : X → Law I) (x : X) (f : I → ℝ) :
    (table μ).avg (fun a => f (a x)) = (μ x).avg f := by
  let g (y : X) (i : I) := (μ y).mass i * if x = y then f i else 1
  have he (a : X → I) : (table μ).mass a * f (a x) = ∏ y, g y (a y) := by
    unfold g
    rw [prod_mul_distrib, Fintype.prod_ite_eq x (fun y => f (a y))]
    rfl
  have hs (y : X) : (∑ i, g y i) = if x = y then (μ y).avg f else 1 := by
    by_cases h : x = y
    · simp [g, h, avg]
    · simp [g, h, total]
  change ∑ a, (table μ).mass a * f (a x) = _
  simp_rw [he]
  rw [← Fintype.prod_sum g]
  simp_rw [hs]
  exact Fintype.prod_ite_eq x (fun y => (μ y).avg f)

end
end Law
end ExplicitCDS
end


-- Lower/Rectangles.lean

section

namespace ExplicitCDS

open Finset

open scoped Classical

noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_true : flag True = 1 := by simp [flag]

@[simp] theorem flag_false : flag False = 0 := by simp [flag]

end
end ExplicitCDS
end


-- Direct/Defs.lean

section

namespace ExplicitCDS.Direct

noncomputable section

open Real Finset

open scoped BigOperators

variable {n : ℕ} {Ω T : Type} [Fintype Ω] [Fintype T]

def Split (f : Word n → Word n → ℝ) : Prop :=
  ∃ a b : Word n → ℝ, ∀ x y, f x y = a x * b y

abbrev Weights (n : ℕ) (Ω T : Type) := Bool → Ω → T → Word n → Word n → ℝ

def Good (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T) (t : ℝ) : Prop :=
  (∀ s i j, Split (W s i j)) ∧
  (∀ s i j x y, W s i j x y ∈ Set.Icc (0:ℝ) (2^t)) ∧
  ∀ s x y, μ.avg (fun i => ρ.avg fun j => W s i j x y) ≤ 1

def signal (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T) (x y : Word n) : ℝ :=
  μ.avg fun i => |ρ.avg (fun j => W false i j x y) - ρ.avg (fun j => W true i j x y)|

variable {m l : ℕ}

def cell (W : Weights n (Fin m) (Fin l)) (s : Bool) (i : Fin m) (x y : Word n) : ℝ :=
  𝔼 j, W s i j x y

def empirical (W : Weights n (Fin m) (Fin l)) (x y : Word n) : ℝ :=
  𝔼 i, |cell W false i x y - cell W true i x y|

def Admissible (W : Weights n (Fin m) (Fin l)) : Prop :=
  (∀ s i j, Split (W s i j)) ∧ (∀ s i j x y, 0 ≤ W s i j x y) ∧
  ∀ x y, (𝔼 i, (cell W false i x y + cell W true i x y)) ≤ 4

def Sampling : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T),
    Good μ ρ W t →
    ∃ (m l : ℕ) (_ : NeZero m) (_ : NeZero l) (P : Weights n (Fin m) (Fin l)),
      Admissible P ∧ logb 2 (1 + (m:ℝ)*l) ≤ C * (1+t+logb 2 ((n:ℝ)+2)) ∧
      ∀ x y, |empirical P x y - signal μ ρ W x y| ≤ η

def HardList : Prop :=
  ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (m l : ℕ) [NeZero m] [NeZero l] (P : Weights n (Fin m) (Fin l)),
      Admissible P → h ≤ |QuantumCDS.bias (empirical P)| →
      c * sqrt n ≤ logb 2 (1 + (m:ℝ)*l) + logb 2 ((n:ℝ)+2)

def HardSignal : Prop :=
  ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ t : ℝ, 0 ≤ t →
    ∀ (Ω T : Type) [Fintype Ω] [Fintype T] (μ : Law Ω) (ρ : Law T) (W : Weights n Ω T),
    Good μ ρ W t → h ≤ |QuantumCDS.bias (signal μ ρ W)| → c * sqrt n ≤ t

end
end Direct
end ExplicitCDS
end


-- Direct/LawSample.lean

section

namespace ExplicitCDS.Direct

noncomputable section

open Real Finset

open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Fintype T] (μ : Law Ω)

private theorem mgf (z : Ω → ℝ) (hz : μ.avg z = 0)
    (hv : (μ.avg fun s => z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (μ.avg fun s => exp (t * z s)) ≤ exp (3 * t^2) := by
  calc
    _ ≤ μ.avg fun s => 1 + t * z s + t^2 * z s ^ 2 := by
      refine μ.avg_mono fun s => ?_
      have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (hb s))).2
      linarith
    _ = 1 + t^2 * (μ.avg fun s => z s ^ 2) := by
      rw [μ.avg_add, μ.avg_add, μ.mul_avg, μ.mul_avg, μ.avg_const, hz, mul_zero, add_zero]
    _ ≤ 3*t^2 + 1 := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf (m : ℕ) (z : Ω → ℝ) (hz : μ.avg z = 0)
    (hv : (μ.avg fun s => z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    ((Law.table (fun _ : Fin m => μ)).avg fun p => exp (t * ∑ i, z (p i))) ≤
      exp (m * (3*t^2)) := by
  have hh := pow_le_pow_left₀
    (sum_nonneg fun s _ => mul_nonneg (μ.nonneg s) (exp_nonneg (t * z s))) (mgf μ z hz hv hb) m
  rw [exp_nat_mul]
  simp only [Law.avg, Law.table, mul_sum, exp_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin m => fun s => μ.mass s * exp (t * z s))]
  simpa only [prod_const, card_univ, Fintype.card_fin] using hh

theorem finite_sample (z : T → Ω → ℝ)
    (hz : ∀ j, μ.avg (z j) = 0) (hv : ∀ j, (μ.avg fun s => z j s ^ 2) ≤ 3)
    {t : ℝ} (ht : 0 < t) (hb : ∀ j s, |t * z j s| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmul : log (2 + (Fintype.card T : ℝ)) ≤ m * (9*t^2)) :
    ∃ p : Fin m → Ω, ∀ j, (𝔼 i, z j (p i)) ≤ 12*t := by
  let F (p : Fin m → Ω) (j : T) := exp (t * ∑ i, z j (p i))
  let ν := Law.table (fun _ : Fin m => μ)
  have hav : (ν.avg fun p => ∑ j, F p j) ≤ (Fintype.card T : ℝ) * exp (m * (3*t^2)) := by
    rw [ν.avg_sum]
    calc
      _ ≤ ∑ _ : T, exp (m * (3*t^2)) :=
        sum_le_sum fun j _ => product_mgf μ m (z j) (hz j) (hv j) (hb j)
      _ = _ := by simp
  have : Nonempty (Fin m → Ω) := ν.nonempty
  obtain ⟨p, _, hmin⟩ := exists_min_image univ (fun p => ∑ j, F p j) univ_nonempty
  have hp := ((ν.avg_const (∑ j, F p j)).symm.le.trans (ν.avg_mono
    (g := fun r => ∑ j, F r j) (fun r => hmin r (mem_univ r)))).trans hav
  refine ⟨p, fun j => ?_⟩
  have hc : (Fintype.card T : ℝ) ≤ exp (m * (9*t^2)) := by
    calc
      _ ≤ 2 + (Fintype.card T : ℝ) := le_add_of_nonneg_left (by norm_num)
      _ = exp (log (2 + (Fintype.card T : ℝ))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hmul
  have hl : F p j ≤ exp (m * (9*t^2) + m * (3*t^2)) := by
    rw [exp_add]
    exact (single_le_sum (f := F p) (fun _ _ => exp_nonneg _) (mem_univ j)).trans
      (hp.trans (mul_le_mul_of_nonneg_right hc (exp_nonneg _)))
  have hx := exp_le_exp.mp hl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith

end
end Direct
end ExplicitCDS
end


-- Direct/LawMeans.lean

section

namespace ExplicitCDS.Direct

noncomputable section

open Real Finset

open scoped BigOperators

abbrev Tests (n : ℕ) := (Word n × Word n) × Bool

def Sampled (m n : ℕ) (D δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (f : Tests n → Ω → ℝ),
    (∀ j s, f j s ∈ Set.Icc (0:ℝ) D) →
    ∃ p : Fin m → Ω, ∀ j, |(𝔼 i, f j (p i)) - μ.avg (f j)| ≤ δ

private lemma sample_size {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      log (2 + (Fintype.card (Tests n × Bool) : ℝ)) ≤ m * (9*t^2) ∧
      logb 2 (1+(m:ℝ)) ≤ 64*(logb 2 ((n:ℝ)+2) + logb 2 (1/t)) := by
  let L := log (2 + (Fintype.card (Tests n × Bool) : ℝ))
  have hL : 0 < L := log_pos (by linarith [show (0:ℝ) ≤ Fintype.card (Tests n × Bool) by positivity])
  refine ⟨⌈L / (9*t^2)⌉₊, Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _), ?_⟩
  have H : L = log (2 + 4*((2:ℝ)^n * 1)^2) := by
    unfold L Tests Word
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    ring_nf
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (9*t^2))
  have H' : (⌈L/(9*t^2)⌉₊:ℝ) ≤ 1 + 256 * log (2 + 4*((2:ℝ)^n * 1)^2) / (t/1^2)^2 := by
    rw [one_pow, div_one, ← H]
    apply he.le.trans
    rw [add_comm]
    apply add_le_add_right
    field_simp
    linarith
  simpa using QuantumCDS.Message.log_rank n (le_refl 1) ht ht' (by positivity) H'

private lemma sampled {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (ht' : t < 1/2)
    {m n : ℕ} (hm : 0 < m)
    (hsize : log (2 + (Fintype.card (Tests n × Bool) : ℝ)) ≤ m * (9*t^2)) :
    Sampled m n D (12*t*D) := by
  intro Ω _ μ f hf
  let d (j : Tests n) (s : Ω) := (f j s - μ.avg (f j))/D
  let z (j : Tests n × Bool) (s : Ω) := if j.2 then d j.1 s else -d j.1 s
  have hd (j : Tests n) (s : Ω) : |d j s| ≤ 1 := by
    have h₀ : 0 ≤ μ.avg (f j) := (μ.avg_const 0).symm.le.trans (μ.avg_mono fun u => (hf j u).1)
    have h₁ : μ.avg (f j) ≤ D := (μ.avg_mono (g := fun _ => D)
      (fun u => (hf j u).2)).trans_eq (μ.avg_const _)
    unfold d
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    constructor <;> linarith [(hf j s).1,(hf j s).2]
  have hz (j : Tests n × Bool) (s : Ω) : |z j s| ≤ 1 := by
    unfold z
    split <;> simp [hd]
  have he (j : Tests n × Bool) : μ.avg (z j) = 0 := by
    rcases j with ⟨j,b⟩
    have hd0 : μ.avg (d j) = 0 := by
      simp only [d,div_eq_mul_inv, μ.avg_mul, μ.avg_sub, μ.avg_const, sub_self, zero_mul]
    cases b
    · change μ.avg (fun s => - d j s) = 0
      simp_rw [← neg_one_mul (d j _)]
      rw [μ.mul_avg, hd0, mul_zero]
    · exact hd0
  have hv (j : Tests n × Bool) : (μ.avg fun s => z j s ^ 2) ≤ 3 := by
    apply le_trans _ (μ.avg_const 3).le
    exact μ.avg_mono fun s => by nlinarith [sq_abs (z j s), hz j s,abs_nonneg (z j s)]
  obtain ⟨p,hp⟩ := finite_sample μ z he hv ht (fun j s => by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [hz j s]) hm hsize
  refine ⟨p,fun j => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hl := hp (j,false)
  have hu := hp (j,true)
  simp only [z,Bool.false_eq_true,↓reduceIte,expect_neg_distrib] at hl hu
  have H : |𝔼 i, d j (p i)| ≤ 12*t := abs_le.mpr ⟨by linarith,hu⟩
  unfold d at H
  rw [← expect_div,expect_sub_distrib,Fintype.expect_const, abs_div,
    abs_of_pos hD, div_le_iff₀ hD] at H
  exact H

theorem law_means {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    ∃ (m : ℕ) (_ : NeZero m), Sampled m n (2 * 2^t) δ ∧
      logb 2 (1 + (m:ℝ)*m) ≤ C * (1+t+logb 2 ((n:ℝ)+2)) := by
  have hc : 0 ≤ logb 2 (24/δ) :=
    logb_nonneg (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  refine ⟨128*(1+logb 2 (24/δ)), by linarith, ?_⟩
  intro n t ht
  let D := 2 * (2:ℝ)^t
  have hD : 1 ≤ D := by unfold D; linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ht]
  have hD' : 0 < D := by linarith
  let a := δ/(12*D)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/2 := (div_lt_iff₀ (by positivity : 0 < 12*D)).mpr (by linarith)
  obtain ⟨m, hm, hsize, hlog⟩ := sample_size ha ha' n
  refine ⟨m,⟨hm.ne'⟩, ?_, ?_⟩
  · have hs := sampled hD' ha ha' hm hsize
    rwa [show 12*a*D = δ by unfold a; field_simp] at hs
  have he : logb 2 (1/a) = logb 2 (24/δ) + t := by
    rw [show 1/a = (24/δ)*2^t by unfold a D; field_simp; ring,
      logb_mul (by positivity) (by positivity), logb_rpow (by norm_num) (by norm_num)]
  rw [he] at hlog
  have hn : 0 ≤ logb 2 ((n:ℝ)+2) := logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hsq : 1 + (m:ℝ)*m ≤ (1+m:ℝ)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) m)]
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hsq).trans
  rw [logb_pow]
  norm_num
  linarith [mul_nonneg hc (add_nonneg ht hn)]

end
end Direct
end ExplicitCDS
end


-- Direct/Sampling.lean

section

namespace ExplicitCDS.Direct

noncomputable section

open Real Finset

open scoped BigOperators

private theorem abs_expect_sub {m : ℕ} [NeZero m] {f g : Fin m → ℝ} {a : ℝ}
    (h : ∀ i, |f i - g i| ≤ a) : |(𝔼 i, f i) - 𝔼 i, g i| ≤ a := by
  rw [← expect_sub_distrib, abs_le]
  exact ⟨(Fintype.expect_const (ι := Fin m) (-a)).symm.le.trans
    (expect_le_expect fun i _ => (abs_le.mp (h i)).1),
    (expect_le_expect (g := fun _ => a) fun i _ => (abs_le.mp (h i)).2).trans_eq
      (Fintype.expect_const _)⟩

theorem sampling : Sampling := by
  intro η hη
  let δ := min (η/3) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hd'' : δ ≤ η/3 := min_le_left _ _
  obtain ⟨C,hC,hsize⟩ := law_means hd hd'
  refine ⟨C,hC,?_⟩
  intro n t ht Ω T _ _ μ ρ W hW
  obtain ⟨m,hm,hs,hlog⟩ := hsize n t ht
  let A (s : Bool) (x y : Word n) (i : Ω) := ρ.avg fun j => W s i j x y
  have hA (s : Bool) (x y : Word n) (i : Ω) : A s x y i ∈ Set.Icc (0:ℝ) (2^t) :=
    ⟨(ρ.avg_const 0).symm.le.trans (ρ.avg_mono fun j => (hW.2.1 s i j x y).1),
      (ρ.avg_mono (g := fun _ => 2^t) fun j => (hW.2.1 s i j x y).2).trans_eq (ρ.avg_const _)⟩
  let F (z : Tests n) (i : Ω) :=
    if z.2 then |A false z.1.1 z.1.2 i - A true z.1.1 z.1.2 i|
    else A false z.1.1 z.1.2 i + A true z.1.1 z.1.2 i
  have hF (z : Tests n) (i : Ω) : F z i ∈ Set.Icc (0:ℝ) (2*2^t) := by
    obtain ⟨h0,h1⟩ := hA false z.1.1 z.1.2 i
    obtain ⟨h2,h3⟩ := hA true z.1.1 z.1.2 i
    unfold F
    split
    · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨add_nonneg h0 h2, by linarith⟩
  obtain ⟨p,hp⟩ := hs Ω μ F hF
  have hin (i : Fin m) : ∃ q : Fin m → T, ∀ (s : Bool) (x y : Word n),
      |(𝔼 j, W s (p i) (q j) x y) - A s x y (p i)| ≤ δ := by
    let G (z : Tests n) (u : T) := W z.2 (p i) u z.1.1 z.1.2
    have hG (z : Tests n) (u : T) : G z u ∈ Set.Icc (0:ℝ) (2*2^t) :=
      ⟨(hW.2.1 _ _ _ _ _).1, (hW.2.1 _ _ _ _ _).2.trans (by linarith [show 0 < (2:ℝ)^t by positivity])⟩
    obtain ⟨q,hq⟩ := hs T ρ G hG
    exact ⟨q,fun s x y => hq ((x,y),s)⟩
  choose q hq using hin
  let P : Weights n (Fin m) (Fin m) := fun s i j => W s (p i) (q i j)
  have hcell (s : Bool) (i : Fin m) (x y : Word n) :
      |cell P s i x y - A s x y (p i)| ≤ δ := hq i s x y
  refine ⟨m,m,hm,hm,P,⟨fun s i j => hW.1 s (p i) (q i j),
    fun s i j x y => (hW.2.1 s (p i) (q i j) x y).1, ?_⟩,hlog,?_⟩
  · intro x y
    have hi : |(𝔼 i, (cell P false i x y + cell P true i x y)) -
        𝔼 i, F ((x,y),false) (p i)| ≤ 2*δ := by
      apply abs_expect_sub
      intro i
      change |cell P false i x y + cell P true i x y -
        (A false x y (p i) + A true x y (p i))| ≤ 2*δ
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hcell false i x y)).1, (abs_le.mp (hcell false i x y)).2,
        (abs_le.mp (hcell true i x y)).1, (abs_le.mp (hcell true i x y)).2]
    have hμ : μ.avg (F ((x,y),false)) ≤ 2 := by
      change (μ.avg fun i => A false x y i + A true x y i) ≤ 2
      rw [μ.avg_add]
      exact (add_le_add (hW.2.2 false x y) (hW.2.2 true x y)).trans (by norm_num)
    linarith [(abs_le.mp hi).2, (abs_le.mp (hp ((x,y),false))).2]
  · intro x y
    have hi : |empirical P x y - 𝔼 i, F ((x,y),true) (p i)| ≤ 2*δ := by
      unfold empirical
      apply abs_expect_sub
      intro i
      change |(|cell P false i x y - cell P true i x y|) -
        (|A false x y (p i) - A true x y (p i)|)| ≤ 2*δ
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hcell false i x y)).1, (abs_le.mp (hcell false i x y)).2,
        (abs_le.mp (hcell true i x y)).1, (abs_le.mp (hcell true i x y)).2]
    have ho : |(𝔼 i, F ((x,y),true) (p i)) - signal μ ρ W x y| ≤ δ := hp ((x,y),true)
    exact (abs_sub_le _ _ _).trans ((add_le_add hi ho).trans (by linarith))

end
end Direct
end ExplicitCDS
end


-- Direct/HardSignal.lean

section

namespace ExplicitCDS.Direct

open Real

theorem signal_bound (hs : Sampling) (hl : HardList) : HardSignal := by
  intro h hh
  obtain ⟨C,hC,H⟩ := hs (h/2) (by positivity)
  obtain ⟨d,hd,m,h₀⟩ := hl (h/2) (by positivity)
  obtain ⟨m',h₁⟩ := QuantumCDS.overhead_small (show 0 < d/(2*(C+1)) by positivity)
  refine ⟨d/(2*C),by positivity,max m m',?_⟩
  intro n hn t ht Ω T _ _ μ ρ W hW hsig
  obtain ⟨j,l,_,_,P,hP,hlog,herr⟩ := H n t ht Ω T μ ρ W hW
  have he := (abs_sub_abs_le_abs_sub (QuantumCDS.bias (signal μ ρ W))
      (QuantumCDS.bias (empirical P))).trans
    (QuantumCDS.bias_lipschitz (fun x y => (abs_sub_comm _ _).trans_le (herr x y)))
  have hp := h₀ n (le_of_max_le_left hn) j l P hP (by linarith)
  have hc := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    (by rw [← div_mul_eq_mul_div]; exact h₁ n (le_of_max_le_right hn) :
      1 + logb 2 ((n:ℝ)+2) ≤ d * sqrt n / (2*(C+1)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Direct
end ExplicitCDS
end


-- Direct/HardDecoder.lean

section

namespace ExplicitCDS.Direct.Diag

open Finset QuantumCDS

open scoped ComplexOrder

noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

def state (p : K → Q → ℝ) : Matrix ((Q × K) × Unit) ((Q × K) × Unit) ℂ :=
  Matrix.diagonal fun i => p i.1.2 i.1.1

theorem state_density (p : K → Q → ℝ) (hp : ∀ i s, 0 ≤ p i s)
    (ht : ∑ i, (p i 0 + p i 1) = 1) : density (state p) := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    simp [Complex.le_def, hp]
  · rw [state, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_prod_type_right, Q, Fin.sum_univ_two,
      ← Complex.ofReal_sum]
    exact_mod_cast ht

private def pick (p : K → Q → ℝ) (i : K) : Q := if p i 1 ≤ p i 0 then 0 else 1

private abbrev read (p : K → Q → ℝ) : Decoder (K × Unit) where
  Env := K
  op :=
    { amp := fun sj i => if sj.2 = i.1 ∧ sj.1 = pick p i.1 then 1 else 0
      preserves := by
        intro v
        simp [Fintype.sum_prod_type_right, ite_and, ite_mul]
        refine sum_congr rfl fun i _ => ?_
        generalize pick p i = s
        fin_cases s <;> simp }

private theorem expansion (p : K → Q → ℝ) (d : Decoder (K × Unit)) :
    response (state p) d =
      (∑ i, ∑ s, p i s * ∑ j : d.Env, ‖d.op.amp (s,j) (i,())‖ ^ 2) / 2 := by
  simp only [response, state, Matrix.diagonal_apply, Prod.mk.injEq, Fintype.sum_prod_type,
    Fintype.sum_unique, and_true, ite_and, mul_ite, mul_zero, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, Complex.re_sum]
  simp only [Finset.mul_sum]
  congr 1
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext s; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm _ ((p i s) : ℂ), mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem column (d : Decoder (K × Unit)) (i : K) :
    (∑ s, ∑ j : d.Env, ‖d.op.amp (s,j) (i,())‖ ^ 2) = 1 := by
  have hh := d.op.preserves (fun u => if u = (i,()) then 1 else 0)
  simp [mul_ite, apply_ite (fun x : ℂ => ‖x‖), ite_pow] at hh
  simpa [Fintype.sum_prod_type] using hh

theorem state_best (p : K → Q → ℝ) :
    best (state p) = (∑ i, max (p i 0) (p i 1)) / 2 := by
  have hub (d : Decoder (K × Unit)) :
      response (state p) d ≤ (∑ i, max (p i 0) (p i 1)) / 2 := by
    rw [expansion]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => ?_
    conv_rhs => rw [← mul_one (max _ _), ← column d i, Finset.mul_sum]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    fin_cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hat : response (state p) (read p) = (∑ i, max (p i 0) (p i 1)) / 2 := by
    rw [expansion]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [read, ite_and, apply_ite (fun x : ℂ => ‖x‖), norm_one, norm_zero,
      ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    by_cases h : p i 1 ≤ p i 0
    · simp [pick,h]
    · simp [pick,h,max_eq_right (le_of_not_ge h)]
  exact le_antisymm (csSup_le ⟨_,read p,rfl⟩ (by rintro _ ⟨d,rfl⟩; exact hub d))
    (hat ▸ le_csSup (show BddAbove (Set.range (response (state p))) from
      ⟨_,by rintro _ ⟨d,rfl⟩; exact hub d⟩) (Set.mem_range_self (read p)))

end
end Diag
end Direct
end ExplicitCDS
end


-- Direct/HardState.lean

section

namespace ExplicitCDS.Direct.Diag

open Finset QuantumCDS

open scoped BigOperators

noncomputable section

variable {m l n : ℕ}

def bit (s : Q) : Bool := decide (s = 1)

def packet (c : Bool → Fin m → ℝ) : Option (Fin m) → Q → ℝ
  | none, _ => (1 - ∑ i, (c false i + c true i)) / 2
  | some i, s => c (bit s) i

@[simp] theorem bit_zero : bit 0 = false := by decide

@[simp] theorem bit_one : bit 1 = true := by decide

private theorem packet_density (c : Bool → Fin m → ℝ) (hc : ∀ s i, 0 ≤ c s i)
    (ht : ∑ i, (c false i + c true i) ≤ 1) :
    density (state (packet c)) := by
  apply state_density
  · intro i s
    cases i
    · exact div_nonneg (sub_nonneg.mpr ht) (by norm_num)
    · exact hc _ _
  · simp only [Fintype.sum_option, packet, bit_zero, bit_one]
    ring

private theorem packet_best (c : Bool → Fin m → ℝ) :
    best (state (packet c)) = 1/4 + (∑ i, |c false i - c true i|) / 4 := by
  simp only [state_best, Fintype.sum_option, packet, bit_zero, bit_one, max_self]
  have h (i : Fin m) :
      max (c false i) (c true i) = ((c false i + c true i) + |c false i - c true i|) / 2 := by
    rcases le_total (c false i) (c true i) with hi|hi
    · rw [max_eq_right hi, abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    · rw [max_eq_left hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
  simp_rw [h, ← sum_div, sum_add_distrib]
  ring

variable (P : Weights n (Fin m) (Fin l))

def weight (x y : Word n) (s : Bool) (i : Fin m) : ℝ := cell P s i x y / (4*m)

def table : Table n (Q × Option (Fin m)) Unit :=
  fun x y => state (packet (weight P x y))

theorem table_density [NeZero m] (hP : Admissible P) (x y : Word n) :
    density (table P x y) := by
  apply packet_density
  · intro s i
    rw [weight, cell, Fintype.expect_eq_sum_div_card]
    exact div_nonneg (div_nonneg (sum_nonneg fun j _ => hP.2.1 s i j x y)
      (by positivity)) (by positivity)
  · have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hh := hP.2.2 x y
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)] at hh
    simp only [weight, ← add_div, ← sum_div]
    exact (div_le_one (by positivity : 0 < 4*(m:ℝ))).mpr hh

theorem table_best (x y : Word n) :
    best (table P x y) = 1/4 + empirical P x y / 16 := by
  rw [table, packet_best, empirical, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [weight, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*(m:ℝ)),
    ← sum_div]
  ring

end
end Diag
end Direct
end ExplicitCDS
end


-- Direct/HardRank.lean

section

namespace ExplicitCDS.Direct.Diag

open Finset QuantumCDS

noncomputable section

variable {m l n : ℕ}

private def base : Option (Fin m) → ℝ
  | none => 1/2
  | some _ => 0

private def coeff : Option (Fin m) → Q → Bool → Fin m → ℝ
  | none, _, _, _ => -1/2
  | some k, q, s, i => if i = k then (if s = bit q then 1 else 0) else 0

private theorem packet_linear (c : Bool → Fin m → ℝ) (k : Option (Fin m)) (q : Q) :
    packet c k q = base k + ∑ s, ∑ i, coeff k q s i * c s i := by
  cases k with
  | none =>
    simp only [packet, base, coeff, Fintype.sum_bool, ← mul_sum, sum_add_distrib]
    ring
  | some k =>
    simp only [packet, base, coeff, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq',
      zero_add]

abbrev Labels (m l : ℕ) := Option (Bool × Fin m × Fin l)

private theorem separate (P : Weights n (Fin m) (Fin l)) (hP : Admissible P) :
    ∃ (A : Word n → Option (Fin m) → Q → Labels m l → ℝ)
      (B : Word n → Labels m l → ℝ),
      ∀ x y k q, packet (weight P x y) k q = ∑ t, A x k q t * B y t := by
  have hh (s : Bool) (i : Fin m) (j : Fin l) := hP.1 s i j
  unfold Split at hh
  choose a b hab using hh
  let A (x : Word n) (k : Option (Fin m)) (q : Q) : Labels m l → ℝ
    | none => base k
    | some (s,i,j) => coeff k q s i * (a s i j x / l / (4*m))
  let B (y : Word n) : Labels m l → ℝ
    | none => 1
    | some (s,i,j) => b s i j y
  refine ⟨A,B,fun x y k q => ?_⟩
  rw [packet_linear, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, A, B, mul_one]
  refine congrArg (base k + ·) (sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_)
  rw [weight, cell, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [hab, sum_div, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem table_rank (P : Weights n (Fin m) (Fin l)) (hP : Admissible P) :
    HasRank (table P) (Fintype.card (Labels m l)) := by
  obtain ⟨A,B,h⟩ := separate P hP
  let e := (Fintype.equivFin (Labels m l)).symm
  refine ⟨fun x i j a => if i = j then A x i.2 i.1 (e a) else 0,
    fun y _ _ a => B y (e a), ?_⟩
  rintro x y i j ⟨⟩ ⟨⟩
  by_cases hij : i = j
  · subst j
    simp only [table, state, Matrix.diagonal_apply_eq, h, ↓reduceIte,
      Complex.ofReal_sum, Complex.ofReal_mul]
    exact (e.sum_comp (fun t => (A x i.2 i.1 t : ℂ) * B y t)).symm
  · simp [table, state, hij]

end
end Diag
end Direct
end ExplicitCDS
end


-- Direct/HardList.lean

section

namespace ExplicitCDS.Direct

open Finset QuantumCDS Real

noncomputable section

namespace Diag

variable {m l n : ℕ}

def cost (n m l : ℕ) := logb 2 (1 + (m:ℝ)*l) + logb 2 ((n:ℝ)+2)

theorem scale (n m l : ℕ) : Scale n (cost n m l) := by
  have ha := logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ 1 + (m:ℝ)*l from le_add_of_nonneg_right (by positivity))
  have hb := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ n+2 by simp)
  rw [logb_self_eq_one (by norm_num)] at hb
  unfold cost
  constructor <;> linarith

theorem prepared [NeZero m] [NeZero l] (P : Weights n (Fin m) (Fin l))
    (hP : Admissible P) : Prepared (table P) 1 (cost n m l) := by
  have hl : (1:ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hb : 2 * (1+(m:ℝ)*l) ≤ (2:ℝ) ^ cost n m l := by
    rw [cost, rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) (by positivity),
      rpow_logb (by norm_num) (by norm_num) (by positivity), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
  constructor
  · intro x y
    have hd := table_density P hP x y
    refine ⟨hd,density_bounded hd ?_⟩
    rw [one_mul]
    apply le_trans _ hb
    simp [Q]
    nlinarith
  · intro ξ hξ hξ'
    refine ⟨table P, _, table_rank P hP, ?_, ?_⟩
    · have hlog := logb_nonneg (by norm_num : (1:ℝ) < 2)
        ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
      rw [one_mul]
      apply le_trans _ (le_add_of_nonneg_right hlog)
      apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
      apply le_trans _ hb
      simp [Labels]
      linarith
    · intro x y
      rw [sub_self, Choi.nuclear_zero]
      exact hξ.le

theorem table_bias (P : Weights n (Fin m) (Fin l)) :
    QuantumCDS.bias (fun x y => best (table P x y)) =
      (1/side n)/4 + QuantumCDS.bias (empirical P) / 16 := by
  have hc : QuantumCDS.bias (fun _ _ : Word n => 1) = 1 / side n := by
    rw [bias_eq]
    change (QuantumCDS.size n false - QuantumCDS.size n true) / 4^n = _
    rw [size_gap, ← side_sq]
    have hs := side_pos n
    field_simp
  have h (x y : Word n) :
      (if QuantumCDS.ip x y then -best (table P x y) else best (table P x y)) =
        (if QuantumCDS.ip x y then -(1:ℝ) else 1)/4 +
        (if QuantumCDS.ip x y then -empirical P x y else empirical P x y)/16 := by
    rw [table_best]
    split <;> ring
  rw [← hc]
  simp only [QuantumCDS.bias, QuantumCDS.mean, h, sum_add_distrib, ← sum_div]
  ring

end Diag

theorem hard_list (hr : QuantumCDS.RecoveryBound) : HardList := by
  intro h hh
  obtain ⟨c,hc,m₀,H⟩ := hr (h/32) 1 (by positivity) le_rfl
  obtain ⟨k,hk⟩ := side_threshold (ε := h/8) (by positivity)
  refine ⟨c,hc,max k m₀,?_⟩
  intro n hn m l _ _ P hP hb
  apply H n (le_of_max_le_right hn) (Diag.cost n m l) (Diag.scale n m l)
    (Option (Fin m)) Unit (Diag.table P) (Diag.prepared P hP)
  rw [Diag.table_bias]
  have hs := (hk n (le_of_max_le_left hn)).2
  have hp := one_div_pos.mpr (side_pos n)
  rcases le_abs.mp hb with ha|ha
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

end
end Direct
end ExplicitCDS
end


-- Lower/Clipping.lean

section

namespace ExplicitCDS

open Finset

noncomputable section

namespace Law

variable {A B : Type} [Fintype A] [Fintype B] (u μ : Law A)

def clipped (K : ℕ) (a : A) := min (u.mass a) (K * μ.mass a : ℝ)

def ratio (K : ℕ) (a : A) := u.clipped μ K a / (K * μ.mass a)

def loss (K : ℕ) := ∑ a, (u.mass a - u.clipped μ K a)

theorem clip_le (K : ℕ) (a : A) : u.clipped μ K a ≤ u.mass a := min_le_left _ _

theorem clip_nn (K : ℕ) (a : A) : 0 ≤ u.clipped μ K a :=
  le_min (u.nonneg a) (mul_nonneg (Nat.cast_nonneg _) (μ.nonneg a))

theorem ratio_mem (K : ℕ) (a : A) : u.ratio μ K a ∈ Set.Icc (0:ℝ) 1 :=
  have hn := mul_nonneg (Nat.cast_nonneg K) (μ.nonneg a)
  ⟨div_nonneg (u.clip_nn μ K a) hn, div_le_one_of_le₀ (min_le_right _ _) hn⟩

theorem cancel_ratio (K : ℕ) (a : A) :
    (K * μ.mass a : ℝ) * u.ratio μ K a = u.clipped μ K a := by
  unfold ratio
  by_cases h : (K * μ.mass a : ℝ) = 0
  · rw [h, zero_mul]
    exact le_antisymm (clip_nn _ _ _ _) ((min_le_right _ _).trans_eq h)
  · exact mul_div_cancel₀ _ h

theorem loss_eq (K : ℕ) : u.loss μ K = 1 - ∑ a, u.clipped μ K a := by
  rw [loss, sum_sub_distrib, total]

theorem loss_mem (K : ℕ) : u.loss μ K ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun a _ => sub_nonneg.mpr (clip_le _ _ _ _)),?_⟩
  rw [loss_eq]
  exact sub_le_self _ (sum_nonneg fun a _ => clip_nn _ _ _ _)

theorem prod_loss (v ν : Law B) (K : ℕ) :
    (∑ z : A × B, (u.mass z.1 * v.mass z.2 - u.clipped μ K z.1 * v.clipped ν K z.2))
      ≤ u.loss μ K + v.loss ν K := by
  rw [Fintype.sum_prod_type, loss_eq, loss_eq]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, u.total, v.total, mul_one]
  have h := mul_nonneg (loss_mem u μ K).1 (loss_mem v ν K).1
  rw [loss_eq, loss_eq] at h
  nlinarith

end Law

namespace Scheme

variable {n K : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B)

theorem local_nonneg (x y : Word n) (s : Bool) (r : R) (z : A × B) :
    0 ≤ p.localLaw x y s r z :=
  mul_nonneg ((p.alice _ _ _).nonneg _) ((p.bob _ _ _).nonneg _)

theorem local_total (x y : Word n) (s : Bool) (r : R) :
    ∑ z, p.localLaw x y s r z = 1 :=
  ((p.alice x s r).prod (p.bob y s r)).total

theorem transcript_nonneg (x y : Word n) (s : Bool) (z : A × B) :
    0 ≤ p.transcript x y s z :=
  sum_nonneg fun r _ => mul_nonneg (p.prior.nonneg r) (p.local_nonneg _ _ _ _ _)

theorem transcript_total (x y : Word n) (s : Bool) : ∑ z, p.transcript x y s z = 1 := by
  unfold transcript
  rw [sum_comm]
  simp_rw [← mul_sum, local_total, mul_one, p.prior.total]

def common (x y : Word n) := ∑ z, min (p.transcript x y false z) (p.transcript x y true z)

theorem common_eq (x y : Word n) : p.common x y = 1 - p.distance x y := by
  have he (z : A × B) :
      |p.transcript x y false z - p.transcript x y true z| =
      p.transcript x y false z + p.transcript x y true z -
        2*min (p.transcript x y false z) (p.transcript x y true z) := by
    rcases le_total (p.transcript x y false z) (p.transcript x y true z) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold distance common
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, transcript_total]
  ring

variable (μ : Word n → Law A) (ν : Word n → Law B) (K : ℕ)

def clippedLaw (x y : Word n) (s : Bool) (z : A × B) :=
  p.prior.avg fun r => (p.alice x s r).clipped (μ x) K z.1 *
                       (p.bob y s r).clipped (ν y) K z.2

theorem clipped_le (x y : Word n) (s : Bool) (z : A × B) :
    p.clippedLaw μ ν K x y s z ≤ p.transcript x y s z :=
  p.prior.avg_mono (g:=fun r => p.localLaw x y s r z) fun r =>
    mul_le_mul (Law.clip_le _ _ _ _) (Law.clip_le _ _ _ _) (Law.clip_nn _ _ _ _)
      ((p.alice x s r).nonneg _)

def trial (s : Bool) (u : Word n × A) (v : Word n × B) :=
  p.prior.avg fun r => (p.alice u.1 s r).ratio (μ u.1) K u.2 *
                       (p.bob v.1 s r).ratio (ν v.1) K v.2

theorem trial_scale (x y : Word n) (s : Bool) (z : A × B) :
    ((K*K:ℕ):ℝ) * ((μ x).prod (ν y)).mass z * p.trial μ ν K s (x,z.1) (y,z.2) =
      p.clippedLaw μ ν K x y s z := by
  unfold trial clippedLaw
  rw [← Law.mul_avg]
  refine p.prior.avg_congr fun r => ?_
  change ((K*K:ℕ):ℝ) * ((μ x).mass z.1 * (ν y).mass z.2) *
    ((p.alice x s r).ratio (μ x) K z.1 * (p.bob y s r).ratio (ν y) K z.2) = _
  rw [← Law.cancel_ratio, ← Law.cancel_ratio (p.bob y s r)]
  push_cast
  ring

end Scheme
end
end ExplicitCDS
end


-- Lower/Information.lean

section

namespace ExplicitCDS.Law

open Finset Real

open scoped Classical

noncomputable section

variable {Z : Type} [Fintype Z] (u v : Law Z)

def kl := u.avg fun z => logb 2 (u.mass z / v.mass z)

def ac : Prop := ∀ z, 0 < u.mass z → 0 < v.mass z

theorem log_price {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (hab : 0 < a → 0 < b) :
    log 2 * (a * logb 2 h - a * logb 2 (a/b)) ≤ b*h - a := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa using mul_nonneg hb hh.le
  have hb' := hab ha
  have ht := log_le_sub_one_of_pos (show 0 < b*h/a by positivity)
  rw [log_div (by positivity) ha.ne', log_mul hb'.ne' hh.ne'] at ht
  have hc := mul_le_mul_of_nonneg_right ht ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hc
  rw [logb_div ha.ne' hb'.ne']
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine le_trans (le_of_eq ?_) hc
  unfold logb
  field_simp
  ring

theorem price (hac : u.ac v) {h : Z → ℝ} (hh : ∀ z, 0 < h z) :
    log 2 * (u.avg (fun z => logb 2 (h z)) - u.kl v) ≤ v.avg h - 1 := by
  have hl := sum_le_sum (s:=univ) fun z _ =>
    log_price (u.nonneg z) (v.nonneg z) (hh z) (hac z)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, u.total] at hl
  exact hl

theorem kl_nonneg (hac : u.ac v) : 0 ≤ u.kl v := by
  have h := u.price v hac (h:=fun _ => 1) (fun _ => zero_lt_one)
  simp only [avg_const, logb_one, zero_sub, sub_self] at h
  nlinarith [log_two_gt_d9]

/-- An event rare under v cannot carry much mass under u with low
relative entropy. The constant 4 is for binary logarithms. -/
theorem rare (hac : u.ac v) (E : Z → Prop) {K : ℕ} (hK : 0 < K)
    (hE : (K:ℝ) * v.avg (fun z => flag (E z)) ≤ 2) :
    logb 2 K * u.avg (fun z => flag (E z)) ≤ u.kl v + 4 := by
  let h := fun z => if E z then (K:ℝ) else 1
  have hl : ∀ z, 0 < h z := by intro z; unfold h; split <;> positivity
  have he : u.avg (fun z => logb 2 (h z)) =
      logb 2 K * u.avg (fun z => flag (E z)) := by
    rw [← mul_avg]
    refine u.avg_congr fun z => ?_
    by_cases hz : E z <;> simp [h, flag, hz]
  have hv : v.avg h ≤ 1 + (K:ℝ) * v.avg (fun z => flag (E z)) := by
    rw [← mul_avg, ← v.avg_const 1, ← avg_add]
    refine v.avg_mono fun z => ?_
    by_cases hz : E z <;> simp [h, flag, hz]
  have ht := u.price v hac hl
  rw [he] at ht
  apply le_of_mul_le_mul_left _ (show 0 < log 2 from log_pos (by norm_num))
  linarith [log_two_gt_d9]

theorem entropy_bound :
    u.avg (fun z => logb 2 (1/u.mass z)) ≤ logb 2 (Fintype.card Z) := by
  have := u.nonempty
  have hZ : (0:ℝ) < Fintype.card Z := by positivity
  let ν : Law Z := ⟨fun _ => 1 / Fintype.card Z, fun _ => by positivity,
    by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hZ.ne']⟩
  have h : u.ac ν := fun _ _ => one_div_pos.mpr hZ
  have he : u.kl ν = logb 2 (Fintype.card Z) - u.avg (fun z => logb 2 (1/u.mass z)) := by
    conv_rhs => lhs; rw [← u.avg_const (logb 2 (Fintype.card Z))]
    rw [← avg_sub]
    refine sum_congr rfl fun z _ => ?_
    rcases (u.nonneg z).eq_or_lt with h0|h0
    · simp [← h0]
    change u.mass z * logb 2 (u.mass z / (1 / (Fintype.card Z : ℝ))) = _
    dsimp only
    rw [one_div, div_inv_eq_mul, logb_mul h0.ne' hZ.ne', one_div, logb_inv]
    ring
  linarith [kl_nonneg u ν h]

end
end Law
end ExplicitCDS
end


-- Lower/Mixture.lean

section

namespace ExplicitCDS.Law

open Finset Real

noncomputable section

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] (ρ : Law R) (u : R → Law A)

/-- A finite mixture. -/
def mix : Law A where
  mass a := ρ.avg fun r => (u r).mass a
  nonneg a := sum_nonneg fun r _ => mul_nonneg (ρ.nonneg _) ((u _).nonneg _)
  total := by
    rw [← avg_sum ρ (fun r a => (u r).mass a)]
    simp [total]

theorem mix_avg (f : A → ℝ) :
    (ρ.mix u).avg f = ρ.avg fun r => (u r).avg f := by
  simp only [mix, avg, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem mix_bound (r : R) (a : A) : ρ.mass r * (u r).mass a ≤ (ρ.mix u).mass a :=
  single_le_sum (f:=fun i => ρ.mass i * (u i).mass a)
    (fun i _ => mul_nonneg (ρ.nonneg _) ((u i).nonneg _)) (mem_univ r)

theorem mix_ac (r : R) (hr : 0 < ρ.mass r) : (u r).ac (ρ.mix u) :=
  fun a h => (mul_pos hr h).trans_le (ρ.mix_bound u r a)

theorem avg_mono_pos {f g : R → ℝ} (h : ∀ r, 0 < ρ.mass r → f r ≤ g r) :
    ρ.avg f ≤ ρ.avg g := by
  refine sum_le_sum fun r _ => ?_
  rcases (ρ.nonneg r).eq_or_lt with he|hr
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

def infoCost := ρ.avg fun r => (u r).kl (ρ.mix u)

theorem infoCost_nn : 0 ≤ ρ.infoCost u :=
  (ρ.avg_const 0).symm.trans_le (ρ.avg_mono_pos fun r h =>
    kl_nonneg (u r) (ρ.mix u) (ρ.mix_ac u r h))

theorem infoCost_entropy : ρ.infoCost u ≤ ρ.avg (fun r => logb 2 (1 / ρ.mass r)) := by
  refine ρ.avg_mono_pos fun r hr => ?_
  refine le_trans (avg_mono_pos (u r) (g:=fun _ => logb 2 (1 / ρ.mass r))
    (fun a ha => ?_)) (avg_const _ _).le
  have he := ρ.mix_ac u r hr a ha
  apply logb_le_logb_of_le (by norm_num) (div_pos ha he)
  rw [div_le_div_iff₀ he hr, one_mul, mul_comm]
  exact ρ.mix_bound u r a

theorem infoCost_alphabet : ρ.infoCost u ≤ logb 2 (Fintype.card A) := by
  refine le_trans ?_ (ρ.mix u).entropy_bound
  rw [mix_avg]
  refine ρ.avg_mono_pos fun r hr => ?_
  refine (u r).avg_mono_pos fun a ha => ?_
  have he := ρ.mix_ac u r hr a ha
  exact logb_le_logb_of_le (by norm_num) (div_pos ha he)
    (div_le_div_of_nonneg_right ((u r).mass_le_one a) he.le)

def half (v w : Law A) : Law A where
  mass a := (v.mass a + w.mass a)/2
  nonneg a := div_nonneg (add_nonneg (v.nonneg _) (w.nonneg _)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, v.total, w.total]; norm_num

theorem half_bound (w : Bool → Law A) (s : Bool) (a : A) :
    (w s).mass a ≤ 2*(half (w false) (w true)).mass a := by
  cases s <;> simp only [half] <;> linarith [(w false).nonneg a, (w true).nonneg a]

/-- At each input we propose a local message from the law averaged
over both secrets and all shared states. -/
def proposal (v : Bool → R → Law A) : Law A :=
  half (ρ.mix (v false)) (ρ.mix (v true))

theorem proposal_le (v : Bool → R → Law A) (s : Bool) (a : A) :
    (ρ.mix (v s)).mass a ≤ 2*(ρ.proposal v).mass a :=
  half_bound (fun t => ρ.mix (v t)) s a

def joint (v : R → Law B) (r : R) := (u r).prod (v r)

theorem prod_left (v : Law A) (w : Law B) (f : A → ℝ) :
    (v.prod w).avg (fun z => f z.1) = v.avg f := by
  rw [prod_avg]
  simp

theorem prod_right (v : Law A) (w : Law B) (f : B → ℝ) :
    (v.prod w).avg (fun z => f z.2) = w.avg f := by
  rw [prod_avg]
  simp

theorem joint_left (v : R → Law B) (f : A → ℝ) :
    (ρ.mix (joint u v)).avg (fun z => f z.1) = (ρ.mix u).avg f := by
  rw [mix_avg, mix_avg]
  exact ρ.avg_congr fun _ => prod_left _ _ _

theorem joint_right (v : R → Law B) (f : B → ℝ) :
    (ρ.mix (joint u v)).avg (fun z => f z.2) = (ρ.mix v).avg f := by
  rw [mix_avg, mix_avg]
  exact ρ.avg_congr fun _ => prod_right _ _ _

end
end Law
end ExplicitCDS
end


-- Lower/Loss.lean

section

namespace ExplicitCDS.Law

open Finset Real

noncomputable section

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] {K : ℕ}

def high (u μ : Law A) (K : ℕ) (a : A) := (K : ℝ) * μ.mass a < u.mass a

theorem loss_event (u μ : Law A) (K : ℕ) :
    u.loss μ K ≤ u.avg (fun a => flag (u.high μ K a)) := by
  refine sum_le_sum fun a _ => ?_
  by_cases h : u.high μ K a
  · simp only [h, flag_true, mul_one]
    exact sub_le_self _ (clip_nn _ _ _ _)
  · have hh := le_of_not_gt (show ¬ (K:ℝ) * μ.mass a < u.mass a from h)
    simp [clipped, min_eq_left hh, h]

theorem high_rare (u μ v : Law A) (K : ℕ) (hv : ∀ a, v.mass a ≤ 2*μ.mass a) :
    (K:ℝ) * v.avg (fun a => flag (u.high μ K a)) ≤ 2 := by
  unfold avg
  rw [mul_sum]
  have he : ∑ a, 2 * u.mass a = 2 := by rw [← mul_sum, total, mul_one]
  refine le_trans (sum_le_sum (fun a _ => ?_)) he.le
  by_cases h : u.high μ K a
  · simp only [h, flag_true, mul_one]
    unfold high at h
    linarith [mul_le_mul_of_nonneg_left (hv a) (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  · simp [h, mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (u.nonneg a)]

variable (ρ : Law R) (u : Bool → R → Law A) (v : Bool → R → Law B)

def stepLoss (K : ℕ) (s : Bool) :=
  ρ.avg fun r => (u s r).loss (ρ.proposal u) K

def dropMass (K : ℕ) := (ρ.stepLoss u K false + ρ.stepLoss u K true)/2

theorem drop_mem (K : ℕ) : ρ.dropMass u K ∈ Set.Icc (0:ℝ) 1 := by
  have he (s : Bool) : ρ.stepLoss u K s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(ρ.avg_const 0).symm.trans_le (ρ.avg_mono (fun _ => (loss_mem _ _ _).1)),
     (ρ.avg_mono (fun _ => (loss_mem _ _ _).2)).trans_eq (ρ.avg_const _)⟩
  unfold dropMass
  constructor <;> linarith [(he true).1,(he true).2,(he false).1,(he false).2]

theorem drop_left (s : Bool) (hK : 0 < K) :
    logb 2 K * ρ.stepLoss u K s ≤ ρ.infoCost (joint (u s) (v s)) + 4 := by
  unfold stepLoss infoCost
  conv_rhs => rhs; rw [← ρ.avg_const 4]
  rw [← mul_avg, ← avg_add]
  refine ρ.avg_mono_pos fun r hr => ?_
  let E := (u s r).high (ρ.proposal u) K
  have hh : (K:ℝ) * (ρ.mix (joint (u s) (v s))).avg (fun z => flag (E z.1)) ≤ 2 := by
    rw [joint_left ρ (u s) (v s) (fun a => flag (E a))]
    exact high_rare _ _ _ _ (ρ.proposal_le u s)
  have hc := rare _ _ (ρ.mix_ac (joint (u s) (v s)) r hr) (fun z => E z.1) hK hh
  change logb 2 K * ((u s r).prod (v s r)).avg (fun z => flag (E z.1)) ≤ _ at hc
  rw [prod_left _ _ (fun a => flag (E a))] at hc
  exact le_trans (mul_le_mul_of_nonneg_left (loss_event _ _ _)
    (logb_nonneg (by norm_num) (by exact_mod_cast hK))) hc

theorem drop_right (s : Bool) (hK : 0 < K) :
    logb 2 K * ρ.stepLoss v K s ≤ ρ.infoCost (joint (u s) (v s)) + 4 := by
  unfold stepLoss infoCost
  conv_rhs => rhs; rw [← ρ.avg_const 4]
  rw [← mul_avg, ← avg_add]
  refine ρ.avg_mono_pos fun r hr => ?_
  let E := (v s r).high (ρ.proposal v) K
  have hh : (K:ℝ) * (ρ.mix (joint (u s) (v s))).avg (fun z => flag (E z.2)) ≤ 2 := by
    rw [joint_right ρ (u s) (v s) (fun b => flag (E b))]
    exact high_rare _ _ _ _ (ρ.proposal_le v s)
  have hc := rare _ _ (ρ.mix_ac (joint (u s) (v s)) r hr) (fun z => E z.2) hK hh
  change logb 2 K * ((u s r).prod (v s r)).avg (fun z => flag (E z.2)) ≤ _ at hc
  rw [prod_right _ _ (fun b => flag (E b))] at hc
  exact le_trans (mul_le_mul_of_nonneg_left (loss_event _ _ _)
    (logb_nonneg (by norm_num) (by exact_mod_cast hK))) hc

end
end Law
end ExplicitCDS
end


-- Lower/Charges.lean

section

namespace ExplicitCDS.Scheme

open Finset Real

noncomputable section

variable {n K : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B)

/-- Proposals keep the secret hidden from the choice of transcript. -/
def left (x : Word n) := p.prior.proposal (p.alice x)

def right (y : Word n) := p.prior.proposal (p.bob y)

def loseA (K : ℕ) (x : Word n) := p.prior.dropMass (p.alice x) K

def loseB (K : ℕ) (y : Word n) := p.prior.dropMass (p.bob y) K

def spend (x y : Word n) := (p.info x y false + p.info x y true)/2

theorem info_eq (x y : Word n) (s : Bool) :
    p.info x y s = p.prior.infoCost (Law.joint (p.alice x s) (p.bob y s)) := rfl

theorem spend_nn (x y : Word n) : 0 ≤ p.spend x y := by
  simp only [spend, info_eq]
  exact div_nonneg (add_nonneg (Law.infoCost_nn _ _) (Law.infoCost_nn _ _)) (by norm_num)

theorem spend_entropy (x y : Word n) : p.spend x y ≤ p.tapeEntropy := by
  have he (s : Bool) : p.info x y s ≤ p.tapeEntropy :=
    p.prior.infoCost_entropy (Law.joint (p.alice x s) (p.bob y s))
  unfold spend
  linarith [he true, he false]

theorem spend_comm (x y : Word n) : p.spend x y ≤ p.communication := by
  have ha := (p.prior.mix (p.alice x false)).nonempty
  have hb := (p.prior.mix (p.bob y false)).nonempty
  have he (s : Bool) : p.info x y s ≤ p.communication := by
    rw [info_eq, communication]
    refine le_trans (Law.infoCost_alphabet _ _) ?_
    rw [Fintype.card_prod, Nat.cast_mul, logb_mul (by positivity) (by positivity)]
  unfold spend
  linarith [he true, he false]

theorem spend_left (hK : 0 < K) (x y : Word n) :
    logb 2 K * p.loseA K x ≤ p.spend x y + 4 := by
  simp only [loseA, Law.dropMass, spend, info_eq]
  linarith [p.prior.drop_left (p.alice x) (p.bob y) false hK,
    p.prior.drop_left (p.alice x) (p.bob y) true hK]

theorem spend_right (hK : 0 < K) (x y : Word n) :
    logb 2 K * p.loseB K y ≤ p.spend x y + 4 := by
  simp only [loseB, Law.dropMass, spend, info_eq]
  linarith [p.prior.drop_right (p.alice x) (p.bob y) false hK,
    p.prior.drop_right (p.alice x) (p.bob y) true hK]

theorem transcript_loss (K : ℕ) (x y : Word n) (s : Bool) :
    (∑ z, (p.transcript x y s z - p.clippedLaw p.left p.right K x y s z)) ≤
      p.prior.stepLoss (p.alice x) K s + p.prior.stepLoss (p.bob y) K s := by
  change (∑ z, (p.prior.avg (fun r => p.localLaw x y s r z) - _)) ≤ _
  simp_rw [clippedLaw, ← Law.avg_sub]
  rw [← Law.avg_sum, Law.stepLoss, Law.stepLoss, ← Law.avg_add]
  exact p.prior.avg_mono fun r =>
    (p.alice x s r).prod_loss (p.left x) (p.bob y s r) (p.right y) K

end
end Scheme
end ExplicitCDS
end


-- Direct/Clip.lean

section

namespace ExplicitCDS.Direct

open Finset Real

noncomputable section

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
  (p : Scheme n R A B) (K : ℕ)

private abbrev Seed (n : ℕ) (A B : Type) := (Word n → A) × (Word n → B)

private def seeds : Law (Seed n A B) := (Law.table p.left).prod (Law.table p.right)

private theorem local_avg (x y : Word n) (f : A × B → ℝ) :
    (seeds p).avg (fun z => f (z.1 x,z.2 y)) =
      ((p.left x).prod (p.right y)).avg f := by
  rw [seeds, Law.prod_avg, Law.prod_avg]
  have h (a : Word n → A) : (Law.table p.right).avg (fun b => f (a x,b y)) =
      (p.right y).avg (fun b => f (a x,b)) :=
    Law.table_avg p.right y (fun b => f (a x,b))
  simp_rw [h]
  exact Law.table_avg p.left x (fun a => (p.right y).avg fun b => f (a,b))

private def weights : Weights n (Seed n A B) R :=
  fun s z r x y => ((K*K:ℕ):ℝ) / 2 *
    ((p.alice x s r).ratio (p.left x) K (z.1 x) * (p.bob y s r).ratio (p.right y) K (z.2 y))

private def atPair (x y : Word n) (s : Bool) (z : A × B) : ℝ :=
  ((K*K:ℕ):ℝ) / 2 * p.trial p.left p.right K s (x,z.1) (y,z.2)

private theorem atPair_eq (x y : Word n) (s : Bool) (z : Seed n A B) :
    p.prior.avg (fun r => weights p K s z r x y) = atPair p K x y s (z.1 x,z.2 y) :=
  p.prior.mul_avg _ _

private theorem scale (x y : Word n) (s : Bool) (z : A × B) :
    ((p.left x).prod (p.right y)).mass z * atPair p K x y s z =
      p.clippedLaw p.left p.right K x y s z / 2 := by
  rw [atPair, ← p.trial_scale p.left p.right K x y s z]
  ring

private theorem mass_le (s : Bool) (x y : Word n) :
    (seeds p).avg (fun z => p.prior.avg fun r => weights p K s z r x y) ≤ 1 := by
  simp_rw [atPair_eq]
  rw [local_avg p x y (atPair p K x y s), Law.avg]
  simp_rw [scale, ← sum_div]
  have hh := sum_le_sum (s:=univ) fun z _ => p.clipped_le p.left p.right K x y s z
  rw [p.transcript_total] at hh
  linarith

private theorem signal_eq (x y : Word n) :
    signal (seeds p) p.prior (weights p K) x y =
      (∑ z, |p.clippedLaw p.left p.right K x y false z -
        p.clippedLaw p.left p.right K x y true z|) / 2 := by
  unfold signal
  simp_rw [atPair_eq]
  rw [local_avg p x y (fun z => |atPair p K x y false z - atPair p K x y true z|),
    Law.avg, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← abs_of_nonneg (((p.left x).prod (p.right y)).nonneg z), ← abs_mul, mul_sub,
    scale, scale, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem approximation (x y : Word n) :
    |signal (seeds p) p.prior (weights p K) x y - p.distance x y| ≤
      p.loseA K x + p.loseB K y := by
  let c := p.clippedLaw p.left p.right K x y
  let t := p.transcript x y
  have hh (z : A × B) :
      abs (|c false z - c true z| - |t false z - t true z|) ≤
        (t false z - c false z) + (t true z - c true z) := by
    have hu := abs_sub_abs_le_abs_sub (c false z - c true z) (t false z - t true z)
    have hv := abs_sub_abs_le_abs_sub (t false z - t true z) (c false z - c true z)
    rw [abs_sub_comm (t false z - t true z)] at hv
    refine (abs_sub_le_iff.mpr ⟨hu,hv⟩).trans ?_
    have h₀ : c false z ≤ t false z := p.clipped_le _ _ _ _ _ _ _
    have h₁ : c true z ≤ t true z := p.clipped_le _ _ _ _ _ _ _
    rw [abs_le]
    constructor <;> linarith
  rw [signal_eq, Scheme.distance, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ => hh z)).trans ?_)
  rw [sum_add_distrib]
  unfold t c Scheme.loseA Scheme.loseB Law.dropMass
  linarith [p.transcript_loss K x y false, p.transcript_loss K x y true]

theorem clipped_signal (k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (W : Weights n Ω R),
      Good μ p.prior W (2*(k:ℝ)) ∧ ∀ x y, |signal μ p.prior W x y - p.distance x y| ≤
        p.loseA (2^k) x + p.loseB (2^k) y := by
  let l := (2:ℕ)^k
  refine ⟨Seed n A B,inferInstance,seeds p,weights p l,⟨?_,?_,mass_le p l⟩,approximation p l⟩
  · intro s z r
    refine ⟨fun x => ((l*l:ℕ):ℝ)/2 * (p.alice x s r).ratio (p.left x) l (z.1 x),
      fun y => (p.bob y s r).ratio (p.right y) l (z.2 y), fun x y => ?_⟩
    exact (mul_assoc _ _ _).symm
  · intro s z r x y
    have hu := (p.alice x s r).ratio_mem (p.left x) l (z.1 x)
    have hv := (p.bob y s r).ratio_mem (p.right y) l (z.2 y)
    refine ⟨mul_nonneg (by positivity) (mul_nonneg hu.1 hv.1), ?_⟩
    refine (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right hu.1 hv.2).trans hu.2)).trans ?_
    unfold l
    rw [two_mul, rpow_add (by norm_num : (0:ℝ) < 2), rpow_natCast]
    push_cast
    linarith [sq_nonneg ((2:ℝ)^k)]

end
end Direct
end ExplicitCDS
end


-- Lower/Cells.lean

section

namespace ExplicitCDS

open Finset

noncomputable section

variable {n : ℕ}

def total (b : Bool) (f : Word n → Word n → ℝ) :=
  ∑ x, ∑ y, if ip x y = b then f x y else 0

def size (n : ℕ) (b : Bool) := total b (fun (_ _ : Word n) => 1)

def side (n : ℕ) : ℝ := 2^n

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_sq (n : ℕ) : side n ^ 2 = 4^n := by
  rw [side, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem total_add (f : Word n → Word n → ℝ) :
    total false f + total true f = ∑ x, ∑ y, f x y := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by cases ip x y <;> simp

theorem ip_swap (x y : Word n) : ip x y = ip y x := by simp [ip, Bool.and_comm]

theorem total_swap (b) (f : Word n → Word n → ℝ) :
    total b (fun x y => f y x) = total b f := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ip_swap]

private def flipAt (i : Fin n) (y : Word n) : Word n :=
  fun j => if i = j then !(y j) else y j

private theorem flip_twice (i : Fin n) (y : Word n) : flipAt i (flipAt i y) = y := by
  funext j
  by_cases h : i = j <;> simp [flipAt,h]

private theorem flip_false (x y : Word n) (i : Fin n) (hx : x i = true) (hy : y i = false) :
    ip x (flipAt i y) = !(ip x y) := by
  have he : (univ.filter fun j => x j && flipAt i y j) =
      insert i (univ.filter fun j => x j && y j) := by
    ext j
    by_cases h : i = j
    · subst j; simp [flipAt,hx,hy]
    · simp [flipAt,h,Ne.symm h]
  have hi : i ∉ (univ.filter fun j => x j && y j) := by simp [hy]
  unfold ip
  rw [he, card_insert_of_notMem hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem flip_ip (x y : Word n) (i : Fin n) (hx : x i = true) :
    ip x (flipAt i y) = !(ip x y) := by
  cases h : y i with
  | false => exact flip_false x y i hx h
  | true =>
    have he := flip_false x (flipAt i y) i hx (by simp [flipAt,h])
    rw [flip_twice] at he
    rw [he, Bool.not_not]

private theorem row_total (x : Word n) (c : ℝ) :
    (∑ y, if ip x y = false then c else 0) - (∑ y, if ip x y = true then c else 0) =
      if x = (fun _ => false) then side n * c else 0 := by
  by_cases h : x = (fun _ => false)
  · subst x
    simp [ip, side, Word]
  simp only [h, ↓reduceIte, sub_eq_zero]
  obtain ⟨i,hi⟩ : ∃ i, x i = true := by
    by_contra! h'
    exact h (funext fun i => Bool.eq_false_iff.mpr (h' i))
  let σ : Equiv.Perm (Word n) := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  rw [← Equiv.sum_comp σ (fun y => if ip x y = false then c else 0)]
  refine sum_congr rfl fun y _ => ?_
  change (if ip x (flipAt i y) = false then c else 0) = _
  rw [flip_ip _ _ _ hi]
  simp

theorem total_left (f : Word n → ℝ) :
    total false (fun x _ => f x) - total true (fun x _ => f x) =
      side n * f (fun _ => false) := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [row_total]
  simp

theorem size_gap (n : ℕ) : size n false - size n true = side n := by
  simpa [size] using total_left (fun _ : Word n => (1:ℝ))

theorem size_sum (n : ℕ) : size n false + size n true = 4^n := by
  unfold size
  rw [total_add, ← side_sq]
  simp [side, Word, sq]

theorem size_pos (hn : 1 ≤ n) (b : Bool) : 0 < size n b := by
  have hl : 1 < side n := one_lt_pow₀ (by norm_num) (by omega)
  have he := size_sum n
  rw [← side_sq] at he
  cases b <;> nlinarith [size_gap n]

theorem mean_eq (b) (f : Word n → Word n → ℝ) : classMean b f = total b f / size n b := by
  have he : ((univ.filter fun z : Word n × Word n => ip z.1 z.2 = b).card : ℝ) =
      size n b := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  dsimp only [classMean]
  rw [he, sum_filter, Fintype.sum_prod_type]
  rfl

theorem size_mean (hn : 1 ≤ n) (b) (f : Word n → Word n → ℝ) :
    size n b * classMean b f = total b f := by
  rw [mean_eq, mul_div_cancel₀ _ (size_pos hn b).ne']

end
end ExplicitCDS
end


-- Lower/Means.lean

section

namespace ExplicitCDS

open Finset

noncomputable section

variable {n : ℕ} {b : Bool} {f g : Word n → Word n → ℝ}

theorem mean_mono (h : ∀ x y, ip x y = b → f x y ≤ g x y) :
    classMean b f ≤ classMean b g := by
  dsimp only [classMean]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun z hz => h z.1 z.2 (mem_filter.mp hz).2) (Nat.cast_nonneg _)

theorem mean_add (b) (f g : Word n → Word n → ℝ) :
    classMean b (fun x y => f x y + g x y) = classMean b f + classMean b g := by
  simp only [classMean, sum_add_distrib, add_div]

theorem mean_sub (b) (f g : Word n → Word n → ℝ) :
    classMean b (fun x y => f x y - g x y) = classMean b f - classMean b g := by
  simp only [classMean, sum_sub_distrib, sub_div]

theorem mean_mul (b) (c : ℝ) (f : Word n → Word n → ℝ) :
    classMean b (fun x y => c * f x y) = c * classMean b f := by
  simp only [classMean, ← mul_sum, mul_div_assoc]

theorem mean_const (hn : 1 ≤ n) (b) (c : ℝ) :
    classMean b (fun (_ _ : Word n) => c) = c := by
  have he : c * size n b = total b (fun _ _ : Word n => c) := by
    simp only [size, total, mul_sum, mul_ite, mul_zero, mul_one]
  rw [mean_eq, ← he, mul_div_cancel_right₀ _ (size_pos hn b).ne']

theorem mean_nonneg (b) (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ classMean b f := by
  dsimp only [classMean]
  exact div_nonneg (sum_nonneg (fun z _ => hf _ _)) (Nat.cast_nonneg _)

theorem mean_lower (hn : 1 ≤ n) {c : ℝ} (hf : ∀ x y, ip x y = b → c ≤ f x y) :
    c ≤ classMean b f := (mean_const hn b c).symm.trans_le (mean_mono hf)

theorem mean_upper (hn : 1 ≤ n) {c : ℝ} (hf : ∀ x y, ip x y = b → f x y ≤ c) :
    classMean b f ≤ c := (mean_mono hf).trans_eq (mean_const hn b c)

theorem mean_swap (b) (f : Word n → Word n → ℝ) :
    classMean b (fun x y => f y x) = classMean b f := by
  rw [mean_eq, total_swap, mean_eq]

/-- Passing from either class to the zero class costs only the possible
contribution of the all-zero word. -/
theorem move_left (hn : 1 ≤ n) (b : Bool) (d : Word n → ℝ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) :
    classMean false (fun x _ => d x) ≤ classMean b (fun x _ => d x) + 2/side n := by
  have hs := side_pos n
  cases b with
  | false => exact le_add_of_nonneg_right (by positivity)
  | true =>
    have hsum := size_sum n
    rw [← side_sq] at hsum
    have hw := size_gap n
    have h1 : side n ≤ size n false * (2/side n) := by
      rw [← mul_div_assoc, le_div_iff₀ hs]
      nlinarith
    have hf := mean_nonneg true (f:=fun x _ => d x) (fun x _ => (hd x).1)
    have h2 := mul_nonneg (sub_nonneg.mpr (show size n true ≤ size n false by linarith)) hf
    have h3 := total_left d
    rw [← size_mean hn, ← size_mean hn] at h3
    apply le_of_mul_le_mul_left _ (size_pos hn false)
    linarith [mul_le_of_le_one_right hs.le (hd (fun _ => false)).2]

end
end ExplicitCDS
end


-- Lower/Retention.lean

section

namespace ExplicitCDS.Scheme

open Real

noncomputable section

variable {n K k M : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B) {g : ℝ}

theorem classInfo_nn (b : Bool) : 0 ≤ p.classInfo b :=
  mean_nonneg b p.spend_nn

theorem classInfo_entropy (hn : 1 ≤ n) (b : Bool) : p.classInfo b ≤ p.tapeEntropy :=
  mean_upper hn fun x y _ => p.spend_entropy x y

theorem classInfo_comm (hn : 1 ≤ n) (b : Bool) : p.classInfo b ≤ p.communication :=
  mean_upper hn fun x y _ => p.spend_comm x y

end
end Scheme
end ExplicitCDS
end


-- Direct/Info.lean

section

namespace ExplicitCDS.Direct

open Finset Real

noncomputable section

variable {n : ℕ}

private theorem move (hn : 1 ≤ n) (b c : Bool) (d : Word n → ℝ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1) :
    classMean c (fun x _ => d x) ≤ classMean b (fun x _ => d x) + 2/side n := by
  cases c
  · exact move_left hn b d hd
  cases b
  · let f := fun (x _ : Word n) => d x
    have hu : classMean true f ≤ 1 := mean_upper hn fun x _ _ => (hd x).2
    have he := total_left d
    rw [← size_mean hn, ← size_mean hn] at he
    have hside := side_pos n
    have hs := size_sum n
    rw [← side_sq] at hs
    have h₀ := size_gap n
    have h₁ : side n ≤ size n false * (2/side n) := by
      rw [← mul_div_assoc,le_div_iff₀ hside]
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hu hside.le
    rw [← h₀, sub_mul, mul_one] at hh
    apply le_of_mul_le_mul_left _ (size_pos hn false)
    unfold f at hh
    linarith [mul_nonneg hside.le (hd (fun _ => false)).1]
  · exact le_add_of_nonneg_right (div_nonneg (by norm_num) (side_pos n).le)

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] (p : Scheme n R A B)
    {g : ℝ} {K : ℕ}

private theorem losses (hn : 1 ≤ n) (b c : Bool) (hs : 64 ≤ g * side n)
    (hpos : 0 < K) (hl : 0 < logb 2 K) (hk : 64 * (p.classInfo b + 4) ≤ g * logb 2 K) :
    classMean c (fun x y => p.loseA K x + p.loseB K y) ≤ 6*g/64 := by
  have bound (d : Word n → Word n → ℝ)
      (hm : classMean c d ≤ classMean b d + 2/side n)
      (hc : ∀ x y, logb 2 K * d x y ≤ p.spend x y + 4) :
      classMean c d ≤ 3*g/64 := by
    have ha := mean_mono (b:=b) (f:=fun x y => logb 2 K * d x y)
      (g:=fun x y => p.spend x y + 4) (fun x y _ => hc x y)
    rw [mean_mul, mean_add, mean_const hn] at ha
    change logb 2 K * classMean b d ≤ p.classInfo b + 4 at ha
    have h₀ : classMean b d ≤ g/64 := by
      apply le_of_mul_le_mul_left _ hl
      linarith
    have h₁ : 2/side n ≤ 2*g/64 := by
      rw [div_le_iff₀ (side_pos n)]
      linarith
    linarith
  have a := bound (fun x _ => p.loseA K x)
    (move hn b c _ (fun x => p.prior.drop_mem (p.alice x) K)) (p.spend_left hpos)
  have he (z : Bool) : classMean z (fun _ y => p.loseB K y) =
      classMean z (fun x _ => p.loseB K x) := mean_swap z _
  have j := bound (fun _ y => p.loseB K y)
    (by rw [he c,he b]; exact move hn b c _ (fun y => p.prior.drop_mem (p.bob y) K))
    (p.spend_right hpos)
  rw [mean_add]
  linarith

private theorem clipped_bias (hn : 1 ≤ n) (b : Bool) (hs : 64 ≤ g * side n)
    (hpos : 0 < K) (hl : 0 < logb 2 K) (hk : 64 * (p.classInfo b + 4) ≤ g * logb 2 K)
    (hgap : g ≤ classMean true p.distance - classMean false p.distance)
    (f : Word n → Word n → ℝ) (he : ∀ x y, |f x y - p.distance x y| ≤
      p.loseA K x + p.loseB K y) : g/4 ≤ |QuantumCDS.bias f| := by
  have h (c : Bool) : |classMean c f - classMean c p.distance| ≤ 6*g/64 := by
    refine abs_sub_le_iff.mpr ⟨?_,?_⟩
    · rw [← mean_sub]
      exact (mean_mono (fun x y _ => (abs_sub_le_iff.mp (he x y)).1)).trans
        (losses p hn b c hs hpos hl hk)
    · rw [← mean_sub]
      exact (mean_mono (fun x y _ => (abs_sub_le_iff.mp (he x y)).2)).trans
        (losses p hn b c hs hpos hl hk)
  have hf (c : Bool) : classMean c f ≤ 3 := by
    apply mean_upper hn
    intro x y _
    have hd : p.distance x y ≤ 1 := by
      have hh : 0 ≤ p.common x y := sum_nonneg fun z _ =>
        le_min (p.transcript_nonneg _ _ _ z) (p.transcript_nonneg _ _ _ z)
      rw [p.common_eq] at hh
      linarith
    have ha : p.loseA K x ≤ 1 := (p.prior.drop_mem (p.alice x) K).2
    have hb : p.loseB K y ≤ 1 := (p.prior.drop_mem (p.bob y) K).2
    linarith [(abs_sub_le_iff.mp (he x y)).1]
  have hw : (classMean false f + classMean true f)/(2*side n) ≤ 3*g/64 := by
    have := side_pos n
    rw [div_le_iff₀ (by positivity)]
    linarith [hf false,hf true]
  have hb : QuantumCDS.bias f = (classMean false f - classMean true f)/2 +
      (classMean false f + classMean true f)/(2*side n) := QuantumCDS.bias_eq_classMeans hn f
  apply le_trans _ (neg_le_abs _)
  have hg : 0 ≤ g := le_of_mul_le_mul_right (by rw [zero_mul]; linarith : 0 * side n ≤ g * side n) (side_pos n)
  linarith [(abs_sub_le_iff.mp (h false)).1,(abs_sub_le_iff.mp (h true)).2]

theorem information_of_signal (main : HardSignal) : InformationBound := by
  intro g hg hu
  obtain ⟨d,hd,m,h⟩ := main (g/4) (by positivity)
  obtain ⟨k,hk⟩ := QuantumCDS.side_threshold (show 0 < g/64 by positivity)
  obtain ⟨j,hj⟩ := exists_nat_ge ((2048/(d*g))^2)
  refine ⟨d*g/256,by positivity,max (max k m) j,?_⟩
  intro n hn R A B _ _ _ p hgap
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := hk n (le_of_max_le_left ha)
  have hs : 64 ≤ g * side n := by
    change 1 / side n ≤ g / 64 at hn₂
    rw [div_le_div_iff₀ (side_pos n) (by norm_num)] at hn₂
    linarith
  have ht := le_sqrt_of_sq_le (hj.trans (Nat.cast_le.mpr hb))
  rw [div_le_iff₀ (by positivity)] at ht
  have hc (b : Bool) : d*g/256 * sqrt n ≤ p.classInfo b := by
    let l := ⌈64 * (p.classInfo b + 4) / g⌉₊
    have hu' : 64 * (p.classInfo b + 4) / g ≤ (l:ℝ) := Nat.le_ceil _
    have hi := p.classInfo_nn b
    have hl : logb 2 ((2^l:ℕ):ℝ) = l := by
      push_cast
      rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
    obtain ⟨Ω,_,μ,W,hW,happ⟩ := clipped_signal p l
    have hz := clipped_bias p hn₁ b hs (K:=2^l) (by positivity)
      (by rw [hl]; exact lt_of_lt_of_le (by positivity) hu')
      (by rw [hl,mul_comm g]; exact (div_le_iff₀ hg).mp hu') hgap _ happ
    have hlow := h n (le_of_max_le_right ha) _ (by positivity) Ω R μ p.prior W hW hz
    have hceil : (l:ℝ) < 64 * (p.classInfo b + 4) / g + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul := (lt_div_iff₀ hg).mp (sub_lt_iff_lt_add.mpr hceil)
    linarith [mul_le_mul_of_nonneg_right hlow hg.le]
  exact ⟨hc, (hc false).trans (p.classInfo_comm hn₁ false),
    (hc false).trans (p.classInfo_entropy hn₁ false)⟩

end
end Direct
end ExplicitCDS
end


-- Lower/Errors.lean

section

namespace ExplicitCDS

open Finset

namespace Scheme

variable {n : ℕ} {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (p : Scheme n R A B) {e d : ℝ}

/-- The overlap of the transcript laws is at most the sum of the two
decoding errors, even when the referee randomizes. -/
theorem distance_of_decoder (x y : Word n) (zero : A × B → ℝ)
    (hz : ∀ z, zero z ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : 1 - e ≤ ∑ z, p.transcript x y false z * zero z)
    (h₁ : (∑ z, p.transcript x y true z * zero z) ≤ e) :
    1 - 2*e ≤ p.distance x y := by
  have hover : p.common x y ≤
      ∑ z, (p.transcript x y false z * (1 - zero z) + p.transcript x y true z * zero z) := by
    refine sum_le_sum fun z _ => ?_
    have h := add_le_add
      (mul_le_mul_of_nonneg_right
        (min_le_left (p.transcript x y false z) (p.transcript x y true z))
        (sub_nonneg.mpr (hz z).2))
      (mul_le_mul_of_nonneg_right
        (min_le_right (p.transcript x y false z) (p.transcript x y true z)) (hz z).1)
    simpa only [mul_sub, mul_one, sub_add_cancel] using h
  simp only [common_eq, sum_add_distrib, mul_sub, mul_one, sum_sub_distrib,
    transcript_total] at hover
  linarith

theorem distance_of_simulator (x y : Word n) (sim : Law (A × B))
    (hs : ∀ s, (∑ z, |p.transcript x y s z - sim.mass z|) / 2 ≤ d) :
    p.distance x y ≤ 2*d := by
  have h : (∑ z, |p.transcript x y false z - p.transcript x y true z|) ≤
      ∑ z, (|p.transcript x y false z - sim.mass z| +
        |p.transcript x y true z - sim.mass z|) := by
    refine sum_le_sum fun z _ => ?_
    rw [abs_sub_comm (p.transcript x y true z)]
    exact abs_sub_le _ _ _
  rw [sum_add_distrib] at h
  unfold distance
  linarith [hs false, hs true]

theorem gap_of_errors (hp : p.Errors e d) (hn : 1 ≤ n) :
    1 - 2*e - 2*d ≤ classMean true p.distance - classMean false p.distance := by
  obtain ⟨⟨zero, hz, hdec⟩, hsim⟩ := hp
  refine sub_le_sub (mean_lower hn ?_) (mean_upper hn ?_)
  · intro x y hxy
    exact p.distance_of_decoder x y (zero x y) (hz x y)
      (hdec x y hxy).1 (hdec x y hxy).2
  · intro x y hxy
    obtain ⟨sim, hs⟩ := hsim x y hxy
    exact p.distance_of_simulator x y sim hs

end Scheme

theorem fixed_of_information (h : InformationBound) : FixedErrorBound := by
  intro e d he hd hed
  obtain ⟨c, hc, n₀, hbound⟩ := h (1 - 2*e - 2*d) (by linarith) (by linarith)
  refine ⟨c, hc, max 1 n₀, ?_⟩
  intro n hn R A B _ _ _ p hp
  obtain ⟨hn₁, hn₀⟩ := max_le_iff.mp hn
  exact hbound n hn₀ R A B p (p.gap_of_errors hp hn₁)

theorem imperfect_of_information (h : InformationBound) : ClassicalLowerBound := by
  obtain ⟨c, hc, n₀, hbound⟩ := fixed_of_information h (1/10) (1/10)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn R A B _ _ _ p hp
  exact (hbound n hn R A B p hp).2

end ExplicitCDS
end


-- Proofs.lean

section

namespace QuantumCDS

end QuantumCDS

namespace ExplicitCDS

open Direct

/-- Encode a sampled difference of transcript laws in a diagonal state. -/
theorem signal_lower : HardSignal :=
  signal_bound sampling (hard_list QuantumCDS.recovery_bound)

theorem information : InformationBound := information_of_signal signal_lower

end ExplicitCDS
end

open SqrtCDS

theorem solution : ExplicitCDS.ClassicalLowerBound :=
  ExplicitCDS.imperfect_of_information ExplicitCDS.information
