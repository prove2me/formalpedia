-- Prove2me | Definitions.hex_b8.hex_e7.Def_DVLaw
-- name    : DVLaw
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:38:44.807472+00:00
-- url     : https://prove2.me/theorems/b8e710b7-75ea-5480-82bd-1f0a426834e6
-- title:
--   Spectral overlaps and channels conditioned on a mask
-- statement:
--   The overlap of eigenbases represents a trace moment as a classical average. Random masks select which coordinates to erase. Conditional channels, their tensor products and a binary measurement relate entropy loss to the resulting classical statistics.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Affinity, CapacityGap.BellTensor, CapacityGap.MaskAction, CapacityGap.FlagEntropy.

import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Definitions.hex_6f.hex_e7.Def_ECBase05
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

section

/- CapacityGap.Affinity -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

def logState (a : DensityMatrix d) : Mat d := spectral (basis a) (Real.log ∘ a.weights)
/-- Umegaki trace formula in nats; its use below requires support inclusion. -/
def relativeEntropy (a b : DensityMatrix d) : ℝ :=
  (a.matrix * (logState a - logState b)).trace.re

/-- The overlap of the two actual ONBs, including degeneracies as separate basis indices. -/
def mix (U V : unitary (Mat d)) (i j : d) : ℝ :=
  Complex.normSq (((star U * V : unitary (Mat d)) : Mat d) i j)

theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h

theorem spectral_pair (U V : unitary (Mat d)) (f g : d → ℝ) :
    (spectral U f * spectral V g).trace.re = ∑ i, ∑ j, f i * g j * mix U V i j := by
  let F : Mat d := Matrix.diagonal fun i => (f i : ℂ)
  let G : Mat d := Matrix.diagonal fun i => (g i : ℂ)
  let B := star U * V
  have hcyc : (spectral U f * spectral V g).trace = (F * (B : Mat d) * G * (star B : unitary (Mat d))).trace := by
    unfold spectral
    simp only [Unitary.conjStarAlgAut_apply, B, F, G, Submonoid.coe_mul, star_mul, star_star,
      Unitary.coe_star, Matrix.mul_assoc]
    rw [← Matrix.trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := F * (B : Mat d) * G), F, G, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Unitary.coe_star, Matrix.star_apply, Complex.re_sum, mix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)).re = _
  rw [show (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)) =
    (f i : ℂ) * (g j : ℂ) * ((B : Mat d) i j * conj ((B : Mat d) i j)) by rw [Complex.star_def]; ring]
  simp [Complex.mul_conj, ← Complex.ofReal_mul, B]

theorem same_log (a : DensityMatrix d) :
    (a.matrix * logState a).trace.re = ∑ i, a.weights i * Real.log (a.weights i) := by
  conv_lhs => rw [← spectral_weights a]
  unfold logState spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (basis a : Mat d) * (basis a : Mat d) = 1 from Unitary.coe_star_mul_self _,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul]

/-- Spectral-pair representation of the true matrix relative entropy. -/
theorem relativeEntropy_pairs (a b : DensityMatrix d) :
    relativeEntropy a b = ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
      (Real.log (a.weights i) - Real.log (b.weights j)) := by
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, same_log]
  have hcross := spectral_pair (basis a) (basis b) a.weights (Real.log ∘ b.weights)
  rw [spectral_weights] at hcross
  change (_ - (a.matrix * spectral (basis b) (Real.log ∘ b.weights)).trace.re) = _
  rw [hcross, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [← mul_one (a.weights i * _), ← mix_row (basis a) (basis b) i, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  ring

/-- Spectral affinity for arbitrary density matrices whose positive eigenmasses
are supported on the second state. Both logarithms are the actual matrix logs
on support, with the standard zero extension. -/
theorem jensen_affinity (a b : DensityMatrix d)
    (hsupp : ∀ i j, 0 < a.weights i → b.weights j = 0 → mix (basis a) (basis b) i j = 0) :
    Real.exp (-(relativeEntropy a b)/2) ≤ (root a * root b).trace.re := by
  let μ (t : d × d) := a.weights t.1 * mix (basis a) (basis b) t.1 t.2
  let L (t : d × d) := (Real.log (b.weights t.2) - Real.log (a.weights t.1))/2
  have hμ : (∑ t, μ t) = 1 := by
    simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have hmean : (∑ t, μ t * L t) = -relativeEntropy a b / 2 := by
    rw [relativeEntropy_pairs, Fintype.sum_prod_type]
    simp only [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [μ, L]
    ring
  have hexp := convexOn_exp.map_sum_le (t := Finset.univ) (p := L)
    (w := μ) (fun t _ => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)) hμ
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, hmean] at hexp
  apply hexp.trans_eq
  rw [root, root, spectral_pair, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (b.weights j) - Real.log (a.weights i))/2) = _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [hsupp i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hbp, Real.exp_log hap,
    Real.sqrt_div (b.weights_nonneg _)]
  field_simp [(Real.sqrt_pos.2 hap).ne']
  rw [← Real.sq_sqrt (a.weights_nonneg i)]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

private def vec (A : Mat d) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)
omit [DecidableEq d] in
private theorem vec_pair (A B : Mat d) : ⟪vec A,vec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold vec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct, mul_comm]

omit [DecidableEq d] in
private theorem vec_sq (A : Mat d) : ‖vec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, vec_pair]
  rfl

omit [DecidableEq d] in
private theorem cs (A B : Mat d) : (Aᴴ * B).trace.re ≤ ‖vec A‖ * ‖vec B‖ := by
  rw [← vec_pair]
  exact re_inner_le_norm (𝕜 := ℂ) (vec A) (vec B)

theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using! htr

/-- Loewner domination excludes all spectral pairs with positive numerator
and zero denominator. Multiplicities and both kernels are allowed. -/
theorem kernel_orthogonality_of_le (a b : DensityMatrix d) {K : ℝ}
    (hdom : a.matrix ≤ K • b.matrix) (i j : d)
    (ha : 0 < a.weights i) (hb : b.weights j = 0) : mix (basis a) (basis b) i j = 0 := by
  let e (k : d) : ℝ := if k=j then 1 else 0
  let D := spectral (basis b) e
  have hD : D.PosSemidef := spectral_psd _ e (fun k => by simp [e]; split <;> norm_num)
  have hmono := trace_mono _ hD hdom
  rw [Matrix.mul_smul, Matrix.trace_smul] at hmono
  have haD : (D*a.matrix).trace.re = ∑ k, a.weights k * mix (basis a) (basis b) k j := by
    rw [Matrix.trace_mul_comm]
    have hh := spectral_pair (basis a) (basis b) a.weights e
    rw [spectral_weights] at hh
    simpa [D, e, mul_ite, ite_mul] using! hh
  have hbD : (D*b.matrix).trace = 0 := by
    conv_lhs => rw [← spectral_weights b]
    unfold D spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hz : (fun k => (e k : ℂ) * (b.weights k : ℂ)) = 0 := by
      funext k
      by_cases h : k=j <;> simp_all [e]
    rw [hz, Matrix.diagonal_zero', map_zero, Matrix.trace_zero]
  rw [haD, hbD, smul_zero] at hmono
  have ht : (a.weights i * mix (basis a) (basis b) i j) ≤ 0 :=
    (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => mul_nonneg
      (a.weights_nonneg k) (show 0 ≤ mix (basis a) (basis b) k j from Complex.normSq_nonneg _)) (Finset.mem_univ i)).trans hmono
  exact le_antisymm (nonpos_of_mul_nonpos_right ht ha) (Complex.normSq_nonneg _)

theorem root_eq_cfc (a : DensityMatrix d) : root a = CFC.sqrt a.matrix := by
  have h := CFC.sqrt_mul_self (root a) (root_psd a).nonneg
  rw [root_sq] at h
  exact h.symm

/-- The support hypothesis in the affinity bound holds after averaging unitary
conjugates whenever one branch is the identity. -/
theorem le_card_smul_twirl {T : Type*} [Fintype T] [Nonempty T] (a b : DensityMatrix d)
    (U : T → unitary (Mat d)) (j : T) (hid : U j = 1)
    (havg : b.matrix = (Fintype.card T : ℝ)⁻¹ •
      (∑ k, (U k : Mat d) * a.matrix * (U k : Mat d)ᴴ)) :
    a.matrix ≤ (Fintype.card T : ℝ) • b.matrix := by
  rw [havg, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := T)), one_smul]
  simpa only [hid, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using!
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      (a.positive.mul_mul_conjTranspose_same (U k : Mat d)).nonneg) (Finset.mem_univ j)

/-- The Moore–Penrose inverse square root, assigning zero on the kernel. -/
def invRoot (b : DensityMatrix d) : Mat d :=
  spectral (basis b) (fun j => (Real.sqrt (b.weights j))⁻¹)

/-- The positive half moment of the log likelihood ratio under the
spectral-pair law of the two density matrices. -/
def halfMoment (a b : DensityMatrix d) : ℝ :=
  ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2)

/-- The order-two sandwiched collision quantity, finite on the supported
pair and with the inverse set to zero on zero eigenspaces. -/
def collision (a b : DensityMatrix d) : ℝ :=
  let B := root a * invRoot b * root a
  (B*B).trace.re

theorem positive_half_jensen (a b : DensityMatrix d) :
    Real.exp (relativeEntropy a b / 2) ≤ halfMoment a b := by
  let μ (t : d × d) := a.weights t.1 * mix (basis a) (basis b) t.1 t.2
  let L (t : d × d) := (Real.log (a.weights t.1) - Real.log (b.weights t.2))/2
  have hμ : (∑ t, μ t) = 1 := by
    simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have hmean : (∑ t, μ t * L t) = relativeEntropy a b / 2 := by
    rw [relativeEntropy_pairs, Fintype.sum_prod_type]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [μ, L]
    ring
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (p := L)
    (w := μ) (fun _ _ => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)) hμ
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, hmean, Fintype.sum_prod_type, μ, L, halfMoment] using! h

/-- Hilbert–Schmidt Cauchy–Schwarz bounds the actual spectral-pair moment
by the sandwiched collision. No commutativity or invertibility is needed. -/
theorem positive_half_collision (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    halfMoment a b ≤ Real.sqrt (collision a b) := by
  let X := root a
  let Z := invRoot b
  let B := X*Z*X
  have hX : Xᴴ = X := (root_psd a).isHermitian.eq
  have hZ : Zᴴ = Z := (spectral_psd (basis b) _ (fun j => inv_nonneg.mpr (Real.sqrt_nonneg (b.weights j)))).isHermitian.eq
  have hB : Bᴴ = B := by simp [B, hX, hZ, Matrix.mul_assoc]
  have hnX : ‖vec X‖=1 := by
    have h := vec_sq X
    rw [hX, show X*X = a.matrix from root_sq a, a.normalized, Complex.one_re] at h
    nlinarith only [h, norm_nonneg (vec X)]
  have hnB : ‖vec B‖ = Real.sqrt (collision a b) := by
    rw [← Real.sqrt_sq (norm_nonneg (vec B)), vec_sq, hB]
    rfl
  have hc := cs X B
  rw [hX, hnX, hnB, one_mul] at hc
  apply le_trans (le_of_eq _) hc
  let g (k : d) := a.weights k * Real.sqrt (a.weights k)
  have hprod : spectral (basis a) g = a.matrix * X := by
    conv_rhs => rw [← spectral_weights a]
    unfold X root spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext k
    simp [g]
  have htr : (X*B).trace = ((a.matrix * X) * Z).trace := by
    rw [show X*B = (X*X*Z)*X by dsimp [B]; noncomm_ring, Matrix.trace_mul_comm _ X]
    rw [← root_sq a]
    change (X*(X*X*Z)).trace = (X*X*X*Z).trace
    simp only [Matrix.mul_assoc]
  rw [htr, ← hprod]
  change halfMoment a b = (spectral (basis a) g * spectral (basis b) _).trace.re
  rw [spectral_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change a.weights i * mix (basis a) (basis b) i j *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2) =
      (a.weights i * Real.sqrt (a.weights i)) * (Real.sqrt (b.weights j))⁻¹ * _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [kernel_orthogonality_of_le a b hd i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hap, Real.exp_log hbp,
    Real.sqrt_div (a.weights_nonneg _), div_eq_mul_inv]
  ring

end Nonadditivity.Affinity

end
end

section

/- CapacityGap.BellTensor -/
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker

variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]

def tensorUnitary (U : unitary (Matrix d d ℂ)) (V : unitary (Matrix e e ℂ)) : unitary (Matrix (d×e) (d×e) ℂ) :=
  ⟨(U : Matrix d d ℂ) ⊗ₖ (V : Matrix e e ℂ),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
    change ((star U : Matrix d d ℂ)*(U : Matrix d d ℂ)) ⊗ₖ ((star V : Matrix e e ℂ)*(V : Matrix e e ℂ))=1
    rw [Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,Matrix.one_kronecker_one]⟩

end Nonadditivity.BellTensor

end
end

section

/- CapacityGap.MaskAction -/
noncomputable section
namespace Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]

def erase (b : Fin m → Bool) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i => if b i then 0 else x i

/-- Averaging the characters of the unreported displacements retains exactly
the labels supported on the mask. This includes empty and full masks. -/
theorem maskedCharacter (b : Fin m → Bool) (v : Fin m → ZMod p) :
    (∑ y, ZMod.stdAddChar (∑ i, erase b y i * v i)) /
      (Fintype.card (Fin m → ZMod p) : ℂ) =
      if ∀ i, v i ≠ 0 → b i = true then 1 else 0 := by
  have term (y : Fin m → ZMod p) (i : Fin m) :
      erase b y i * v i = y i * erase b v i := by cases hb : b i <;> simp [erase, hb]
  simp_rw [term, RandomForm.average_linear_character]
  congr 1
  apply propext
  constructor
  · intro h i hi
    specialize h i
    cases hb : b i <;> simp_all [erase]
  · intro h i
    by_cases hz : v i = 0
    · simp [erase, hz]
    · simp [erase, h i hz]

open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The channel conditional on a fixed mask. Its Kraus index is a full random
word whose retained displacement coordinates are set to zero. -/
def conditionalChannel (b : Fin m → Bool) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  KrausChannel.uniformUnitary (fun y => U (erase b y))

/-- For any displacement representation with the Weyl conjugation law, the
actual Kraus map multiplies the trace coefficients by the mask indicator. -/
theorem conditional_coefficient (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (b : Fin m → Bool) (X : Matrix d d ℂ) (v : Fin m → ZMod p) :
    ((conditionalChannel b U).map X * W v).trace =
      if ∀ i, v i ≠ 0 → b i = true then (X * W v).trace else 0 := by
  let D : ℂ := Fintype.card (Fin m → ZMod p)
  have each (y : Fin m → ZMod p) :
      ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v).trace =
      ZMod.stdAddChar (∑ i, y i * v i) * (X * W v).trace := by
    calc
      _ = (X * ((U y : Matrix d d ℂ)ᴴ * W v) * (U y : Matrix d d ℂ)).trace := by
        rw [show (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v =
          (U y : Matrix d d ℂ) * (X * ((U y : Matrix d d ℂ)ᴴ * W v)) by simp [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.mul_assoc, hconj]; simp
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, each,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  change (∑ y, (1 / D) * (ZMod.stdAddChar (∑ i, erase b y i * v i) * (X * W v).trace)) = _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum, one_div, ← div_eq_inv_mul, maskedCharacter]
  split_ifs <;> simp

end Nonadditivity.MaskAction

end
end

section

/- CapacityGap.FlagEntropy -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]

variable {p m : ℕ} [NeZero p]

end Nonadditivity.FlagEntropy

end
end

section

/- CapacityGap.BinaryDPI -/
noncomputable section
namespace Nonadditivity.BinaryDPI
open Entropy QIT
open scoped Matrix MatrixOrder ComplexOrder
open Affinity (Mat)
variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev state (a : DensityMatrix d) := FlagEntropy.toState a

private theorem supports (a b : QIT.State d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    Matrix.Supports a.matrix b.matrix := by
  have H := Matrix.Supports.left_of_posSemidef_add a.pos (Matrix.le_iff.mp hd)
  rw [add_sub_cancel] at H
  intro v hv
  exact H v (by rw [Matrix.smul_mulVec, hv, smul_zero])

private theorem finite_formula (a b : QIT.State d) (h : Matrix.Supports a.matrix b.matrix) :
    a.relativeEntropy b = ((-a.vonNeumann -
      (a.matrix*cfc Real.log b.matrix).trace.re / Real.log 2 : ℝ) : EReal) := by
  rw [QIT.State.relativeEntropy_eq_coe_of_supports _ _ h]
  congr 1
  have he := QIT.State.vonNeumann_psdSupportCompressedState_eq a b.pos h
  have ht := QIT.State.trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero a b.pos h
  have hf : (fun x : ℝ => if x = 0 then 0 else Real.log x) = Real.log := by
    funext x; split <;> simp_all
  rw [hf] at ht
  simp only [QIT.State.relativeEntropyPSDReferenceTraceLogFinite, he]
  change -a.vonNeumann - (psdSupportCompress b.matrix b.pos a.matrix * _).trace.re / Real.log 2 = _
  rw [ht]

theorem actual_relativeEntropy (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    (state a).relativeEntropy (state b) = ((Affinity.relativeEntropy a b / Real.log 2 : ℝ) : EReal) := by
  rw [finite_formula _ _ (supports (state a) (state b) hd)]
  congr 1
  have hlog : cfc Real.log b.matrix = Affinity.logState b := b.positive.isHermitian.cfc_eq _
  have he := FlagEntropy.toState_entropy a
  have hn : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Affinity.relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Affinity.same_log]
  change -(state a).vonNeumann - (a.matrix * cfc Real.log b.matrix).trace.re / Real.log 2 = _
  rw [hlog, sub_div]
  have he' : -(state a).vonNeumann = (∑ i, a.weights i * Real.log (a.weights i))/Real.log 2 := by
    apply (eq_div_iff hn.ne').2
    change (state a).vonNeumann * Real.log 2 = -(∑ i, a.weights i * Real.log (a.weights i)) at he
    linarith only [he]
  rw [he']

/-- Quantum DPI to the two outcomes of the supplied effect.  The false
acceptance bound and the true acceptance probability refer to its Born
probabilities, and the logarithms are natural. -/
theorem binary_test (a b : DensityMatrix d) {K B : ℝ} (hd : a.matrix ≤ K • b.matrix)
    (P : Mat d) (hP : 0 ≤ P) (hP1 : P ≤ 1) (hq : (b.matrix*P).trace.re ≤ B) :
    -(a.matrix*P).trace.re * Real.log B - Real.log 2 ≤ Affinity.relativeEntropy a b := by
  let M := QIT.POVM.binaryOfEffect P (Matrix.nonneg_iff_posSemidef.mp hP) hP1
  let Φ := QIT.Channel.measure M
  let A := Φ.applyState (state a)
  let R := Φ.applyState (state b)
  let t (c : DensityMatrix d) (u : Bool) := (c.matrix*M.effects u).trace.re
  have hpos (c : DensityMatrix d) (u : Bool) : 0 ≤ t c u := (RCLike.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).1
  have dist (c : DensityMatrix d) : (Φ.applyState (state c)).matrix =
      Matrix.diagonal (fun u => (t c u : ℂ)) := by
    change (QIT.Channel.measure M).map (state c).matrix = _
    rw [QIT.Channel.measure_map_state_diagonal M (state c)]
    congr 1
    funext u
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).2
  have hf (c : DensityMatrix d) : t c false = 1-t c true := by
    change (c.matrix*(1-P)).trace.re = 1 - (c.matrix*P).trace.re
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, c.normalized, Complex.sub_re]
    rfl
  have hm : A.matrix ≤ K • R.matrix := by
    have h := Φ.mapsPositive _ (Matrix.le_iff.mp hd)
    rw [map_sub, Φ.map.map_smul_of_tower] at h
    exact h
  have hdata := QIT.State.relativeEntropy_dataProcessing_channel_ge (state a) (state b) Φ
  rw [actual_relativeEntropy a b hd] at hdata
  change A.relativeEntropy R ≤ _ at hdata
  rw [finite_formula A R (supports A R hm), EReal.coe_le_coe_iff] at hdata
  have tr : (A.matrix*cfc Real.log R.matrix).trace.re =
      t a false * Real.log (t b false) + t a true * Real.log (t b true) := by
    rw [show A.matrix = _ from dist a, show R.matrix = _ from dist b,
      QIT.cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]
    simp [← Complex.ofReal_mul, add_comm]
  rw [tr] at hdata
  have hlog := Real.log_pos one_lt_two
  have hs : A.vonNeumann ≤ 1 := by
    simpa [QIT.log2, hlog.ne'] using! A.vonNeumann_le_log_card
  have hfalse : t a false * Real.log (t b false) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (hpos a false) (Real.log_nonpos (hpos b false) (by rw [hf]; linarith only [hpos b true]))
  have htrue : t a true * Real.log (t b true) ≤ t a true * Real.log B := by
    by_cases hz : t b true = 0
    · have hle := Affinity.trace_mono P (Matrix.nonneg_iff_posSemidef.mp hP) hd
      rw [Matrix.trace_mul_comm P a.matrix, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm P b.matrix] at hle
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      change t a true ≤ K*t b true at hle
      have ht : t a true = 0 := by rw [hz, mul_zero] at hle; exact le_antisymm hle (hpos a true)
      simp [ht]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ((hpos b true).lt_of_ne (Ne.symm hz)) hq) (hpos a true)
  have H := (le_div_iff₀ hlog).mp hdata
  rw [sub_mul, div_mul_cancel₀ _ hlog.ne'] at H
  change -(t a true) * Real.log B - Real.log 2 ≤ _
  linarith only [H, hfalse, htrue, mul_le_mul_of_nonneg_right hs hlog.le]

end Nonadditivity.BinaryDPI

end
end

section

/- CapacityGap.DeterministicEntropyMoment -/
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]

variable [DecidableEq d]

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- A uniform local good-form norm budget lifts to every finite list in one
step, with the overhead additive in the total number of coordinates. -/
theorem heterogeneous_good_moment {C : ℝ} (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ)
    (hB : ∀ j, (∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)).IsHermitian)
    (good : ∀ j, ‖∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)‖ ≤ C)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, w j (v j)) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W j (v j))).trace) ≤ C^Fintype.card ι := by
  simpa only [Finset.prod_const, Finset.card_univ] using! (heterogeneous_moment w W hB ρ).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => good j))

end Nonadditivity.DeterministicEntropy

end
end


