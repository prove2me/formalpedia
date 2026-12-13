-- Prove2me | Definitions.hex_52.hex_02.Def_DVTree
-- name    : DVTree
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:53:30.350978+00:00
-- url     : https://prove2.me/theorems/52026f53-90e8-5c5e-90b4-ec79979a58a7
-- title:
--   Posterior distributions on a query tree
-- statement:
--   Each transcript determines a cell with a posterior law. Its probability and entropy control the cost of recovering a block of symbols. The associated local Weyl coordinates describe the information exposed by a query.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Moment, CapacityGap.TreeBudget, CapacityGap.PosteriorEntropy, CapacityGap.TreeNodes.

import Definitions.hex_70.hex_7d.Def_DVCollision
import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_17.hex_3c.Def_DVFourier
import Definitions.hex_b8.hex_e7.Def_DVLaw
import Definitions.hex_7a.hex_a1.Def_DVSprinkling
import Definitions.hex_0a.hex_36.Def_DVWidths
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

section

/- CapacityGap.Moment -/
noncomputable section

open scoped Matrix Kronecker BigOperators ComplexConjugate

namespace Nonadditivity.Moment

variable {V d : Type*} [Fintype V] [Fintype d]

omit [Fintype d] in
/-- Opposite Weyl labels are adjoints. Any even real weight therefore gives a
Hermitian doubled operator, as required by the norm bound. -/
theorem doubled_isHermitian [AddGroup V] (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hw : ∀ v, w (-v) = w v) (hW : ∀ v, W (-v) = (W v)ᴴ) :
    (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)).IsHermitian := by
  classical
  change (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))ᴴ = _
  simpa [hw, hW, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker] using!
    (Equiv.sum_comp (Equiv.neg V) (fun v => (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Norm

open scoped Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq d]

end Norm

end Nonadditivity.Moment

end
end

section

/- CapacityGap.TreeBudget -/
noncomputable section
namespace Nonadditivity.TreeBudget
open Finset

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq V]

def mass (w : V → ℝ) (s : Finset V) := ∑ x ∈ s, w x

end Nonadditivity.TreeBudget

end
end

section

/- CapacityGap.PosteriorEntropy -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]

def cell (s : Finset X) (f : X → Y) (y : Y) := s.filter (fun x => f x = y)

omit [DecidableEq X] in
theorem cell_sum {G : Type*} [AddCommMonoid G] (s : Finset X) (f : X → Y) (g : X → G) :
    (∑ y, ∑ x ∈ cell s f y, g x) = ∑ x ∈ s, g x := by
  simp only [cell,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

def posterior (s : Finset X) : DensityMatrix d :=
  if h : 0 < mass p s then
    DensityMatrix.mixture (fun x : s => p x / mass p s) (fun x => div_nonneg (hp x) h.le)
      (by rw [← Finset.sum_div,Finset.sum_coe_sort]; exact div_self h.ne') (fun x : s => ρ x)
  else maximallyMixed d

omit [DecidableEq X] in
theorem weighted_posterior (s : Finset X) :
    (mass p s : ℂ) • (posterior p hp ρ s).matrix = ∑ x ∈ s, (p x:ℂ) • (ρ x).matrix := by
  by_cases h : 0 < mass p s
  · simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix,Finset.smul_sum,smul_smul]
    rw [← Finset.sum_coe_sort s (fun x => (p x:ℂ) • (ρ x).matrix)]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    rw [Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  · have hz : mass p s = 0 := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun x _ => hp x)
    rw [hz,Complex.ofReal_zero,zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have ub := Finset.single_le_sum (f := p) (fun y _ => hp y) hx
    change p x ≤ mass p s at ub
    rw [hz] at ub
    simp [le_antisymm ub (hp x)]

def prob (s : Finset X) (f : X → Y) (y : Y) := mass p (cell s f y) / mass p s

omit [DecidableEq X] in
theorem prob_sum (s : Finset X) (f : X → Y) (h : 0 < mass p s) : ∑ y, prob p s f y = 1 := by
  simp only [prob,← Finset.sum_div,mass,cell_sum]
  exact div_self h.ne'

omit [DecidableEq X] [Fintype Y] in
theorem prob_pos (hp : ∀ x, 0 ≤ p x) (s : Finset X) (f : X → Y) (y : Y) : 0 ≤ prob p s f y :=
  div_nonneg (Finset.sum_nonneg fun x _ => hp x) (Finset.sum_nonneg fun x _ => hp x)

omit [DecidableEq X] in
theorem average_children (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    DensityMatrix.mixture (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
      (fun y => posterior p hp ρ (cell s f y)) = posterior p hp ρ s := by
  apply DensityMatrix.ext
  apply (smul_right_injective (Matrix d d ℂ) (show (mass p s:ℂ) ≠ 0 by exact_mod_cast h.ne'))
  simp only [DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
  have mul (y : Y) : (mass p s : ℂ) * (prob p s f y : ℂ) = mass p (cell s f y) := by
    rw [prob, Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  simp only [mul, weighted_posterior, cell_sum]

/-- Unnormalized classical entropy, valid also at an empty cell. -/
def weightedEntropy (s : Finset X) := mass p s * Real.log (mass p s) - ∑ x ∈ s, p x * Real.log (p x)

/-- P(cell) times its Holevo information minus a third of its classical entropy. -/
def score (s : Finset X) := mass p s * (posterior p hp ρ s).vonNeumann -
  ∑ x ∈ s, p x*(ρ x).vonNeumann - weightedEntropy p s / 3

omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']

omit [DecidableEq X] in
theorem entropy_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    weightedEntropy p s - ∑ y, weightedEntropy p (cell s f y) = mass p s * shannon (prob p s f) := by
  have e (y : Y) : mass p s * (prob p s f y * Real.log (prob p s f y)) =
      mass p (cell s f y) * Real.log (mass p (cell s f y)) -
      mass p (cell s f y)*Real.log (mass p s) := by
    rw [← mul_assoc, weighted_probability p s f h,prob]
    by_cases z : mass p (cell s f y) = 0
    · simp [z]
    · rw [Real.log_div z h.ne']; ring
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  simp only [weightedEntropy,shannon,mul_neg,Finset.mul_sum,e,Finset.sum_sub_distrib,cell_sum,
    ← Finset.sum_mul,total]
  ring

omit [DecidableEq X] in
theorem score_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    score p hp ρ s - ∑ y, score p hp ρ (cell s f y) =
      mass p s * ((posterior p hp ρ s).vonNeumann -
        (∑ y, prob p s f y * (posterior p hp ρ (cell s f y)).vonNeumann) - shannon (prob p s f)/3) := by
  have chain := entropy_chain p s f h
  have mulsum : mass p s * (∑ y, prob p s f y*(posterior p hp ρ (cell s f y)).vonNeumann) =
      ∑ y, mass p (cell s f y) * (posterior p hp ρ (cell s f y)).vonNeumann := by
    simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h]
  simp only [score,Finset.sum_sub_distrib,cell_sum,← Finset.sum_div]
  rw [mul_sub,mul_sub,mulsum]
  linarith only [chain]

omit [DecidableEq X] in
theorem posterior_univ [Fintype X] (hs : ∑ x, p x=1) :
    posterior p hp ρ Finset.univ = DensityMatrix.mixture p hp hs ρ := by
  have m : mass p Finset.univ=1 := hs
  have h := weighted_posterior p hp ρ Finset.univ
  rw [m,Complex.ofReal_one,one_smul] at h
  exact DensityMatrix.ext h

end Nonadditivity.PosteriorEntropy

end
end

section

/- CapacityGap.TreeNodes -/
noncomputable section
namespace Nonadditivity.TreeNodes
open Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix ComplexOrder MatrixOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype d] [DecidableEq d] [Nonempty d]
variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

omit [DecidableEq X] in
theorem weighted_accept (s : Finset X) (E : Matrix d d ℂ) :
    mass p s * ((posterior p hp ρ s).matrix * E).trace.re =
      ∑ x ∈ s, p x * ((ρ x).matrix * E).trace.re := by
  have h := congrArg (fun A : Matrix d d ℂ => (A*E).trace.re) (weighted_posterior p hp ρ s)
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

omit [DecidableEq X] [AddCommGroup Y] in
theorem weighted_error (s : Finset X) (f : X → Y) (E : Y → Matrix d d ℂ) (h : 0 < mass p s) :
    mass p s * (∑ y, prob p s f y * (1-((posterior p hp ρ (cell s f y)).matrix*E y).trace.re)) =
      ∑ x ∈ s, p x * (1-((ρ x).matrix*E (f x)).trace.re) := by
  simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h,mul_sub,mul_one,
    weighted_accept,Finset.sum_sub_distrib]
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  rw [total]
  congr 1
  rw [← cell_sum s f (fun x => p x*((ρ x).matrix*E (f x)).trace.re)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2]

omit [DecidableEq X] in
theorem zero_score (s : Finset X) (h : mass p s = 0) : score p hp ρ s = 0 := by
  have z (x) (hx : x ∈ s) : p x = 0 := by
    have h' : p x ≤ mass p s := Finset.single_le_sum (f:=p) (fun y _ => hp y) hx
    rw [h] at h'
    exact le_antisymm h' (hp x)
  simp only [score,weightedEntropy,h,zero_mul, zero_sub]
  rw [Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul]),
    Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul])]
  ring

omit [DecidableEq X] in
theorem singleton_score (x : X) : score p hp ρ {x} = 0 := by
  by_cases z : p x = 0
  · exact zero_score p hp ρ _ (by simp [mass,z])
  have h := weighted_posterior p hp ρ {x}
  simp only [mass, Finset.sum_singleton] at h
  have heq := smul_right_injective (Matrix d d ℂ) (show (p x:ℂ) ≠ 0 by exact_mod_cast z) h
  simp [score, weightedEntropy, mass, DensityMatrix.ext heq]

end Nonadditivity.TreeNodes

end
end

section

/- CapacityGap.BlockRecovery -/
noncomputable section
namespace Nonadditivity.BlockRecovery
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/-- Condition successively on heterogeneous coordinates. Node charges are
weighted on the original full words, so summing over prefixes preserves
the same global error law even for correlated words. -/
theorem sum_questions (D : Finset X → ℝ) (leaf : ∀ s : Finset X, s.card≤1 → 0≤D s)
    (n : ℕ) (Y : Fin n → Type*) [∀ j,Fintype (Y j)] [∀ j,DecidableEq (Y j)]
    (f : ∀ i, X → Y i) (cost : Fin n → X → ℝ)
    (node : ∀ i s, (∑ y, D (cell s (f i) y)) - (∑ x ∈ s, cost i x) ≤ D s)
    (s : Finset X) (separates : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x=f i y) → x=y) :
    -(∑ x ∈ s, ∑ i, cost i x) ≤ D s := by
  induction n generalizing s with
  | zero =>
    simpa using! leaf s (Finset.card_le_one.mpr fun x hx y hy => separates x hx y hy (fun i => Fin.elim0 i))
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    let h (i : Fin n) := cost i.succ
    have tail (y : Y 0) : -(∑ x ∈ cell s (f 0) y, ∑ i : Fin n, h i x) ≤ D (cell s (f 0) y) := by
      apply ih (fun i => Y i.succ) g h (fun i => node i.succ)
      intro x hx z hz agree
      have a := (mem_filter.mp hx)
      have b := (mem_filter.mp hz)
      apply separates x a.1 z b.1
      intro i
      exact Fin.cases (a.2.trans b.2.symm) (fun j => agree j) i
    have prev := sum_le_sum (s:=univ) fun y _ => tail y
    rw [Finset.sum_neg_distrib,cell_sum] at prev
    have first := node 0 s
    simp only [Fin.sum_univ_succ,Finset.sum_add_distrib]
    dsimp only [h] at prev
    linarith only [prev,first]

variable {K V d : Type*} [Fintype V] [DecidableEq V]
    [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
/-- At a block node, conditioning the original word states on block labels
preserves each measured row's total Born error. -/
theorem posterior_test_error (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (g : V → K) (E : K → Matrix d d ℂ) (h : 0<mass p s) :
    mass p s * (∑ v, prob p s f v * (1-((posterior p hp ρ (cell s f v)).matrix*E (g v)).trace.re)) =
        ∑ x ∈ s, p x*(1-((ρ x).matrix*E (g (f x))).trace.re) :=
  TreeNodes.weighted_error p hp ρ s f (fun v => E (g v)) h

end Nonadditivity.BlockRecovery

end
end

section

/- CapacityGap.CollisionAffinity -/
noncomputable section
namespace Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- Computing a whitened square in the eigenbasis of b gives exactly the
sandwiched collision trace used by the entropy and affinity inequalities. -/
theorem collision_in_eigenbasis {d : Type*} [Fintype d] [DecidableEq d]
    (a b : Entropy.DensityMatrix d) :
    relativeSquare b.weights
      ((Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)).symm a.matrix) =
      Affinity.collision a b := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)
  let r (i : d) := (Real.sqrt (Real.sqrt (b.weights i)))⁻¹
  let R := Matrix.diagonal (fun i => (r i : ℂ))
  let J := C R
  let H := Affinity.root a
  have tr (A : Matrix d d ℂ) : (C A).trace = A.trace := by
    dsimp only [C]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hs : J*J = Affinity.invRoot b := by
    change C R * C R = C (Matrix.diagonal _)
    rw [← map_mul]
    congr 1
    rw [show R*R = Matrix.diagonal (fun i => (r i : ℂ)*(r i : ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    ext i
    change (r i:ℂ)*(r i:ℂ) = ↑((Real.sqrt (b.weights i))⁻¹)
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [← sq]
    simp only [r,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have ha : H*H = a.matrix := Affinity.root_sq a
  change ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R)).trace.re =
    ((H*Affinity.invRoot b*H)*(H*Affinity.invRoot b*H)).trace.re
  rw [← tr ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R))]
  simp only [map_mul,StarAlgEquiv.apply_symm_apply]
  change ((J*a.matrix*J)*(J*a.matrix*J)).trace.re = _
  rw [←ha, ←hs]
  let X := J*H
  let Y := H*J
  have xy : X*Y = J*(H*H)*J := by simp only [X,Y,Matrix.mul_assoc]
  have yx : Y*X = H*(J*J)*H := by simp only [X,Y,Matrix.mul_assoc]
  rw [←xy,←yx]
  have rotate : (X*Y)*(X*Y) = X*(Y*(X*Y)) := by simp only [Matrix.mul_assoc]
  rw [rotate,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

/-- The actual Kraus output associated with an arbitrary retained coordinate set. -/
def coreState {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) : Entropy.DensityMatrix d :=
  (MaskAction.conditionalChannel (fun i => decide (i ∈ S)) U).output ρ

/-- The physical tilted purity after independently sprinkling only outside S. -/
def exteriorMoment {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (D K s : ℝ) : ℝ :=
  ∑ t : Fin r → Bool, Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))

/-- The tilted physical score is strictly positive, including empty exteriors. -/
theorem exteriorMoment_pos {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) {D K s : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hs : 0 ≤ s) (hs' : s < 1) :
    0 < exteriorMoment U ρ S e D K s := by
  let t0 : Fin r → Bool := fun _ => false
  let term (t : Fin r → Bool) := Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))
  have hfactor (t : Fin r → Bool) : 0 < K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity) :=
    mul_pos (pow_pos (inv_pos.mpr hK) _) (mul_pos hD ((MaskAction.conditionalChannel _ U).output ρ).purity_pos)
  have hu (t : Fin r → Bool) : 0 ≤ Tilt.maskMass s t :=
    Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hs,hs'.le])
  have h0 : 0 < Tilt.maskMass s t0 := by simpa [Tilt.maskMass,t0] using! pow_pos (sub_pos.mpr hs') r
  exact (mul_pos h0 (hfactor t0)).trans_le (Finset.single_le_sum (s := Finset.univ) (f := term)
    (fun t _ => mul_nonneg (hu t) (hfactor t).le) (Finset.mem_univ t0))

/-- Independent sprinkling gives the same conditional law on the true exterior
when all interior coin flips are summed out. The identity is valid also for
signed symbolic parameters. -/
theorem exterior_bernoulli {m r : ℕ} (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (s : ℝ) (f : (Fin r → Bool) → ℝ) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b * f (fun j => b (e j).val)) =
      ∑ x : Fin r → Bool, Tilt.maskMass s x*f x := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => Bool)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)))
  let b (a : S → Bool) (x : Fin r → Bool) := split.symm (a,x)
  have hin (a : S → Bool) (x : Fin r → Bool) (i : S) : b a x i = a i := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,i.property]
  have hout (a : S → Bool) (x : Fin r → Bool) (j : Fin r) : b a x (e j).val = x j := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,(e j).property]
  let g (v : Bool) := if v then s else 1-s
  have inside (a : S → Bool) (x : Fin r → Bool) : Tilt.maskMass s (b a x) =
        (∏ i : S, g (a i))*Tilt.maskMass s x := by
    change (∏ i, g (b a x i)) = (∏ i : S, g (a i)) * ∏ j, g (x j)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m => i ∈ S)]
    simp_rw [hin]
    rw [←e.prod_comp (fun k => g (b a x k.val))]
    simp only [hout]
    rw [Subsingleton.elim (Subtype.fintype (fun i : Fin m => i ∈ S)) (Finset.Subtype.fintype S)]
  have m1 : (∑ a : S → Bool, ∏ i, g (a i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : S) (v : Bool) => g v)]
    simp [g]
  rw [←split.symm.sum_comp (fun y => Tilt.maskMass s y*f (fun j => y (e j).val)),Fintype.sum_prod_type]
  change (∑ a : S → Bool, ∑ x : Fin r → Bool, Tilt.maskMass s (b a x)*f (fun j => b a x (e j).val)) = _
  simp_rw [inside,hout,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,m1,one_mul]

/-- The retained sites of a Boolean mask. -/
def trueSites {m : ℕ} (b : Fin m → Bool) := Finset.univ.filter (fun i => b i = true)

/-- Penalty for replacing a mask by a completed supermask. -/
def completionShift {m : ℕ} (p : ℕ) (K : ℝ) (T C : Finset (Fin m)) : ℝ :=
  -(T.card:ℝ)*Real.log K - ((C.card-T.card:ℕ):ℝ)*Real.log ((p:ℝ)*K)

/-- Source and singleton-refined maps use the same actual input at every
perturbed mask. This is the pointwise comparison behind the completion cost. -/
theorem tilted_completion {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) {T C : Finset (Fin m)} (hTC : T ⊆ C) (A : Finset (Fin m))
    {D K : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K) :
    Real.exp (completionShift p K T C) *
      (K⁻¹ ^ (A \ C).card * (D*(coreState U ρ (A ∪ C)).purity)) ≤
        K⁻¹ ^ (A ∪ T).card * (D*(coreState U ρ (A ∪ T)).purity) := by
  let n := C.card-T.card
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hpp : (0:ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have s1 := Finset.card_sdiff_add_card A C
  have s2 := Finset.card_sdiff_add_card A T
  have s3 : (A \ C).card ≤ (A \ T).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl A) hTC)
  have s4 := Finset.card_le_card hTC
  have hsub : A ∪ T ⊆ A ∪ C := Finset.union_subset_union_right hTC
  have d1 : (A∪C).card - (A∪T).card ≤ n := by dsimp [n]; omega
  have d2 : (A∪T).card ≤ T.card + n + (A \ C).card := by
    have h := Finset.card_le_card hsub
    dsimp [n]; omega
  have score (L : Finset (Fin m)) : maskScore U ρ.matrix L = (coreState U ρ L).purity :=
    congrArg Complex.re (coreState U ρ L).trace_square_eq_purity
  have upper := completion_purity_cost U hm ρ.matrix ρ.positive hsub
  simp_rw [score] at upper
  have factor : Real.exp (completionShift p K T C)*K⁻¹ ^ (A \ C).card * (p:ℝ)^n =
      K⁻¹^(T.card+n+(A \ C).card) := by
    have eq : completionShift p K T C = -((T.card:ℝ)*Real.log K + (n:ℝ)*Real.log ((p:ℝ)*K)) := by
      dsimp [completionShift,n]; ring
    rw [eq,Real.exp_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log hk,Real.exp_log (mul_pos hpp hk),mul_pow]
    simp only [pow_add,inv_pow,mul_inv_rev]
    field_simp [hpp.ne',hk.ne']
  have g := upper.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp d1) (coreState U ρ (A ∪ T)).purity_pos.le)
  calc
    _ ≤ Real.exp (completionShift p K T C) * (K⁻¹ ^ (A \ C).card*(D*((p:ℝ)^n*(coreState U ρ (A ∪ T)).purity))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hD)
        (pow_nonneg (inv_nonneg.mpr hk.le) _)) (Real.exp_pos _).le
    _ = K⁻¹^(T.card+n+(A \ C).card)*(D*(coreState U ρ (A ∪ T)).purity) := by rw [←factor]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (inv_nonneg.mpr hk.le) (inv_le_one_of_one_le₀ hK) d2)
      (mul_nonneg hD (coreState U ρ (A∪T)).purity_pos.le)

/-- The integrated tilted moment on arbitrary completed cores is bounded by
the true Bernoulli tilted purity at the sprinkled parameter. -/
theorem true_tilted_moment {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m))
    (r : (Fin m → Bool) → ℕ) (e : ∀ b, Fin (r b) ≃ {i : Fin m // i ∉ C b})
    (hC : ∀ b, trueSites b ⊆ C b) {D K l s : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ b : Fin m → Bool, Tilt.maskMass l b *
      (Real.exp (completionShift p K (trueSites b) (C b))*exteriorMoment U ρ (C b) (e b) D K s)) ≤
      (∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x *
        (K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity))) := by
  classical
  let f (x : Fin m → Bool) := K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity)
  have union := MaskDerivative.mean_union f l s
  change (∑ b : Fin m → Bool, Tilt.maskMass l b * ∑ a : Fin m → Bool, Tilt.maskMass s a*f (fun i => b i || a i)) =
      ∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x * f x at union
  rw [← union]
  have pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : Fin m → Bool) : 0 ≤ Tilt.maskMass t b :=
    Finset.prod_nonneg (fun j _ => by cases b j <;> simp [ht,ht1])
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (pos hl hl1 b)
  let lift (a : Fin m → Bool) := fun j : Fin (r b) => a ((e b) j).val
  let val (z : Fin (r b) → Bool) := K⁻¹^(trueSites z).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask (C b) (e b) z) U).output ρ).purity)
  have marginal : exteriorMoment U ρ (C b) (e b) D K s = ∑ a, Tilt.maskMass s a*val (lift a) :=
    (exterior_bernoulli (C b) (e b) s val).symm
  rw [marginal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pos hs hs1 a)
  have card : (trueSites (lift a)).card = (trueSites a \ C b).card := by
    refine Finset.card_bij' (fun i _ => ((e b) i).val) (fun i hi => (e b).symm ⟨i,(Finset.mem_sdiff.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨by simpa [trueSites,lift] using! hi,((e b) i).property⟩
    · intro i hi
      simpa [trueSites,lift] using! (Finset.mem_sdiff.mp hi).1
    · intro i hi
      simp
    · intro i hi
      simp
  have m1 : ExteriorTwirl.liftMask (C b) (e b) (lift a) =
      (fun i => decide (i ∈ trueSites a ∪ C b)) := by
    ext i
    by_cases hi : i ∈ C b <;> simp [ExteriorTwirl.liftMask,trueSites,lift,hi]
  have m2 : (fun i => b i || a i) = (fun i => decide (i ∈ trueSites a ∪ trueSites b)) := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have sites : trueSites (fun i => b i || a i) = trueSites a ∪ trueSites b := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have step := tilted_completion U hm ρ (hC b) (trueSites a) hD hK
  change Real.exp _*(K⁻¹^_ * (D*((MaskAction.conditionalChannel _ U).output ρ).purity)) ≤ f _
  dsimp only [f]
  rw [card,m1,sites,m2]
  exact step

/-- Tilting a Bernoulli site by K⁻¹ changes its retention probability and
contributes one common scalar normalization factor. -/
theorem exact_tilted_purity {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
    (hcard : Fintype.card L = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
    (supp : L → Finset (Fin m))
    (hmask : ∀ t j, ((σ t).matrix * W j).trace =
      if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)
    {v K : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hK : 0 < K) :
    let x := 1-v+v/K
    let w := (v/K)/x
    (∑ t, Tilt.maskMass v t * (K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity))) =
      x^m * ∑ j, w^(supp j).card*Complex.normSq (ρ.matrix*W j).trace := by
  classical
  let x := 1-v+v/K
  let w := (v/K)/x
  let a (j : L) := Complex.normSq (ρ.matrix*W j).trace
  have hx : 0 < x := add_pos_of_pos_of_nonneg (sub_pos.mpr hv') (div_nonneg hv hK.le)
  have h1 : x*w = v/K := by dsimp [w]; field_simp
  have h0 : x*(1-w) = 1-v := by dsimp [x] at *; rw [mul_sub,mul_one,h1]; ring
  have prob (t : Fin m → Bool) : Tilt.maskMass v t * K⁻¹^(trueSites t).card = x^m*Tilt.maskMass w t := by
    have pw : (∏ i, if t i then K⁻¹ else 1) = K⁻¹^(trueSites t).card := by
      simp [trueSites,Finset.prod_ite]
    rw [←pw]
    unfold Tilt.maskMass
    rw [← Finset.prod_mul_distrib]
    have constant : (∏ _i : Fin m, x) = x^m := by simp
    rw [←constant, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases t i <;> simp [h0,h1,div_eq_mul_inv]
  have purity (t : Fin m → Bool) : (Fintype.card d:ℝ)*(σ t).purity =
      ∑ j, (if ∀ i ∈ supp j, t i = true then (1:ℝ) else 0) * a j := by
    rw [MaskedPurity.parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro j _
    rw [hmask]
    split <;> simp [a]
  change _ = x^m*_
  simp_rw [←mul_assoc (Tilt.maskMass v _) (K⁻¹^_),prob,purity,mul_assoc (x^m)]
  rw [←Finset.mul_sum]
  exact congrArg (x^m * ·) (Tilt.averagedMaskedScore w supp a)

/-- A Bernoulli mask has expected cardinality m l at each blocklength. -/
theorem mean_trueSites_card (m : ℕ) (l : ℝ) :
    (∑ t : Fin m → Bool, Tilt.maskMass l t*((trueSites t).card:ℝ)) = (m:ℝ)*l := by
  have card (t : Fin m → Bool) : ((trueSites t).card:ℝ) = ∑ i, if t i then (1:ℝ) else 0 := by
    simp [trueSites,Finset.sum_boole]
  have one (i : Fin m) : (∑ t : Fin m → Bool, Tilt.maskMass l t*(if t i then (1:ℝ) else 0)) = l := by
    simpa only [Tilt.maskMass,Finset.mem_singleton,forall_eq,Finset.card_singleton,pow_one] using! Tilt.supportSurvival l ({i}:Finset (Fin m))
  simp_rw [card,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [one]
  simp

end Nonadditivity.Collision

end
end

section

/- CapacityGap.CommonForm -/
noncomputable section
namespace Nonadditivity.CommonForm
open Finset RandomForm
open scoped Classical Matrix ComplexOrder

/-- Restricting a supported radical vector to the mask gives an injection into the
radical of the principal submatrix. -/
theorem ambient_nullity_le {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (J : UpperPairs ι → K) (s : Finset ι) :
    Module.finrank K (CoreCompletion.radical (ChartCore.matrix J).toBilin'
      (CoreCompletion.maskSpan (Pi.basisFun K ι) s)) ≤
      Module.finrank K (PrincipalMinor.restrictedRad J s) := by
  classical
  let R := CoreCompletion.radical (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun K ι) s)
  let restrict (x : R) : s → K := fun i => x.val i.val
  have off (x : R) (i : ι) (hi : i ∉ s) : x.val i=0 :=
    Pi.mem_spanSubset_iff.mp x.property.1 i hi
  have mem (x : R) : restrict x ∈ PrincipalMinor.restrictedRad J s := by
    apply LinearMap.mem_ker.mpr
    apply (Pi.basisFun K s).ext
    intro j
    have hj := x.property.2 ((Pi.basisFun K ι) j.val) (Submodule.subset_span ⟨j.val,j.property,rfl⟩)
    have hh : ∑ i : ι, x.val i * ChartCore.matrix J i j.val = 0 := by
      simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite] using! hj
    have hs : (∑ i : s, x.val i.val * ChartCore.matrix J i.val j.val) =
        ∑ i : ι, x.val i * ChartCore.matrix J i j.val := by
      rw [Finset.sum_coe_sort s (f:=fun i => x.val i * ChartCore.matrix J i j.val)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [off x i hi]
    simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite,restrict] using! hs.trans hh
  let f : R →ₗ[K] PrincipalMinor.restrictedRad J s :=
    { toFun := fun x => ⟨restrict x,mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i∈s
  · exact congrFun (congrArg Subtype.val h) ⟨i,hi⟩
  · rw [off x i hi,off y i hi]

end Nonadditivity.CommonForm

end
end

section

/- CapacityGap.LocalChart -/
noncomputable section
universe u
namespace Nonadditivity.LocalChart
open Entropy CoreTensor BlockCoordinates Filter
open scoped Matrix MatrixOrder ComplexOrder Topology Classical

/-- Count the supported flat coordinates on each tensor copy. -/
theorem count_blocks {n m : ℕ} (P : Fin (n*m) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j : Fin n, (Finset.univ.filter (fun i : Fin m => P (finProdFinEquiv (j,i)))).card := by
  let f (i : Fin (n*m)) : ℕ := if P i then 1 else 0
  have eq : (∑ i, f i) = ∑ j : Fin n, ∑ i : Fin m, f (finProdFinEquiv (j,i)) := by
    rw [←finProdFinEquiv.sum_comp f,Fintype.sum_prod_type]
  simpa only [f,Finset.sum_boole,Nat.cast_id] using! eq

/-- Tensor-product exponents in the radial inequality give exactly the
physical weight of the global mask, including at z=0. -/
theorem radial_weight {p n m : ℕ} [Fact p.Prime] (z : ℝ) (y : Fin (n*m) → ZMod p) :
    z^(Finset.univ.filter (fun i => y i ≠ 0)).card =
      ∏ j : Fin n, z^(Finset.univ.filter (fun i => blocks n m y j i ≠ 0)).card := by
  rw [Finset.prod_pow_eq_pow_sum,count_blocks]
  rfl

variable {p g : ℕ} [Fact p.Prime] {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "chartDim" => (2*g^2)
local notation "V" => (Fin chartDim → ZMod p)

/-- Restrict a large mask to a selected tensor copy. -/
def sectionMask {n m : ℕ} (b : Fin (n*m) → Bool) (j : Fin n) (i : Fin m) : Bool := b (finProdFinEquiv (j,i))

/-- Apply the one-use core completion independently on each tensor copy. -/
def complete {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) : Finset (Fin (n*m)) :=
  Finset.univ.filter fun i => (finProdFinEquiv.symm i).2 ∈ C (sectionMask b (finProdFinEquiv.symm i).1)

theorem complete_mem {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool)
    (j : Fin n) (i : Fin m) : finProdFinEquiv (j,i) ∈ complete C b ↔ i ∈ C (sectionMask b j) := by
  simp only [complete,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]

theorem contains {n m : ℕ} {C : (Fin m → Bool) → Finset (Fin m)} (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (b : Fin (n*m) → Bool) : Collision.trueSites b ⊆ complete C b := by
  intro x hx
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  refine (complete_mem _ _ _ _).2 (inc _ ?_)
  unfold Collision.trueSites at hx ⊢
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

theorem complete_card {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) :
    (complete C b).card = ∑ j, (C (sectionMask b j)).card := by
  dsimp only [complete]
  rw [count_blocks]
  simp







end Nonadditivity.LocalChart

end
end


