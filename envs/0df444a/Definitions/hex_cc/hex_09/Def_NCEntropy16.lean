-- Prove2me | Definitions.hex_cc.hex_09.Def_NCEntropy16
-- name    : NCEntropy16
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:40:24.34986+00:00
-- url     : https://prove2.me/theorems/cc09a5f6-87fd-5764-8368-6a6e190d2f5d
-- title:
--   Entropy expansion and uncertainty at one port
-- statement:
--   For two independent copies of a binary random variable, small entropy growth under addition yields a subspace with small quotient entropy by the entropic form of Marton’s theorem. Five linear observations constrain the quotient of the second control. The uncertainty bound for the two conjugate bases then controls the entropy deficit at a fixed measurement history.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ProductAction, Noncomputability.Untwist, Noncomputability.PayloadFactor, Noncomputability.TwirlChain.

import Definitions.hex_87.hex_cb.Def_NCEntropy15
import Definitions.hex_5a.hex_8d.Def_NCPfr10
import Mathlib.Algebra.Field.ZMod
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/- Noncomputability.ProductAction -/
section
/-! # Removing the common Pauli factor -/
namespace Noncomputability.Control
open RealPauli Survival
open scoped Matrix Kronecker

/-- The column at zero has a unit entry at the shift. -/
private theorem cancel_pauli {b n : ℕ} {J : Type} (a : Label b n) {Y Z : Matrix J J ℂ}
    (h : W a ⊗ₖ Y = W a ⊗ₖ Z) : Y = Z := by
  ext i j : 1
  have h₀ : W a a.1 0 = 1 := by simp [W_apply, parity, dot]
  simpa only [Matrix.kroneckerMap_apply, h₀, one_mul] using
    congrArg (fun M : Matrix (Rows b n × J) (Rows b n × J) ℂ => M (a.1,i) (0,j)) h

/-- If a Pauli embedding preserves the multiplication signs exactly,
the complementary matrices form an ordinary unitary representation. -/
theorem product_action {b n r m : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : Rows b n × J ≃ Rows r m) (l : Label b n →+ Label r m)
    (crossing : ∀ a c, cross (l a) (l c) = cross a c)
    (B : Label b n → Matrix J J ℂ)
    (split : ∀ a, (W (l a)).submatrix p p = W a ⊗ₖ B a) :
    (∀ a, (B a)ᴴ * B a = 1) ∧ ∀ a c, B (a+c) = B a * B c := by
  constructor
  · intro a
    have unit {s t : ℕ} (z : Label s t) : (W z)ᴴ * W z = 1 := (W_unitary _).1
    have h : (W a ⊗ₖ B a)ᴴ * (W a ⊗ₖ B a) = 1 := by
      rw [← split, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, unit,
        Matrix.submatrix_one_equiv]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, unit] at h
    apply cancel_pauli (0 : Label b n)
    rw [W_zero, Matrix.one_kronecker_one, h]
  · intro a c
    have h : (W a ⊗ₖ B a) * (W c ⊗ₖ B c) =
        sign (cross a c) • (W (a+c) ⊗ₖ B (a+c)) := by
      rw [← split, ← split, ← split, Matrix.submatrix_mul_equiv, W_mul, crossing, map_add]
      rfl
    rw [← Matrix.mul_kronecker_mul, W_mul, Matrix.smul_kronecker] at h
    apply cancel_pauli (a+c)
    simpa only [smul_smul, sign_mul_self, one_smul] using
      congrArg (fun M => sign (cross a c) • M) h.symm

end Noncomputability.Control
end

/- Noncomputability.Untwist -/
section
/-! # Removing an ordinary representation from the Pauli representation -/

namespace Noncomputability.Control
noncomputable section
open RealPauli Survival Finset
open scoped Matrix Kronecker

variable {b n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

private def rowWalsh (b n : ℕ) : Register b n :=
  gateArray b (fun _ : Fin n => false)

/-- The block at row t and column z is the Walsh coefficient times B (z,t). -/
private def twistKernel (B : Label b n → Matrix J J ℂ) :
    Matrix (Rows b n × J) (Rows b n × J) ℂ :=
  fun t z => rowWalsh b n t.1 z.1 * B (z.1,t.1) t.2 z.2

private def phaseShift (p q : Rows b n) : Register b n :=
  fun t u => if u = t+q then sign (parity (p,t)) else 0

private theorem twistKernel_unitary (B : Label b n → Matrix J J ℂ)
    (unit : ∀ a, (B a)ᴴ * B a = 1) (mul : ∀ a c, B (a+c) = B a * B c) :
    (twistKernel B)ᴴ * twistKernel B = 1 := by
  have splitB (x t : Rows b n) : B (x,t) = B (0,t) * B (x,0) := by
    rw [← mul]
    simp
  have collapse (x y t : Rows b n) :
      (B (x,t))ᴴ * B (y,t) = (B (x,0))ᴴ * B (y,0) := by
    rw [splitB x t, splitB y t, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (B (0,t))ᴴ, unit, Matrix.one_mul]
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  have coeff (t : Rows b n) :
      (∑ l, star (twistKernel B (t,l) (x,i)) * twistKernel B (t,l) (y,j)) =
      (star (rowWalsh b n t x) * rowWalsh b n t y) * ((B (x,0))ᴴ * B (y,0)) i j := by
    rw [← collapse x y t, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [twistKernel, Matrix.conjTranspose_apply, star_mul]
    ac_rfl
  have hsum : (∑ t, star (rowWalsh b n t x) * rowWalsh b n t y) =
      if x = y then 1 else 0 := array_columns (fun _ : Fin n => false) x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, coeff, ← sum_mul, hsum]
  by_cases h : x = y
  · subst y
    simp [unit, Matrix.one_apply]
  · simp [h]

private theorem twistKernel_intertwines (B : Label b n → Matrix J J ℂ)
    (mul : ∀ a c, B (a+c) = B a * B c) (p q : Rows b n) :
    twistKernel B * (W (p,q) ⊗ₖ B (p,q)) =
      (phaseShift p q ⊗ₖ (1 : Matrix J J ℂ)) * twistKernel B := by
  ext ⟨t,i⟩ ⟨z,j⟩ : 1
  have twice : p+p=0 := funext fun k => Sharing.word_add_self (p k)
  have trans : B (z+p,t) * B (p,q) = B (z,t+q) := by
    rw [← mul]
    change B (z+p+p,t+q) = _
    rw [add_assoc, twice, add_zero]
  have exchange : rowWalsh b n t (z+p) * sign (parity (q,z)) =
      sign (parity (p,t)) * rowWalsh b n (t+q) z := by
    simpa only [rowWalsh, parity, Bool.false_eq_true, if_false, add_zero] using
      array_intertwine (fun _ : Fin n => false) p q t z
  calc
    _ = (rowWalsh b n t (z+p) * sign (parity (q,z))) * (B (z+p,t) * B (p,q)) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem (z+p) (mem_univ _)]
      · rw [Matrix.mul_apply, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp only [twistKernel, Matrix.kroneckerMap_apply, W_apply, if_true]
        ac_rfl
      · intro y _ hy
        simp [W_apply, hy]
    _ = sign (parity (p,t)) * twistKernel B (t+q,i) (z,j) := by
      simp only [exchange, trans, twistKernel, mul_assoc]
    _ = _ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp [phaseShift, Matrix.one_apply, ite_mul, mul_ite]

/-- A single change of basis removes any unitary representation of the
additive label group, simultaneously for all Pauli matrices. -/
theorem untwist (B : Survival.Label b n → Matrix J J ℂ) (unit : ∀ a, (B a)ᴴ * B a = 1)
    (mul : ∀ a c, B (a+c) = B a * B c) :
    ∃ Q : Matrix (Rows b n × J) (Rows b n × J) ℂ, Qᴴ * Q = 1 ∧
      ∀ a, ∃ Y : Register b n, Q * (W a ⊗ₖ B a) * Qᴴ = Y ⊗ₖ (1 : Matrix J J ℂ) := by
  have hQ := twistKernel_unitary B unit mul
  refine ⟨twistKernel B, hQ, ?_⟩
  rintro ⟨p,q⟩
  refine ⟨phaseShift p q, ?_⟩
  rw [twistKernel_intertwines B mul, Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.mul_one]

end
end Noncomputability.Control
end

/- Noncomputability.PayloadFactor -/
section
/-! # The payload is a tensor factor

First order the payload bits before the other bits. The Pauli matrices
then split as W(a) times an ordinary representation B(a) on the remaining
coordinates. A single unitary removes that second action for all labels.
-/
namespace Noncomputability.Control
open Graph RealPauli Survival Finset
open scoped Matrix Kronecker
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

private theorem site_card (b n : ℕ) :
    Fintype.card (Rows b n) = 2^Mask.width (Mask.portWidths (widths b) n) (payloadSites n) := by
  rw [Mask.width, payloadSites, sum_image]
  · simp [Rows, Sharing.Word, ZMod.card, Mask.portWidths, widths, pow_mul, Nat.mul_comm]
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

private theorem reorderPauli {A T : Type} [Fintype A] [Fintype T]
    (p : T ≃ A) (Q : Matrix T T ℂ) (X : Matrix A A ℂ) :
    Q.submatrix id p.symm * X * (Q.submatrix id p.symm)ᴴ =
      Q * X.submatrix p p * Qᴴ := by
  have eq : X = (X.submatrix p p).submatrix p.symm p.symm := by ext; simp
  conv_lhs => rw [eq]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

set_option maxHeartbeats 1000000 in
theorem payload_factor {b : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (n : ℕ) :
    FactorSites (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      (payloadSites n) := by
  obtain ⟨J,fJ,dJ,p,B,split⟩ := payload_product L w n
  obtain ⟨unit,mul⟩ := product_action p (payloadMap L w n) (payload_cross L w n) B split
  obtain ⟨Q,hQ,localQ⟩ := untwist B unit mul
  refine ⟨Rows b n,J,inferInstance,fJ,inferInstance,dJ,site_card b n,p.symm,
    Q.submatrix id p.symm,?_,?_⟩
  · rw [Matrix.conjTranspose_submatrix, show id = (Equiv.refl (Rows b n × J)) from rfl,
      Matrix.submatrix_mul_equiv, hQ, Matrix.submatrix_one_equiv]
  · intro x hx
    obtain ⟨a,rfl⟩ := payload_supported n x hx
    rw [reorderPauli p Q]
    change ∃ Y, Q * (W (payloadMap L w n a)).submatrix p p * Qᴴ = Y ⊗ₖ (1 : Matrix J J ℂ)
    rw [split]
    exact localQ a

end Noncomputability.Control
end

/- Noncomputability.TwirlChain -/
section
/-!
# From measured control entropy to a bound for the full twirl

The primed subgroups represent twirls of the commutants. In a helper's
defining bases the diagonal subgroup D of the controls commutes with
that helper graph. Two applications of submodularity bound the graph
deficit using the measured deficit and one control mutual information.
The hypotheses below separate the subgroup and entropy identifications
for the physical layout from the entropy argument itself.
-/

namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl
open scoped Classical Matrix

variable {G A : Type} [AddCommGroup G] [Fintype G] [Fintype A] [DecidableEq A]
    (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix A A ℂ) * (U z : Matrix A A ℂ) = c • (U (y+z) : Matrix A A ℂ))
    (ρ : DensityMatrix A)
include mul

theorem graph_deficit (C C' D H' : AddSubgroup G)
    (inside : D ≤ C ⊓ H') (span : C ⊔ H' = ⊤) :
    gain U ρ ⊤ - gain U ρ H' ≤
      (gain U ρ ⊤ - gain U ρ (D ⊔ C')) +
      (gain U ρ C + gain U ρ C' - gain U ρ ⊤) := by
  obtain ⟨pos,mono,sub⟩ := gain_laws U mul ρ
  have a := sub C H'
  rw [span] at a
  linarith only [a, mono inside, sub D C', pos (D ⊓ C')]

theorem twirl_chain
    (C C' P P' : AddSubgroup G) (H H' D : Fin 56 → AddSubgroup G)
    (inside : ∀ i, D i ≤ C ⊓ H' i) (onto : ∀ i, C ⊔ H' i = ⊤)
    (controls : (⨆ i, H i) ⊔ C' = ⊤) (payload : C ⊔ P' = ⊤)
    (span : (⨆ i, H i) ⊔ C ⊔ P = ⊤)
    (δ ε : ℝ)
    (hc : gain U ρ C + gain U ρ C' - gain U ρ ⊤ ≤ δ)
    (hp : gain U ρ P + gain U ρ P' - gain U ρ ⊤ ≤ δ)
    (hh : ∀ i, gain U ρ (H i) + gain U ρ (H' i) - gain U ρ ⊤ ≤ δ)
    (measured : ∀ i, gain U ρ ⊤ - gain U ρ (D i ⊔ C') ≤ ε) :
    gain U ρ ⊤ ≤ 168 * ε + 339 * δ := by
  obtain ⟨pos,_,sub⟩ := gain_laws U mul ρ
  have join (X Y : AddSubgroup G) : gain U ρ (X ⊔ Y) ≤ gain U ρ X + gain U ρ Y :=
    (le_add_of_nonneg_left (pos (X ⊓ Y))).trans (sub X Y)
  have each (i : Fin 56) : gain U ρ (H i) ≤ ε + 2 * δ := by
    have hg := graph_deficit U mul ρ C C' (D i) (H' i) (inside i) (onto i)
    linarith only [hg, hc, hh i, measured i]
  have many (S : Finset (Fin 56)) (hS : S.Nonempty) :
      gain U ρ (S.sup H) ≤ S.card * (ε + 2 * δ) := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | @insert i S hi ih =>
      rcases S.eq_empty_or_nonempty with rfl | h
      · simpa using each i
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (join _ _).trans ((add_le_add (each i) (ih h)).trans_eq (by ring))
  have graphs : gain U ρ (⨆ i, H i) ≤ 56 * (ε + 2 * δ) := by
    simpa [Finset.sup_eq_iSup] using many Finset.univ Finset.univ_nonempty
  have a := join (⨆ i, H i) C'
  have b := join C P'
  have c := join ((⨆ i, H i) ⊔ C) P
  rw [controls] at a
  rw [payload] at b
  rw [span] at c
  linarith only [a, b, c, join (⨆ i, H i) C, graphs, hc, hp]

end Noncomputability.Masks
end

/- Noncomputability.Convolution -/
section
/-! # Discrete convolution on finite abelian groups

The graph of a function is the disjoint union of its one-point rectangles.
Conditioning the second coordinate on a subgroup then gives a coset average.
-/

namespace Noncomputability.Control
open MeasureTheory ProbabilityTheory
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G]

theorem uniform_point (U : AddSubgroup G) (x : G) :
    (uniformOn (U : Set G)).real {x} =
      if x ∈ U then (Nat.card U : ℝ)⁻¹ else 0 := by
  have hfin := (U : Set G).toFinite
  rw [measureReal_def, uniformOn, cond_apply hfin.measurableSet]
  split
  · rename_i hx
    have h : (U : Set G) ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
    rw [h, Measure.count_singleton, mul_one, Measure.count_apply_finite _ hfin,
      ← Set.ncard_eq_toFinset_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rfl
  · rename_i hx
    have h : (U : Set G) ∩ {x} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨hz, rfl : z = x⟩
      exact hx hz
    rw [h, measure_empty, mul_zero, ENNReal.toReal_zero]

variable (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [AddCommGroup G] in
theorem graph_mass (f : G → G) :
    (μ.prod ν).real {z : G × G | z.2 = f z.1} = ∑ x : G, μ.real {x} * ν.real {f x} := by
  let R (x : G) := ({x} : Set G) ×ˢ ({f x} : Set G)
  have cover : {z : G × G | z.2 = f z.1} = ⋃ x, R x := by
    ext z
    simp only [R, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      exists_eq_left']
  have sep : Pairwise (fun x y => Disjoint (R x) (R y)) := by
    intro x y h
    exact Set.disjoint_left.mpr fun _ hx hy => h ((Set.mem_singleton_iff.mp hx.1).symm.trans
      (Set.mem_singleton_iff.mp hy.1))
  have meas (x : G) : MeasurableSet (R x) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _)
  rw [cover, measureReal_iUnion_fintype sep meas]
  exact Finset.sum_congr rfl fun _ _ => measureReal_prod_prod _ _

theorem add_mass (y : G) :
    (μ.prod ν).real {z : G × G | z.1 + z.2 = y} = ∑ x : G, μ.real {x} * ν.real {y - x} := by
  rw [← graph_mass μ ν (fun x => y - x)]
  congr 1
  ext z
  exact (add_comm z.1 z.2).congr_left.trans eq_sub_iff_add_eq.symm

theorem diff_mass (y : G) :
    (μ.prod ν).real {z : G × G | z.1 - z.2 = y} = ∑ x : G, μ.real {x} * ν.real {x - y} := by
  rw [← graph_mass μ ν (fun x => x - y)]
  congr 1
  ext z
  change z.1 - z.2 = y ↔ z.2 = z.1 - y
  exact ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩

theorem uniform_diff_mass (U : AddSubgroup G) (unif : ν = uniformOn (U : Set G)) (y : G) :
    (μ.prod ν).real {z : G × G | z.1 - z.2 = y} =
      (∑ x : G, if x - y ∈ U then μ.real {x} else 0) / (Nat.card U : ℝ) := by
  rw [diff_mass, unif, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [uniform_point]
  split <;> simp

end Noncomputability.Control
end

/- Noncomputability.CosetEntropy -/
section
/-!
# Entropy of a law made uniform within each coset

Every quotient outcome of mass q is replaced by a coset of |U| equal
weights q/|U|. This adds exactly dim U bits to the quotient entropy.
-/

noncomputable section
namespace Noncomputability.Control
open Sharing Finset
open scoped Classical

variable {r : ℕ}

private theorem fiber_card (U : Submodule (ZMod 2) (Word r)) (y : Word r ⧸ U) :
    Fintype.card {x // U.mkQ x = y} = Nat.card U := by
  obtain ⟨z, hz⟩ := U.mkQ_surjective y
  let e : {x // U.mkQ x = y} ≃ U :=
    { toFun := fun x =>
        ⟨x.val - z, (Submodule.Quotient.eq U).mp (x.property.trans hz.symm)⟩
      invFun := fun u => ⟨u.val + z, by
        rw [map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero U |>.mpr u.property,
          zero_add, hz]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.val z)
      right_inv := fun u => Subtype.ext (add_sub_cancel_right u.val z) }
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

private theorem xlog_split (q n : ℝ) (hn : n ≠ 0) :
    n * QIT.xlog2 (q / n) = QIT.xlog2 q - q * QIT.log2 n := by
  by_cases hq : q = 0
  · simp [hq, QIT.xlog2]
  rw [QIT.xlog2, if_neg (div_ne_zero hq hn), ← mul_assoc, mul_div_cancel₀ _ hn,
    QIT.xlog2, if_neg hq, ← mul_sub]
  simp only [QIT.log2, Real.log_div hq hn, sub_div]

theorem coset_entropy (U : Submodule (ZMod 2) (Word r)) (p : Word r → ℝ)
    (one : ∑ x, p x = 1) :
    -(∑ y : Word r, QIT.xlog2 ((∑ x, if U.mkQ x = U.mkQ y then p x else 0) /
      (Nat.card U : ℝ))) = quotientH U p + Module.finrank (ZMod 2) U := by
  let q (y : Word r ⧸ U) := ∑ x, if U.mkQ x = y then p x else 0
  have mass : ∑ y, q y = 1 := by
    unfold q
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) one
    rw [sum_eq_single (U.mkQ x)]
    · exact if_pos rfl
    · exact fun y _ h => if_neg h.symm
    · exact fun h => (h (mem_univ _)).elim
  have hn : (Nat.card U : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have bits : QIT.log2 (Nat.card U) = Module.finrank (ZMod 2) U := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Nat.cast_pow,
      Nat.cast_ofNat, QIT.log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have h (y : Word r ⧸ U) :
      (∑ x : {x // U.mkQ x = y}, QIT.xlog2 (q (U.mkQ x.val) / (Nat.card U : ℝ))) =
        QIT.xlog2 (q y) - q y * Module.finrank (ZMod 2) U := by
    have same (x : {x // U.mkQ x = y}) : U.mkQ x.val = y := x.property
    simp only [same]
    rw [sum_const, card_univ, fiber_card, nsmul_eq_mul, xlog_split _ _ hn, bits]
  change -(∑ x, QIT.xlog2 (q (U.mkQ x) / (Nat.card U : ℝ))) =
    -(∑ y, QIT.xlog2 (q y)) + Module.finrank (ZMod 2) U
  rw [← Fintype.sum_fiberwise U.mkQ (fun x => QIT.xlog2 (q (U.mkQ x) / (Nat.card U : ℝ)))]
  simp only [h]
  rw [sum_sub_distrib, ← sum_mul, mass, one_mul, neg_sub, sub_eq_neg_add]

end Noncomputability.Control
end
end

/- Noncomputability.MeasureBits -/
section
/-! # Converting the finite entropies in the PFR theorem to bits -/
namespace Noncomputability.Control
open MeasureTheory ProbabilityTheory Sharing

section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [MeasurableSingletonClass G] in
theorem measure_bits (μ : Measure G) [IsProbabilityMeasure μ] (p : G → ℝ)
    (mass : ∀ x, μ.real {x} = p x) :
    measureEntropy μ = bits p * Real.log 2 := by
  rw [measureEntropy_of_isProbabilityMeasure, tsum_fintype, bits,
    Nonadditivity.FlagEntropy.shannon_bits_to_nats, Nonadditivity.Entropy.shannon]
  simp only [mass, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

variable [AddCommGroup G]

theorem diff_bits (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : G → ℝ) (mass : ∀ y, (μ.prod ν).real {z : G × G | z.1 - z.2 = y} = p y) :
    measureEntropy ((μ.prod ν).map (fun z => z.1 - z.2)) = bits p * Real.log 2 := by
  have meas : Measurable (fun z : G × G => z.1 - z.2) := measurable_of_countable _
  letI := Measure.isProbabilityMeasure_map meas.aemeasurable (μ := μ.prod ν)
  apply measure_bits
  intro y
  rw [Measure.real, Measure.map_apply meas (measurableSet_singleton _)]
  exact mass y

end

variable {r : ℕ} [MeasurableSpace (Word r)] [MeasurableSingletonClass (Word r)]
    (μ : Measure (Word r)) [IsProbabilityMeasure μ] (p : Word r → ℝ)
    (mass : ∀ x, μ.real {x} = p x)

include mass in
theorem self_bits :
    measureEntropy ((μ.prod μ).map (fun z => z.1 - z.2)) =
      bits (selfSum p) * Real.log 2 := by
  apply diff_bits
  intro y
  rw [diff_mass, selfSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mass, mass, ZModModule.sub_eq_add x y, ZModModule.sub_eq_add y x, add_comm x y]

open scoped Classical in
include mass in
theorem uniform_bits (one : ∑ x, p x = 1) (U : Submodule (ZMod 2) (Word r)) :
    measureEntropy ((μ.prod (uniformOn (U : Set (Word r)))).map (fun z => z.1 - z.2)) =
      (quotientH U p + Module.finrank (ZMod 2) U) * Real.log 2 := by
  rw [← coset_entropy U p one]
  apply diff_bits
  intro y
  refine (uniform_diff_mass μ (uniformOn (U : Set (Word r))) U.toAddSubgroup rfl y).trans ?_
  apply congrArg (fun t : ℝ => t / Nat.card U)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mass]
  exact if_congr (Submodule.Quotient.eq U).symm rfl rfl

theorem subgroup_bits (U : Submodule (ZMod 2) (Word r)) :
    measureEntropy (uniformOn (U : Set (Word r))) =
      (Module.finrank (ZMod 2) U : ℝ) * Real.log 2 := by
  rw [entropy_of_uniformOn]
  change Real.log (Nat.card U) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]

end Noncomputability.Control
end

/- Noncomputability.ProbabilityLaw -/
section
/-! # Real-valued laws on finite spaces -/
namespace Noncomputability.Control
open MeasureTheory
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem probability_law (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    ∃ μ : Measure A, IsProbabilityMeasure μ ∧ ∀ x, μ.real {x} = p x := by
  let q := PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), one, ENNReal.ofReal_one])
  refine ⟨q.toMeasure, inferInstance, fun x => ?_⟩
  rw [Measure.real, q.toMeasure_apply_singleton x (measurableSet_singleton x)]
  exact ENNReal.toReal_ofReal (hp x)

end Noncomputability.Control
end

/- Noncomputability.Marton -/
section
/-!
# Entropic Marton in bits

Apply the improved entropic PFR theorem with the same law in both
slots. The subgroup witness is a binary subspace. All distances
below use independent copies, including the distance of a law to
itself.
-/
namespace Noncomputability.Control
open Sharing ProbabilityTheory MeasureTheory

private theorem close_subspace {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ U : Submodule (ZMod 2) G,
      Kernel.rdistm μ (uniformOn (U : Set G)) + Kernel.rdistm μ (uniformOn (U : Set G)) ≤
        10 * Kernel.rdistm μ μ := by
  letI : MeasureSpace G := ⟨μ⟩
  haveI : IsProbabilityMeasure (ℙ : Measure G) := ‹IsProbabilityMeasure μ›
  let pkg : refPackage G G G := ⟨id, id, measurable_id, measurable_id, 1/8,
    by norm_num, by norm_num⟩
  obtain ⟨U,Ω,mΩ,Y,prob,meas,unif,close⟩ := entropic_PFR_conjecture_improv pkg rfl
  have mapY := (isUniform_iff_map_eq_uniformOn _ meas).mp unif
  refine ⟨U, ?_⟩
  change rdist id Y μ volume + rdist id Y μ volume ≤ 10 * rdist id id μ μ at close
  simpa only [rdist_eq_rdistm, Measure.map_id, mapY] using close

theorem marton {r : ℕ} (p : Word r → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    ∃ U : Submodule (ZMod 2) (Word r),
      2 * quotientH U p + Module.finrank (ZMod 2) U - bits p ≤ 10 * growth p := by
  letI : MeasurableSpace (Word r) := ⊤
  haveI : MeasurableSingletonClass (Word r) := ⟨fun _ => trivial⟩
  obtain ⟨μ,prob,mass⟩ := probability_law p hp one
  obtain ⟨U,hU⟩ := close_subspace μ
  refine ⟨U, ?_⟩
  simp only [Kernel.rdistm, measure_bits μ p mass, self_bits μ p mass,
    uniform_bits μ p mass one U, subgroup_bits U] at hU
  apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
  unfold growth
  linarith only [hU]

end Noncomputability.Control
end

/- Noncomputability.QuotientEntropy -/
section
/-!
# Entropy loss on passing to a binary quotient

A fiber with at most 2^d points contributes at most d bits per unit
of probability in that fiber. For a linear quotient every fiber is
a translate of the submodule.
-/
namespace Noncomputability.Control
open Finset Nonadditivity

private theorem xlog_mul (x y : ℝ) :
    QIT.xlog2 (x*y) = x * QIT.xlog2 y + y * QIT.xlog2 x := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2]
  by_cases hy : y = 0
  · simp [hy, QIT.xlog2]
  simp only [QIT.xlog2, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
    QIT.log2, Real.log_mul hx hy]
  ring

/-- The probability on one fiber need not be normalized or positive in total. -/
private theorem fiber_entropy {A : Type} [Fintype A] (p : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (d : ℕ) (hd : Fintype.card A ≤ 2^d) :
    -(∑ x, QIT.xlog2 (p x)) ≤ -QIT.xlog2 (∑ x, p x) + (∑ x, p x) * d := by
  let a := ∑ x, p x
  have pos : 0 ≤ a := sum_nonneg fun x _ => hp x
  by_cases ha : a = 0
  · have zero (x) : p x = 0 := le_antisymm
      ((single_le_sum (fun y _ => hp y) (mem_univ x)).trans_eq ha) (hp x)
    simp [zero, QIT.xlog2]
  haveI : Nonempty A := by
    by_contra h
    letI : IsEmpty A := not_nonempty_iff.mp h
    exact ha (by simp [a])
  let f (x) := p x / a
  have nonneg (x) : 0 ≤ f x := div_nonneg (hp x) pos
  have one : ∑ x, f x = 1 := by rw [show f = (fun x => p x / a) from rfl, ← sum_div, div_self ha]
  have bound : -(∑ x, QIT.xlog2 (f x)) ≤ (d : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
    rw [FlagEntropy.shannon_bits_to_nats, ← Real.log_pow]
    exact (Entropy.shannon_le_log_card f nonneg one).trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hd))
  have term (x) : QIT.xlog2 (p x) = a * QIT.xlog2 (f x) + f x * QIT.xlog2 a := by
    rw [← xlog_mul, show a * f x = p x from mul_div_cancel₀ _ ha]
  change -(∑ x, QIT.xlog2 (p x)) ≤ -QIT.xlog2 a + a * d
  simp_rw [term]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, one, one_mul]
  linarith only [mul_le_mul_of_nonneg_left bound pos]

/-- A deterministic map with fibers of size at most 2^d loses at most d bits. -/
theorem entropy_by_fibers {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (f : A → B) (d : ℕ) (size : ∀ y, Fintype.card {x // f x = y} ≤ 2^d) :
    -(∑ x, QIT.xlog2 (p x)) ≤
      -(∑ y, QIT.xlog2 (∑ x, if f x = y then p x else 0)) + d := by
  let q (y) := ∑ x : {x // f x = y}, p x
  have mass : ∑ y, q y = 1 := (Fintype.sum_fiberwise f p).trans one
  have eq (y) : (∑ x, if f x = y then p x else 0) = q y := by
    rw [← sum_filter]
    exact sum_subtype _ (by simp) _
  simp_rw [eq]
  rw [← Fintype.sum_fiberwise f (fun x => QIT.xlog2 (p x)), ← sum_neg_distrib]
  calc
    _ ≤ ∑ y, (-QIT.xlog2 (q y) + q y * d) :=
      sum_le_sum fun y _ => fiber_entropy (fun x : {x // f x = y} => p x)
        (fun x => hp x) d (size y)
    _ = _ := by rw [sum_add_distrib, sum_neg_distrib, ← sum_mul, mass, one_mul]

/-- Quotienting a binary vector by U costs at most dim U bits. -/
theorem quotient_entropy {r : ℕ} (p : (Fin r → ZMod 2) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (U : Submodule (ZMod 2) (Fin r → ZMod 2))
    [Fintype ((Fin r → ZMod 2) ⧸ U)] [DecidableEq ((Fin r → ZMod 2) ⧸ U)] :
    -(∑ x, QIT.xlog2 (p x)) ≤
      -(∑ y : (Fin r → ZMod 2) ⧸ U, QIT.xlog2 (∑ x, if U.mkQ x = y then p x else 0)) +
        Module.finrank (ZMod 2) U := by
  classical
  refine entropy_by_fibers p hp one U.mkQ _ fun y => ?_
  obtain ⟨z,hz⟩ := U.mkQ_surjective y
  let g (x : {x // U.mkQ x = y}) : U :=
    ⟨x.val - z, (Submodule.Quotient.eq U).mp (x.property.trans hz.symm)⟩
  have inj : Function.Injective g := by
    intro x x' h
    apply Subtype.ext
    simpa [g] using congrArg (fun u : U => u.val + z) h
  refine (Fintype.card_le_of_injective g inj).trans_eq ?_
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

end Noncomputability.Control
end

/- Noncomputability.DimensionDeficit -/
section
/-! # Entropy of two quotient observations and subspace expansion -/
namespace Noncomputability.Control
open Nonadditivity Sharing RandomPair Finset

variable {r : ℕ}

theorem quotient_nonneg (V : Submodule (ZMod 2) (Word r)) (p : Word r → ℝ)
    (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) : 0 ≤ quotientH V p := by
  classical
  unfold quotientH
  apply nonneg_of_mul_nonneg_left _ (Real.log_pos one_lt_two)
  rw [FlagEntropy.shannon_bits_to_nats]
  refine Entropy.shannon_nonneg _ (fun y => sum_nonneg fun x _ => ?_) ?_
  · split
    · exact hp x
    · exact le_rfl
  · rw [sum_comm]
    refine Eq.trans (sum_congr rfl (fun x _ => ?_)) one
    rw [sum_eq_single_of_mem (V.mkQ x) (mem_univ _)]
    · exact if_pos rfl
    · intro y _ hy
      exact if_neg (Ne.symm hy)

theorem subspace_deficit (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (U : Submodule (ZMod 2) (Word r)) (p q : Word r → ℝ)
    (hp : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (h : (r : ℝ) ≤ -(∑ i, QIT.xlog2 (p i)) + -(∑ i, QIT.xlog2 (q i))) :
    let V := common L U
    let i : ℝ := Module.finrank (ZMod 2) U
    let j : ℝ := Module.finrank (ZMod 2) V
    3 * (r-i) ≤ 10 * (i-j) + 3 * (quotientH V p + quotientH V q) := by
  classical
  let V := common L U
  let i := Module.finrank (ZMod 2) U
  let j := Module.finrank (ZMod 2) V
  have sub : V ≤ U := by
    refine (iInf_le (fun k => U.comap (L k).toLinearMap) 0).trans ?_
    rw [first]
    exact le_rfl
  have le : j ≤ i := Submodule.finrank_mono sub
  have he : 3 * min i (r-i) ≤ 10 * (i-j) := by
    simpa only [Word,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using! expand U
  have lp : -(∑ x, QIT.xlog2 (p x)) ≤ quotientH V p + j := quotient_entropy p hp p1 V
  have lq : -(∑ x, QIT.xlog2 (q x)) ≤ quotientH V q + j := quotient_entropy q hq q1 V
  have z := add_nonneg (quotient_nonneg V p hp p1) (quotient_nonneg V q hq q1)
  have nz : 10*(j : ℝ) ≤ 10*i := by exact_mod_cast Nat.mul_le_mul_left 10 le
  change 3*((r : ℝ)-i) ≤ 10*((i : ℝ)-j) + 3*(quotientH V p + quotientH V q)
  rcases le_total i (r-i) with hi | hi
  · have a : 3*(i : ℝ)+10*j ≤ 10*i := by exact_mod_cast (show 3*i+10*j ≤ 10*i by omega)
    linarith only [a,nz,h,lp,lq]
  · have a : 3*(r : ℝ)+10*j ≤ 13*i := by exact_mod_cast (show 3*r+10*j ≤ 13*i by omega)
    linarith only [a,z]

end Noncomputability.Control
end

/- Noncomputability.Uncertainty -/
section
/-!
# Measurement uncertainty for mutually unbiased bases

We apply relative entropy monotonicity to a state and its diagonal part.
The second measurement sends the diagonal part to the uniform distribution.
All entropies use bits.
-/

noncomputable section
namespace Noncomputability.Control

open Finset QIT
open scoped Matrix MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Measure after applying the change of basis `U`, keeping only the outcome. -/
def measureBasis (U : Matrix D D ℂ) (hU : Uᴴ * U = 1) : QIT.Channel D D :=
  QIT.Channel.measure {
    effects := fun i => Matrix.vecMulVec (star (U i)) (U i)
    pos := fun i => Matrix.posSemidef_vecMulVec_star_self (U i)
    sum_eq_one := by
      ext j k
      simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrArg (fun A : Matrix D D ℂ => A j k) hU }

theorem measureBasis_matrix (ρ : QIT.State D) (U : Matrix D D ℂ) (hU : Uᴴ * U = 1) :
    ((measureBasis U hU).applyState ρ).matrix =
      Matrix.diagonal (fun i => (U * ρ.matrix * Uᴴ) i i) := by
  unfold measureBasis
  change (QIT.Channel.measure _).map ρ.matrix = _
  rw [QIT.Channel.measure_map_state_diagonal]
  congr 1
  funext i
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem real_entry (ρ : QIT.State D) (i : D) :
    ((ρ.matrix i i).re : ℂ) = ρ.matrix i i :=
  Complex.ext rfl (Complex.nonneg_iff.mp (ρ.pos.diag_nonneg (i := i))).2

private theorem diagonal_re (ρ : QIT.State D) (d : D → ℂ)
    (h : ρ.matrix = Matrix.diagonal d) :
    ρ.matrix = Matrix.diagonal (fun i => ((d i).re : ℂ)) := by
  rw [h]
  congr 1
  funext i
  simpa only [h, Matrix.diagonal_apply_eq] using (real_entry ρ i).symm

/-- A flat basis takes any dephased state to the uniform law. -/
theorem unbiased_uniform (ρ σ : QIT.State D)
    (hσ : σ.matrix = Matrix.diagonal (fun i => ρ.matrix i i))
    (U : Matrix D D ℂ) (hU : Uᴴ * U = 1)
    (flat : ∀ i j, Complex.normSq (U i j) = (Fintype.card D : ℝ)⁻¹) :
    ((measureBasis U hU).applyState σ).matrix =
      Matrix.diagonal (fun _ => (Complex.ofReal ((Fintype.card D : ℝ)⁻¹))) := by
  rw [measureBasis_matrix, hσ]
  congr 1
  funext i
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have htr : ∑ j, ρ.matrix j j = 1 := ρ.trace_eq_one
  calc
    _ = ∑ j, ρ.matrix j j * (Complex.ofReal ((Fintype.card D : ℝ)⁻¹)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_comm _ (ρ.matrix j j), mul_assoc, Complex.star_def, Complex.mul_conj, flat]
    _ = _ := by rw [← sum_mul, htr, one_mul]

private theorem relative_diagonal (ρ σ : QIT.State D) (p : D → ℝ)
    (hσ : σ.matrix = Matrix.diagonal (fun i => (p i : ℂ)))
    (h : Matrix.Supports ρ.matrix σ.matrix) :
    ρ.relativeEntropy σ =
      ((-ρ.vonNeumann - ∑ i, (ρ.matrix i i).re * QIT.log2 (p i) : ℝ) : EReal) := by
  rw [QIT.State.relativeEntropy_eq_coe_of_supports _ _ h]
  congr 1
  have he := QIT.State.vonNeumann_psdSupportCompressedState_eq ρ σ.pos h
  have ht := QIT.State.trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero ρ σ.pos h
  have hf : (fun x : ℝ => if x = 0 then 0 else Real.log x) = Real.log := by
    funext x
    split
    · subst x
      simp
    · rfl
  rw [hf] at ht
  simp only [QIT.State.relativeEntropyPSDReferenceTraceLogFinite, he]
  change -ρ.vonNeumann - (psdSupportCompress σ.matrix σ.pos ρ.matrix * _).trace.re / Real.log 2 = _
  rw [ht, hσ, QIT.cfc_diagonal_ofReal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    sum_div, QIT.log2, mul_div_assoc]

/-- The two classical entropies sum to at least log dimension plus the input entropy. -/
theorem uncertainty (ρ : QIT.State D) (U : Matrix D D ℂ) (hU : Uᴴ * U = 1)
    (flat : ∀ i j, Complex.normSq (U i j) = (Fintype.card D : ℝ)⁻¹) :
    QIT.log2 (Fintype.card D) + ρ.vonNeumann ≤
      (-(∑ i, QIT.xlog2 (ρ.matrix i i).re)) +
      (-(∑ i, QIT.xlog2 ((U * ρ.matrix * Uᴴ) i i).re)) := by
  let σ := (measureBasis 1 (by simp)).applyState ρ
  let Φ := measureBasis U hU
  let τ := Φ.applyState ρ
  have hd : σ.matrix = Matrix.diagonal (fun i => ρ.matrix i i) := by
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
      measureBasis_matrix ρ 1 (by simp)
  have hd' := diagonal_re σ _ hd
  have hu := unbiased_uniform ρ σ hd U hU flat
  have hs : Matrix.Supports ρ.matrix σ.matrix := by
    rw [hd']
    apply Matrix.Supports.of_posSemidef_diagonal ρ.pos
    · exact fun i => (Complex.nonneg_iff.mp (ρ.pos.diag_nonneg (i := i))).1
    · intro i hi
      rw [← real_entry ρ i, hi, Complex.ofReal_zero]
  have hs' : Matrix.Supports τ.matrix (Φ.applyState σ).matrix := by
    haveI := ρ.nonempty
    rw [show (Φ.applyState σ).matrix = _ from hu]
    apply Matrix.Supports.of_posSemidef_diagonal τ.pos
    · intro i
      positivity
    · intro i hi
      exact (ne_of_gt (by positivity : 0 < (Fintype.card D : ℝ)⁻¹) hi).elim
  have hτ := QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal τ _
    (diagonal_re τ _ (measureBasis_matrix ρ U hU))
  have hx (x : ℝ) : x * QIT.log2 x = QIT.xlog2 x := by
    unfold QIT.xlog2
    split
    · subst x
      simp
    · rfl
  have hsum : ∑ i, (τ.matrix i i).re = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using τ.trace_re_eq_one
  have hneg : QIT.log2 ((Fintype.card D : ℝ)⁻¹) = -QIT.log2 (Fintype.card D) := by
    rw [QIT.log2, QIT.log2, Real.log_inv, neg_div]
  have hdata := QIT.State.relativeEntropy_dataProcessing_channel_ge ρ σ Φ
  change τ.relativeEntropy (Φ.applyState σ) ≤ ρ.relativeEntropy σ at hdata
  rw [relative_diagonal ρ σ _ hd' hs, relative_diagonal τ _ _ hu hs',
    EReal.coe_le_coe_iff, ← sum_mul, hsum, one_mul, hneg, hτ] at hdata
  simp only [hx] at hdata
  linarith only [hdata]

end Noncomputability.Control
end
end

/- Noncomputability.ControlDeficit -/
section
/-!
# Expansion and uncertainty at a fixed measurement history

Both measurements are applied to the same state and use the same
subspace. No entropy or independence assumption on that state is needed.
-/
namespace Noncomputability.Control
open Sharing RandomPair
open scoped Matrix

theorem control_deficit {r : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (U : Submodule (ZMod 2) (Word r)) (ρ : QIT.State (Word r)) :
    let V := common L U
    let i : ℝ := Module.finrank (ZMod 2) U
    let j : ℝ := Module.finrank (ZMod 2) V
    3 * (r - i) ≤ 10 * (i - j) +
      3 * (quotientH V (fun x => (ρ.matrix x x).re) +
           quotientH V (fun x => ((walsh r * ρ.matrix * (walsh r)ᴴ) x x).re)) := by
  obtain ⟨p,p1⟩ := diag_prob ρ
  obtain ⟨q,q1⟩ := other_prob ρ (walsh r) (walsh_unitary r)
  apply subspace_deficit L first expand U _ _ p p1 q q1
  refine le_trans ?_ (uncertainty ρ _ (walsh_unitary r) (walsh_flat r))
  have eq : QIT.log2 (Fintype.card (Word r)) = r := by
    simp only [QIT.log2,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'
  rw [eq]
  exact le_add_of_nonneg_right ρ.vonNeumann_nonneg

end Noncomputability.Control
end

/- Noncomputability.FiveQuotients -/
section
/-!
# Entropy of simultaneous quotient observations

The joint observation has the same fibers as the quotient by the common
subspace. We compare its law with the product of the marginal laws, including
outcomes with zero probability.
-/

noncomputable section
namespace Noncomputability.Control
open Finset Sharing RandomPair

section Observations
variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype K]

private def mass (p : A → ℝ) (f : A → B) (b : B) : ℝ :=
  ∑ x, if f x = b then p x else 0

private theorem average (p : A → ℝ) (f : A → B) (g : B → ℝ) :
    ∑ b, mass p f b * g b = ∑ x, p x * g (f x) := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  simp

private theorem total (p : A → ℝ) (f : A → B) (one : ∑ x, p x = 1) :
    ∑ b, mass p f b = 1 := by
  simpa only [mul_one, one] using average p f (fun _ => 1)

private theorem xlog (z : ℝ) : QIT.xlog2 z = z * QIT.log2 z := by
  by_cases h : z = 0 <;> simp [QIT.xlog2, h]

/-- The summand in Gibbs' inequality for the product of the marginals. -/
private theorem product_term (a : ℝ) (m : K → ℝ) (ha : 0 ≤ a) (hm : ∀ k, a ≤ m k) :
    a * (∑ k, QIT.log2 (m k)) ≤ a * QIT.log2 a + ((∏ k, m k) - a) / Real.log 2 := by
  by_cases hz : a = 0
  · subst a
    simpa using div_nonneg (prod_nonneg fun k (_ : k ∈ univ) => hm k)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hpos := lt_of_le_of_ne ha (Ne.symm hz)
  have hmp (k) := hpos.trans_le (hm k)
  have hprod : 0 < ∏ k, m k := prod_pos fun k _ => hmp k
  have h := Real.log_le_sub_one_of_pos (div_pos hprod hpos)
  rw [Real.log_div hprod.ne' hz, Real.log_prod (fun k _ => (hmp k).ne')] at h
  replace h := mul_le_mul_of_nonneg_left h ha
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hz, mul_one] at h
  simp only [QIT.log2, ← sum_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) (Real.log_pos one_lt_two).le

/-- Subadditivity for simultaneous observations on any finite probability space. -/
private theorem observations [DecidableEq K] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (F : A → K → B) :
    ∑ k, ∑ x, p x * QIT.log2 (mass p (fun t => F t k) (F x k)) ≤
      ∑ x, p x * QIT.log2 (mass p F (F x)) := by
  let m (k : K) := mass p (fun t => F t k)
  have h0 (y) : 0 ≤ mass p F y := sum_nonneg fun x _ => by
    split
    · exact hp x
    · exact le_rfl
  have hle (y : K → B) (k : K) : mass p F y ≤ m k (y k) := by
    refine sum_le_sum fun x _ => ?_
    by_cases h : F x = y
    · simp [h]
    · simp only [if_neg h]
      split
      · exact hp x
      · exact le_rfl
  have h := sum_le_sum fun y (_ : y ∈ univ) =>
    product_term (mass p F y) (fun k => m k (y k)) (h0 y) (hle y)
  have hprod : (∑ y : K → B, ∏ k, m k (y k)) = 1 := by
    rw [← Fintype.prod_sum m]
    exact prod_eq_one fun k _ => total p _ one
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hprod, total p F one, sub_self,
    zero_div, add_zero, average p F (fun y => ∑ k, QIT.log2 (m k (y k))),
    average p F (fun y => QIT.log2 (mass p F y))] at h
  simp only [mul_sum] at h
  rw [sum_comm]
  exact h

end Observations

variable {r : ℕ}

private theorem quotientH_observation {B : Type} [Fintype B] [DecidableEq B]
    (U : Submodule (ZMod 2) (Word r)) (p : Word r → ℝ)
    (f : Word r → B) (hf : ∀ x y, U.mkQ x = U.mkQ y ↔ f x = f y) :
    quotientH U p = -(∑ x, p x * QIT.log2 (mass p f (f x))) := by
  classical
  change -(∑ y, QIT.xlog2 (mass p U.mkQ y)) = _
  simp only [xlog]
  rw [average p U.mkQ (fun y => QIT.log2 (mass p U.mkQ y))]
  simp only [mass, hf]

private theorem comap_fiber (U : Submodule (ZMod 2) (Word r)) (A : Change (Word r))
    (x y : Word r) :
    (U.comap A.toLinearMap).mkQ x = (U.comap A.toLinearMap).mkQ y ↔
      U.mkQ (A x) = U.mkQ (A y) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
  rfl

theorem quotientH_comap (U : Submodule (ZMod 2) (Word r)) (A : Change (Word r))
    (p : Word r → ℝ) : quotientH (U.comap A.toLinearMap) p = quotientH U (p ∘ A.symm) := by
  classical
  rw [quotientH_observation _ p (fun x => U.mkQ (A x)) (comap_fiber U A),
    quotientH_observation U _ U.mkQ (fun _ _ => Iff.rfl)]
  have eq (x) : mass (p ∘ A.symm) U.mkQ (U.mkQ (A x)) =
      mass p (fun t => U.mkQ (A t)) (U.mkQ (A x)) := by
    unfold mass
    rw [← A.toEquiv.sum_comp (fun t => if U.mkQ t = U.mkQ (A x) then (p ∘ A.symm) t else 0)]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : U.mkQ (A t) = U.mkQ (A x) <;>
      simp only [LinearEquiv.coe_toEquiv, if_pos, h, Function.comp_apply,
        LinearEquiv.symm_apply_apply]
  rw [← A.toEquiv.sum_comp (fun x => (p ∘ A.symm) x *
    QIT.log2 (mass (p ∘ A.symm) U.mkQ (U.mkQ x)))]
  simp only [LinearEquiv.coe_toEquiv, eq, Function.comp_apply, LinearEquiv.symm_apply_apply]

theorem five_quotients (L : Fin 5 → Change (Word r)) (U : Submodule (ZMod 2) (Word r))
    (p : Word r → ℝ) (hp : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1) :
    quotientH (common L U) p ≤ ∑ k, quotientH (U.comap (L k).toLinearMap) p := by
  classical
  let F (x : Word r) (k : Fin 5) := U.mkQ (L k x)
  have joint (x y) : (common L U).mkQ x = (common L U).mkQ y ↔ F x = F y := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      common, Submodule.mem_iInf, funext_iff]
    exact forall_congr' fun k => by
      rw [← show (U.comap (L k).toLinearMap).mkQ x =
        (U.comap (L k).toLinearMap).mkQ y ↔ F x k = F y k from comap_fiber U (L k) x y,
        Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have marginal (k) := quotientH_observation _ p (fun x => F x k) (comap_fiber U (L k))
  rw [quotientH_observation _ p F joint]
  simp only [marginal, sum_neg_distrib, neg_le_neg_iff]
  exact observations p hp p1 F

end Noncomputability.Control
end
end

/- Noncomputability.History -/
section
/-!
# Expansion and uncertainty averaged over the control histories

The law of the history, its chosen subspace and the conditional state
are all arbitrary. The same state and the same subspace must be used
for both choices of the current measurement basis.
-/
namespace Noncomputability.Control
open RandomPair Sharing Finset
open scoped Matrix

variable {r : ℕ} (L : Fin 5 → Change (Word r)) (U : Submodule (ZMod 2) (Word r))
    (ρ : QIT.State (Word r))

private theorem two_bounds (a : Bool) :
    let p := outcome ρ a
    let V := common L U
    let c := ∑ k, quotientH U (p ∘ (L k).symm)
    quotientH V p ≤ c ∧ -(∑ x, QIT.xlog2 (p x)) ≤ c + Module.finrank (ZMod 2) V := by
  classical
  have pr : (∀ x, 0 ≤ outcome ρ a x) ∧ (∑ x, outcome ρ a x) = 1 := by
    cases a
    · exact other_prob ρ _ (walsh_unitary r)
    · exact diag_prob ρ
  have five := five_quotients L U _ pr.1 pr.2
  simp_rw [quotientH_comap] at five
  refine ⟨five,?_⟩
  exact (quotient_entropy _ pr.1 pr.2 (common L U)).trans (add_le_add_left five _)

theorem history_pointwise (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L) :
    3 * (r : ℝ) ≤ 13 * Module.finrank (ZMod 2) U - 10 * meanEntropy ρ +
      16 * quotientCost L U ρ := by
  obtain ⟨x,hx⟩ := two_bounds L U ρ true
  obtain ⟨z,hz⟩ := two_bounds L U ρ false
  have dim := control_deficit L first expand U ρ
  simp only [meanEntropy,quotientCost,Fintype.sum_bool,outcome,Bool.false_eq_true,if_true,if_false]
    at x hx z hz ⊢
  dsimp only at dim
  linarith! only [dim,x,hx,z,hz]

theorem averaged_deficit {r : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    {F : Type} [Fintype F] (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    (U : F → Submodule (ZMod 2) (Word r)) (ρ : F → QIT.State (Word r))
    (h a b c : ℝ)
    (dim : (∑ f, p f * (Module.finrank (ZMod 2) (U f) : ℝ)) ≤ h+a)
    (ent : h-b ≤ ∑ f, p f * meanEntropy (ρ f))
    (cost : (∑ f, p f * quotientCost L (U f) (ρ f)) ≤ c) :
    3 * (r-h) ≤ 13*a + 10*b + 16*c := by
  have point (f) := mul_le_mul_of_nonneg_left (history_pointwise L (U f) (ρ f) first expand)
    (hp f)
  have avg := sum_le_sum (s := univ) fun f _ => point f
  have regroup (f) : p f * (13 * Module.finrank (ZMod 2) (U f) - 10 * meanEntropy (ρ f) +
      16 * quotientCost L (U f) (ρ f)) =
      13 * (p f * Module.finrank (ZMod 2) (U f)) - 10 * (p f * meanEntropy (ρ f)) +
      16 * (p f * quotientCost L (U f) (ρ f)) := by ring
  simp only [regroup,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,one,one_mul] at avg
  linarith only [avg,dim,ent,cost]

end Noncomputability.Control
end

/- Noncomputability.QuotientSum -/
section
/-!
# Comparing two quotient entropies using the sum of the inputs

Given the sum, either quotient determines the other. We bound the change in
entropy by the mutual information of the sum and the second input, using
Gibbs' inequality against a law of mass at most one. This also covers cosets
of zero mass.
-/

noncomputable section
namespace Noncomputability.Control
open Sharing Finset Nonadditivity

namespace AdditiveBound
variable {G C : Type} [AddCommGroup G] [AddCommGroup C]
  [Fintype G] [Fintype C] [DecidableEq C]

private def law (f : G →+ C) (p : G → ℝ) (v : C) : ℝ :=
  ∑ x, if f x = v then p x else 0

private theorem law_average (f : G →+ C) (p : G → ℝ) (g : C → ℝ) :
    (∑ x, p x * g (f x)) = ∑ v, law f p v * g v := by
  simp only [law, sum_mul]
  rw [sum_comm]
  simp

omit [Fintype C] in
private theorem law_nonneg (f : G →+ C) (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (v : C) :
    0 ≤ law f p v :=
  sum_nonneg fun x _ => ite_nonneg (hp x) le_rfl

omit [Fintype C] in
private theorem law_ge (f : G →+ C) (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (x : G) :
    p x ≤ law f p (f x) := by
  have h := single_le_sum (f := fun z => if f z = f x then p z else 0)
    (fun z _ => ite_nonneg (hp z) le_rfl) (mem_univ x)
  simpa only [if_true, law] using h

private theorem sum_shift (g : G → G → ℝ) :
    (∑ x, ∑ y, g x y) = ∑ s, ∑ y, g (s - y) y := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun y _ => ((Equiv.subRight y).sum_comp (fun x => g x y)).symm

/-- Conditional on the sum, sample the first image, then the second input
given its image. A zero denominator simply discards the corresponding mass. -/
private theorem trial_mass (f : G →+ C) (A : C → ℝ) (Y S : G → ℝ)
    (ha : ∀ v, 0 ≤ A v) (ha1 : ∑ v, A v = 1)
    (hs : ∀ s, 0 ≤ S s) (hs1 : ∑ s, S s = 1) :
    (∑ x, ∑ y, S (x + y) * (Y y * (A (f x) / law f Y (f y)))) ≤ 1 := by
  have bound (u : C) : (∑ y, Y y * (A (u - f y) / law f Y (f y))) ≤ 1 := by
    rw [law_average f Y (fun v => A (u - v) / law f Y v)]
    calc
      _ ≤ ∑ v, A (u - v) := by
        apply sum_le_sum
        intro v _
        by_cases hv : law f Y v = 0
        · rw [hv, zero_mul]
          exact ha _
        · exact (mul_div_cancel₀ _ hv).le
      _ = 1 := ((Equiv.subLeft u).sum_comp A).trans ha1
  rw [sum_shift]
  simp only [sub_add_cancel, map_sub, ← mul_sum]
  exact (sum_le_sum fun s _ => mul_le_of_le_one_right (hs s) (bound (f s))).trans_eq hs1

private theorem gibbs_term (p a b c d : ℝ) (hp : 0 ≤ p)
    (ht : 0 ≤ a * (b * (c / d)))
    (support : 0 < p → 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) :
    p - a * (b * (c / d)) +
      (p * Real.log a + p * Real.log b + p * Real.log c - p * Real.log d)
      ≤ p * Real.log p := by
  by_cases hz : p = 0
  · simp [hz, ht]
  have pos := lt_of_le_of_ne hp (Ne.symm hz)
  obtain ⟨ha, hb, hc, hd⟩ := support pos
  have ht' : 0 < a * (b * (c / d)) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos ht' pos)
  rw [Real.log_div ht'.ne' hz, Real.log_mul ha.ne' (by positivity),
      Real.log_mul hb.ne' (by positivity), Real.log_div hc.ne' hd.ne'] at h
  replace h := mul_le_mul_of_nonneg_left h hp
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hz, mul_one] at h
  linarith only [h]

private theorem image_sum (p : G × G → ℝ) (hp : ∀ z, 0 ≤ p z)
    (one : ∑ z, p z = 1) (f : G →+ C) :
    (-(∑ v, QIT.xlog2 (law f (fun y => ∑ x, p (x,y)) v))) ≤
      (-(∑ u, QIT.xlog2 (law f (fun x => ∑ y, p (x,y)) u))) +
      (-(∑ s, QIT.xlog2 (∑ y, p (s-y,y)))) -
      (-(∑ z, QIT.xlog2 (p z))) + (-(∑ y, QIT.xlog2 (∑ x, p (x,y)))) := by
  let X (x : G) := ∑ y, p (x,y)
  let Y (y : G) := ∑ x, p (x,y)
  let S (s : G) := ∑ y, p (s-y,y)
  let A := law f X
  let B := law f Y
  have hx (x) : 0 ≤ X x := sum_nonneg fun _ _ => hp _
  have hy (y) : 0 ≤ Y y := sum_nonneg fun _ _ => hp _
  have hs (s) : 0 ≤ S s := sum_nonneg fun _ _ => hp _
  have ha := law_nonneg f X hx
  have hb := law_nonneg f Y hy
  rw [Fintype.sum_prod_type] at one
  have ha1 : ∑ v, A v = 1 := by
    have h1 : ∑ x, X x = 1 := one
    simpa only [mul_one, h1] using (law_average f X (fun _ => 1)).symm
  have hs1 : ∑ s, S s = 1 := (sum_shift (fun x y => p (x,y))).symm.trans one
  have ht := trial_mass f A Y S ha ha1 hs hs1
  have term (x y : G) := gibbs_term (p (x,y)) (S (x+y)) (Y y) (A (f x)) (B (f y))
    (hp _) (mul_nonneg (hs _) (mul_nonneg (hy _) (div_nonneg (ha _) (hb _)))) (by
      intro pos
      have xt : 0 < X x :=
        pos.trans_le (single_le_sum (f := fun z => p (x,z)) (fun _ _ => hp _) (mem_univ y))
      have yt : 0 < Y y :=
        pos.trans_le (single_le_sum (f := fun z => p (z,y)) (fun _ _ => hp _) (mem_univ x))
      have st : 0 < S (x+y) := by
        have val : 0 < p (x+y-y,y) := by rwa [add_sub_cancel_right]
        exact val.trans_le (single_le_sum (f := fun z => p (x+y-z,z))
          (fun _ _ => hp _) (mem_univ y))
      exact ⟨st, yt, xt.trans_le (law_ge f X hx x), yt.trans_le (law_ge f Y hy y)⟩)
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => term x y
  simp only [sum_add_distrib, sum_sub_distrib] at h
  have a : (∑ x, ∑ y, p (x,y) * Real.log (A (f x))) = ∑ u, A u * Real.log (A u) := by
    simp only [← sum_mul]
    exact law_average f X (fun u => Real.log (A u))
  have b : (∑ x, ∑ y, p (x,y) * Real.log (B (f y))) = ∑ v, B v * Real.log (B v) := by
    rw [sum_comm]
    simp only [← sum_mul]
    exact law_average f Y (fun v => Real.log (B v))
  have s : (∑ x, ∑ y, p (x,y) * Real.log (S (x+y))) = ∑ u, S u * Real.log (S u) := by
    rw [sum_shift]
    simp only [sub_add_cancel, ← sum_mul, S]
  have y : (∑ x, ∑ y, p (x,y) * Real.log (Y y)) = ∑ u, Y u * Real.log (Y u) := by
    rw [sum_comm]
    simp only [← sum_mul, Y]
  rw [one, a, b, s, y] at h
  apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
  simp only [add_mul, sub_mul, FlagEntropy.shannon_bits_to_nats, Entropy.shannon]
  rw [Fintype.sum_prod_type]
  change -(∑ v, B v * Real.log (B v)) ≤ -(∑ u, A u * Real.log (A u)) +
    -(∑ s, S s * Real.log (S s)) - -(∑ x, ∑ y, p (x,y) * Real.log (p (x,y))) +
    -(∑ y, Y y * Real.log (Y y))
  linarith only [h, ht]

end AdditiveBound

/-- The difference in quotient entropies is bounded by I(Y : X+Y), in bits.
The two words may have any joint law. -/
theorem quotient_sum {r : ℕ} (p : Word r × Word r → ℝ) (hp : ∀ z, 0 ≤ p z)
    (one : ∑ z, p z = 1) (U : Submodule (ZMod 2) (Word r)) :
    quotientH U (fun y => ∑ x, p (x,y)) ≤
      quotientH U (fun x => ∑ y, p (x,y)) +
      (-(∑ s, QIT.xlog2 (∑ y, p (s-y,y)))) -
      (-(∑ z, QIT.xlog2 (p z))) + (-(∑ y, QIT.xlog2 (∑ x, p (x,y)))) := by
  classical
  exact AdditiveBound.image_sum p hp one U.mkQ.toAddMonoidHom

end Noncomputability.Control
end
end

/- Noncomputability.Correlation -/
section
/-!
# Cost of the five observed quotients

For each choice of basis, the joint law of the two words may be different.
Changing the second word by an invertible linear map preserves its entropy
and the joint entropy. The information term is therefore evaluated on the
original coupling, with the linear map appearing only in the sum.
-/

namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r : ℕ}

private theorem quotient_of_change (L : Change (Word r)) (U : Submodule (ZMod 2) (Word r))
    (p : Word r → ℝ) (one : ∑ x, p x = 1)
    (ρ : QIT.State (Word r)) (P : Joint r) (joint : Compatible p ρ P) (a : Bool) :
    quotientH U (outcome ρ a ∘ L.symm) ≤ quotientH U p + sumInfo L (P a) := by
  let Q : Word r × Word r → ℝ := fun z => P a (z.1, L.symm z.2)
  have left (x) : ∑ y, Q (x,y) = p x :=
    (L.symm.toEquiv.sum_comp (fun y => P a (x,y))).trans (joint.left a x)
  have right : (fun y => ∑ x, Q (x,y)) = outcome ρ a ∘ L.symm :=
    funext fun y => joint.right a (L.symm y)
  have qone : ∑ z, Q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [left, one]
  have sumLaw : (fun s => ∑ y, Q (s-y,y)) = (fun s => ∑ y, P a (s-L y,y)) := by
    funext s
    simpa only [LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply] using
      L.symm.toEquiv.sum_comp (fun y => P a (s-L y,y))
  have jointBits : bits Q = bits (P a) := by
    unfold bits
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    exact sum_congr rfl fun x _ =>
      L.symm.toEquiv.sum_comp (fun y => QIT.xlog2 (P a (x,y)))
  have secondBits : bits (outcome ρ a ∘ L.symm) = bits (fun y => ∑ x, P a (x,y)) := by
    simp only [bits, joint.right]
    exact congrArg Neg.neg (L.symm.toEquiv.sum_comp (fun y => QIT.xlog2 (outcome ρ a y)))
  have h := quotient_sum Q (fun _ => joint.nonneg a _) qone U
  change quotientH U (fun y => ∑ x, Q (x,y)) ≤
    quotientH U (fun x => ∑ y, Q (x,y)) + bits (fun s => ∑ y, Q (s-y,y)) -
    bits Q + bits (fun y => ∑ x, Q (x,y)) at h
  rw [right, funext left, sumLaw, jointBits, secondBits] at h
  unfold sumInfo
  linarith only [h]

/-- A common first marginal suffices to charge the quotient five times,
even when the joint distribution depends on the basis. -/
theorem quotient_cost (L : Fin 5 → Change (Word r)) (U : Submodule (ZMod 2) (Word r))
    (p : Word r → ℝ) (one : ∑ x, p x = 1)
    (ρ : QIT.State (Word r)) (P : Joint r) (joint : Compatible p ρ P) :
    quotientCost L U ρ ≤ 5 * quotientH U p + totalInfo L P := by
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun k _ =>
    quotient_of_change (L k) U p one ρ P joint a
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold quotientCost totalInfo
  linarith only [h]

end Noncomputability.Control
end

/- Noncomputability.ConditionalJoint -/
section
/-! # Marginal and joint entropies of a compatible pair of measurements -/

namespace Noncomputability.Control
open Sharing Finset

variable {r : ℕ}

theorem yBits_eq (p : Word r → ℝ) (ρ : QIT.State (Word r)) (P : Joint r)
    (joint : Compatible p ρ P) : yBits P = meanEntropy ρ := by
  simp only [yBits, meanEntropy, bits, joint.right]

private theorem first_law (f : Word r × Word r → ℝ) :
    law f Prod.fst = fun x => ∑ y, f (x,y) := by
  funext x
  rw [law, Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

private theorem second_law (f : Word r × Word r → ℝ) :
    law f Prod.snd = fun y => ∑ x, f (x,y) := by
  funext y
  simp [law, Fintype.sum_prod_type]

/-- Subadditivity is applied separately at each setting. The first
marginal remains the same even if the coupling changes with the setting. -/
theorem joint_bits_le (p : Word r → ℝ) (one : ∑ x, p x = 1)
    (ρ : QIT.State (Word r)) (P : Joint r) (joint : Compatible p ρ P) :
    jointBits P ≤ bits p + yBits P := by
  have h (a : Bool) : bits (P a) ≤ bits p + bits (fun y => ∑ x, P a (x,y)) := by
    have mass : ∑ z, P a z = 1 := by
      simp only [Fintype.sum_prod_type, joint.left, one]
    simpa only [first_law, second_law, joint.left] using
      bits_subadditive (P a) (joint.nonneg a) mass
  have total := sum_le_sum (s := univ) fun a _ => h a
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat] at total
  unfold jointBits yBits
  linarith only [total]

end Noncomputability.Control
end

/- Noncomputability.OneHistory -/
section
/-! # One history before the choice of the second control basis -/
namespace Noncomputability.Control
open Sharing RandomPair

/-- The subspace is common to both choices of basis. The joint laws
may depend on the basis, even when the first marginal is fixed. -/
theorem deficit_of_subspace {r : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (p : Word r → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1)
    (ρ : QIT.State (Word r)) (P : Joint r) (joint : Compatible p ρ P)
    (U : Submodule (ZMod 2) (Word r))
    (bound : 2 * quotientH U p + Module.finrank (ZMod 2) U - bits p ≤ 10 * growth p) :
    3 * (r : ℝ) ≤ 13 * bits p - 10 * yBits P + 670 * growth p + 16 * totalInfo L P := by
  classical
  have loss : bits p ≤ quotientH U p + Module.finrank (ZMod 2) U :=
    quotient_entropy p hp one U
  have small : quotientH U p ≤ 10 * growth p := by linarith only [bound, loss]
  have cost := quotient_cost L U p one ρ P joint
  have deficit := history_pointwise L U ρ first expand
  rw [yBits_eq p ρ P joint]
  linarith only [small, bound, cost, deficit]

end Noncomputability.Control
end

/- Noncomputability.Mixture -/
section
/-! # Entropy under mixing and translation -/
namespace Noncomputability.Control
open Finset Sharing

private theorem bits_nats {A : Type} [Fintype A] (p : A → ℝ) :
    bits p * Real.log 2 = ∑ x, Real.negMulLog (p x) := by
  rw [bits, Nonadditivity.FlagEntropy.shannon_bits_to_nats, Nonadditivity.Entropy.shannon]
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib]

theorem bits_concave {A B : Type} [Fintype A] [Fintype B] (q : A → ℝ) (p : A → B → ℝ)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w x, 0 ≤ p w x) :
    ∑ w, q w * bits (p w) ≤ bits (fun x => ∑ w, q w * p w x) := by
  apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
  rw [sum_mul, bits_nats]
  simp_rw [mul_assoc, bits_nats, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
    (t := univ) (w := q) (p := fun i => p i x) (fun w _ => hq w) one (fun w _ => hp w x)

theorem sum_mixture {r : ℕ} (q : Word r → ℝ) (p : Word r → Word r → ℝ)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w x, 0 ≤ p w x) :
    ∑ w, q w * bits (selfSum (p w)) ≤ bits (fun s => ∑ w, q w * selfSum (p w) (s - w)) := by
  let P (w s : Word r) := selfSum (p w) (s - w)
  have same (w) : bits (selfSum (p w)) = bits (P w) := by
    unfold bits
    exact congrArg Neg.neg ((Equiv.subRight w).sum_comp (fun s => QIT.xlog2 (selfSum (p w) s))).symm
  simp_rw [same]
  exact bits_concave q P hq one fun w _ =>
    sum_nonneg fun x _ => mul_nonneg (hp w x) (hp w _)

end Noncomputability.Control
end

/- Noncomputability.AverageInfo -/
section
/-!
# Averaging the information cost over a conditioning variable

The law of an observed word under a mixture is the mixture of its conditional
laws. Apply concavity separately to each basis and each linear map.
-/

namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r : ℕ} {F : Type} [Fintype F]

private theorem averaged_observation (q : F → ℝ) (P : F → Joint r)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w a z, 0 ≤ P w a z)
    (a : Bool) (Z : Word r → Word r → Word r × Word r) :
    (∑ w, q w * bits (fun u => ∑ x, P w a (Z u x))) ≤
      bits (fun u => ∑ x, mix q P a (Z u x)) := by
  refine (bits_concave q (fun w u => ∑ x, P w a (Z u x)) hq one
    (fun w u => sum_nonneg fun x _ => hp w a (Z u x))).trans_eq ?_
  apply congrArg bits
  funext u
  simp only [mix, mul_sum]
  rw [sum_comm]

theorem averaged_y (q : F → ℝ) (P : F → Joint r)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w a z, 0 ≤ P w a z) :
    (∑ w, q w * yBits (P w)) ≤ yBits (mix q P) := by
  simp only [yBits, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun a _ => averaged_observation q P hq one hp a (fun y x => (x,y))

private theorem averaged_sum (L : Fin 5 → Change (Word r)) (q : F → ℝ) (P : F → Joint r)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w a z, 0 ≤ P w a z) :
    (∑ w, q w * sumBits L (P w)) ≤ sumBits L (mix q P) := by
  simp only [sumBits, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  exact sum_le_sum fun k _ =>
    averaged_observation q P hq one hp a (fun s y => (s - L k y,y))

private theorem totalInfo_eq (L : Fin 5 → Change (Word r)) (P : Joint r) :
    totalInfo L P = sumBits L P - 5 * jointBits P + 5 * yBits P := by
  simp only [totalInfo, sumInfo, sumBits, jointBits, yBits, sum_add_distrib,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum]
  ring

/-- Only the entropy of the observed sum is replaced by its unconditional
value. The other two entropies remain conditional on the mixing variable. -/
theorem average_info (L : Fin 5 → Change (Word r)) {F : Type} [Fintype F]
    (q : F → ℝ) (P : F → Joint r)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1) (hp : ∀ w a z, 0 ≤ P w a z) :
    (∑ w, q w * totalInfo L (P w)) ≤ sumBits L (mix q P) -
      5 * (∑ w, q w * jointBits (P w)) + 5 * (∑ w, q w * yBits (P w)) := by
  have times_five (x y : ℝ) : x * (5 * y) = 5 * (x * y) := mul_left_comm _ _ _
  simp only [totalInfo_eq, mul_add, mul_sub, times_five,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [averaged_sum L q P hq one hp]

end Noncomputability.Control
end

/- Noncomputability.CopyLaws -/
section
/-! # Entropy and marginals of two copies drawn conditionally on a sum

All identities hold even for zero-mass conditioning values. The only
normalization used is that each conditional row has sum one.
-/

namespace Noncomputability.Control
open Sharing Finset

private theorem log_product (a b : ℝ) :
    QIT.xlog2 (a*b) = a * QIT.xlog2 b + b * QIT.xlog2 a := by
  by_cases ha : a = 0
  · simp [ha, QIT.xlog2]
  by_cases hb : b = 0
  · simp [hb, QIT.xlog2]
  simp only [QIT.xlog2, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb),
    QIT.log2, Real.log_mul ha hb]
  ring

private theorem row_entropy {A : Type} [Fintype A] (a : ℝ) (f : A → ℝ)
    (hf : ∑ x, f x = 1) :
    -(∑ x, ∑ y, QIT.xlog2 (a * (f x * f y))) = -QIT.xlog2 a + 2 * (a * bits f) := by
  simp only [log_product, sum_add_distrib, ← mul_sum, ← sum_mul, hf, one_mul, mul_one, bits]
  ring

variable {r : ℕ} (q : Word r → ℝ) (p : Word r → Word r → ℝ)

section Normalized
variable (one : ∀ w, ∑ x, p w x = 1)
include one

theorem sum_copies : ∑ t, copies q p t = ∑ w, q w := by
  simp only [copies, Fintype.sum_prod_type, ← mul_sum, one, mul_one]

/-- The conditioning value is paid for once, and the conditional entropy twice. -/
theorem bits_copies : bits (copies q p) = bits q + 2 * ∑ w, q w * bits (p w) := by
  rw [bits, Fintype.sum_prod_type, ← sum_neg_distrib]
  simp only [Fintype.sum_prod_type, copies]
  simp_rw [fun w => row_entropy (q w) (p w) (one w)]
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, bits]

private theorem first_marginal (w a : Word r) :
    (∑ x, ∑ y, if x = a then q w * (p w x * p w y) else 0) = q w * p w a := by
  rw [sum_eq_single a]
  · simp [← mul_sum, one]
  · intro x _ hx
    simp [hx]
  · simp

private theorem second_marginal (w a : Word r) :
    (∑ x, ∑ y, if y = a then q w * (p w x * p w y) else 0) = q w * p w a := by
  rw [sum_comm]
  refine Eq.trans ?_ (first_marginal q p one w a)
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm (p w x) (p w y)]

omit one in
private theorem z_eq (w x z : Word r) : w - x = z ↔ x = w - z :=
  ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩

theorem crossA_x : law (copies q p) (fun t => (crossA t).1) = xLaw q p := by
  funext x
  simp only [law, Fintype.sum_prod_type, copies, crossA, xLaw]
  exact sum_congr rfl fun w _ => first_marginal q p one w x

theorem crossA_z : law (copies q p) (fun t => (crossA t).2) = zLaw q p := by
  funext z
  simp only [law, Fintype.sum_prod_type, copies, crossA, zLaw, z_eq]
  exact sum_congr rfl fun w _ => second_marginal q p one w (w - z)

theorem crossB_x : law (copies q p) (fun t => (crossB t).1) = xLaw q p := by
  funext x
  simp only [law, Fintype.sum_prod_type, copies, crossB, xLaw]
  exact sum_congr rfl fun w _ => second_marginal q p one w x

theorem crossB_z : law (copies q p) (fun t => (crossB t).2) = zLaw q p := by
  funext z
  simp only [law, Fintype.sum_prod_type, copies, crossB, zLaw, z_eq]
  exact sum_congr rfl fun w _ => first_marginal q p one w (w - z)

end Normalized

private theorem shared_eq (w x y s : Word r) :
    x + (w - y) = s ↔ y = (s - w) - x := by
  have neg : -y = y := funext fun i => (by decide : ∀ u : ZMod 2, -u = u) (y i)
  rw [sub_eq_add_neg w y, neg, ← add_assoc, add_comm x w, add_comm (w+x) y,
    ← eq_sub_iff_add_eq, sub_add_eq_sub_sub]

/-- The crossed sum is a translate of a sum of two independent draws
from the same conditional distribution. -/
theorem shared_law :
    law (copies q p) sharedSum = fun s => ∑ w, q w * selfSum (p w) (s - w) := by
  funext s
  simp only [law, Fintype.sum_prod_type, copies, sharedSum, shared_eq, selfSum, mul_sum]
  exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by simp

end Noncomputability.Control
end

/- Noncomputability.ConditionalCopies -/
section
/-! # Entropic doubling after conditioning on the sum

Draw W, then two independent Xᵢ given W. The pairs (X₁,Z₂) and
(X₂,Z₁) together recover the full draw. Each pair determines the same
sum. We bound the entropy of this sum by their mutual information.
-/
namespace Noncomputability.Control
open Sharing Finset

section
variable {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

omit [Fintype B] in
private theorem law_comp (p : T → ℝ) (f : T → A) (g : A → B) :
    law (law p f) g = law p (fun t => g (f t)) := by
  funext y
  unfold law
  have split (a : A) : (if g a = y then ∑ t, if f t = a then p t else 0 else 0) =
      ∑ t, if f t = a then (if g a = y then p t else 0) else 0 := by
    by_cases h : g a = y <;> simp [h]
  simp_rw [split]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp

private theorem pair_bound (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (f : T → A × B) :
    bits (law p f) ≤ bits (law p (fun t => (f t).1)) + bits (law p (fun t => (f t).2)) := by
  have mass : ∑ v, law p f v = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  rw [← law_comp p f Prod.fst, ← law_comp p f Prod.snd]
  exact bits_subadditive _ (fun _ => sum_nonneg fun t _ => by split <;> simp [hp]) mass
end

variable {r : ℕ}

private theorem recover :
    Function.Injective (fun t : Trial r => (crossA t, crossB t)) := by
  rintro ⟨w,x,y⟩ ⟨w',x',y'⟩ h
  simp only [crossA, crossB, Prod.mk.injEq] at h
  obtain ⟨⟨rfl,hw⟩,rfl,_⟩ := h
  rw [sub_left_inj.mp hw]

theorem conditional_growth (q : Word r → ℝ) (p : Word r → Word r → ℝ)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1)
    (hp : ∀ w x, 0 ≤ p w x) (norm : ∀ w, ∑ x, p w x = 1) :
    ∑ w, q w * growth (p w) ≤
      2 * (bits (xLaw q p) + bits (zLaw q p)) - bits q - 3 * ∑ w, q w * bits (p w) := by
  have pos (t) : 0 ≤ copies q p t :=
    mul_nonneg (hq _) (mul_nonneg (hp _ _) (hp _ _))
  have mass : ∑ t, copies q p t = 1 := (sum_copies q p norm).trans one
  have A := pair_bound _ pos mass crossA
  have B := pair_bound _ pos mass crossB
  rw [crossA_x q p norm, crossA_z q p norm] at A
  rw [crossB_x q p norm, crossB_z q p norm] at B
  have shared := shared_info _ pos mass crossA crossB sharedSum
    (fun z => z.1 + z.2) (fun z => z.1 + z.2) (fun _ => rfl)
    (fun t => by simp only [crossB, sharedSum, ZModModule.sub_eq_add]; abel) recover
  rw [shared_law, bits_copies q p norm] at shared
  simp only [growth, mul_sub, sum_sub_distrib]
  linarith only [sum_mixture q p hq one hp, shared, A, B]

end Noncomputability.Control
end

/- Noncomputability.PortEstimate -/
section
/-!
# A linear inequality at one port

The coefficients on the individual observations are positive. After
conditioning on all earlier outcomes we can therefore bound each term
by conditioning only on its own past. The joint entropy keeps the full
past, so it sums exactly by the chain rule.
-/
namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)
    (q : Word r → ℝ) (p : Word r → Word r → ℝ)
    (hq : ∀ w, 0 ≤ q w) (one : ∑ w, q w = 1)
    (hp : ∀ w x, 0 ≤ p w x) (norm : ∀ w, ∑ x, p w x = 1)
    (ρ : Word r → QIT.State (Word r)) (P : Word r → Joint r)
    (joint : ∀ w, Compatible (p w) (ρ w) (P w))

include first expand hq one hp norm joint in
theorem port_of_subspaces
    (subspaces : ∀ w, ∃ U : Submodule (ZMod 2) (Word r),
      2 * quotientH U (p w) + Module.finrank (ZMod 2) U - bits (p w) ≤ 10 * growth (p w)) :
    3 * (r : ℝ) + 2077 * (bits q + ∑ w, q w * jointBits (P w)) ≤
      1340 * (bits (xLaw q p) + bits (zLaw q p)) + 1407 * bits q +
      2067 * yBits (mix q P) + 16 * sumBits L (mix q P) := by
  have step (w) :
      q w * (3 * (r : ℝ)) ≤ 13 * (q w * bits (p w)) - 10 * (q w * yBits (P w)) +
        670 * (q w * growth (p w)) + 16 * (q w * totalInfo L (P w)) := by
    obtain ⟨U, bound⟩ := subspaces w
    have h := deficit_of_subspace L first expand (p w) (hp w) (norm w) (ρ w) (P w)
      (joint w) U bound
    exact (mul_le_mul_of_nonneg_left h (hq w)).trans_eq (by ring)
  have sumstep := sum_le_sum (s := univ) fun w _ => step w
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, one, one_mul] at sumstep
  have chain := sum_le_sum (s := univ) fun w _ => mul_le_mul_of_nonneg_left
    (joint_bits_le (p w) (norm w) (ρ w) (P w) (joint w)) (hq w)
  simp only [mul_add, sum_add_distrib] at chain
  have pos := fun w => (joint w).nonneg
  have info := average_info L q P hq one pos
  have y := averaged_y q P hq one pos
  have double := conditional_growth q p hq one hp norm
  linarith only [sumstep, chain, info, y, double]

end Noncomputability.Control
end

/- Noncomputability.PortRigidity -/
section
/-! # Port rigidity without a subspace hypothesis -/
namespace Noncomputability.Control
open Sharing RandomPair Finset

variable {r : ℕ} (L : Fin 5 → Change (Word r))
    (first : L 0 = LinearEquiv.refl _ _) (expand : Expander.Expands L)

include first expand in
theorem port_rigidity (v : Port r) :
    3 * (r : ℝ) + 2077 * (bits v.q + ∑ w, v.q w * jointBits (v.P w)) ≤
      1340 * (bits (xLaw v.q v.p) + bits (zLaw v.q v.p)) + 1407 * bits v.q +
      2067 * yBits (mix v.q v.P) + 16 * sumBits L (mix v.q v.P) := by
  exact port_of_subspaces L first expand v.q v.p v.hq v.one v.hp v.norm v.ρ v.P v.joint
    (fun w => marton (v.p w) (v.hp w) (v.norm w))

include first expand in
theorem port_score (v : Port r) :
    2 * (3 * (r : ℝ)) ≤ ∑ a, portScore L (recordLaw v.q v.P a) := by
  have h := port_rigidity L first expand v
  simp only [portScore, Fintype.sum_bool, record_x, record_y, record_z, record_w, record_sum,
    record_bits, sumBits, yBits, jointBits, ← mul_div_assoc, ← sum_div, mul_add,
    sum_add_distrib] at h ⊢
  linarith only [h]

end Noncomputability.Control
end

/- Noncomputability.ArrayLaw -/
section
/-! # Separating the newest observation from an array

Position zero is the newest entry. The previous entries form the tail.
After a coordinatewise observation, each observed tail receives the sum
of the contributions from all underlying tails in its fiber.
-/

namespace Noncomputability.Control
open Finset

variable {n : ℕ} {A B : Type} [Fintype A]

theorem bits_cons (P : (Fin (n+1) → A) → ℝ) :
    bits P = bits (fun z : A × (Fin n → A) => P (Fin.cons z.1 z.2)) := by
  exact congrArg Neg.neg ((Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
    (fun t => QIT.xlog2 (P t))).symm

variable (p : (Fin n → A) → ℝ) (v : (Fin n → A) → A → ℝ)
  (P : (Fin (n+1) → A) → ℝ) (step : ∀ t c, P (Fin.cons c t) = p t * v t c)
include step

theorem array_bits :
    bits P = bits (fun z : A × (Fin n → A) => p z.2 * v z.2 z.1) := by
  rw [bits_cons P]
  simp only [step]

variable [DecidableEq B] (f : A → B)

/-- For a specified observed head and tail, first sum over the
possible newest entries and then over the possible histories. -/
theorem array_law_cons (b : B) (u : Fin n → B) :
    law P (fun t i => f (t i)) (Fin.cons b u) =
      ∑ t : Fin n → A, if (fun i => f (t i)) = u then p t * law (v t) f b else 0 := by
  let h (t : Fin (n+1) → A) :=
    if (fun i => f (t i)) = Fin.cons b u then P t else 0
  have map (c : A) (t : Fin n → A) :
      (fun i => f ((Fin.cons c t : Fin (n+1) → A) i)) =
        Fin.cons (f c) (fun i => f (t i)) := Fin.comp_cons f c t
  change (∑ t, h t) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp h, Fintype.sum_prod_type, sum_comm]
  change (∑ t : Fin n → A, ∑ c : A, h (Fin.cons c t)) = _
  simp only [h, map, Fin.cons_inj, step]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : (fun i => f (t i)) = u <;> simp [ht, law, mul_sum, mul_ite]

theorem array_law [Fintype B] :
    bits (law P (fun t i => f (t i))) =
      bits (fun z : B × (Fin n → B) =>
        ∑ t : Fin n → A, if (fun i => f (t i)) = z.2 then p t * law (v t) f z.1 else 0) := by
  rw [bits_cons]
  simp only [array_law_cons p v P step f]

end Noncomputability.Control
end

/- Noncomputability.Prefix -/
section
/-!
# Entropy increments after compressing the past

At a port with full past t, sample a symbol with law v t. The increase in
joint entropy is the mean conditional entropy. Replacing the full past
by any deterministic observation can only increase this increment.
-/

namespace Noncomputability.Control
open Finset

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]

private theorem split_product (x y : ℝ) :
    QIT.xlog2 (x*y) = y * QIT.xlog2 x + x * QIT.xlog2 y := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2]
  by_cases hy : y = 0
  · simp [hy, QIT.xlog2]
  simp only [QIT.xlog2, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
    QIT.log2, Real.log_mul hx hy]
  ring

/-- Chain rule with the most recent observation first. -/
theorem prefix_eq (p : A → ℝ) (v : A → C → ℝ) (norm : ∀ t, ∑ a, v t a = 1) :
    bits (fun z : C × A => p z.2 * v z.2 z.1) = bits p + ∑ t, p t * bits (v t) := by
  rw [bits, Fintype.sum_prod_type, sum_comm]
  simp only [split_product, sum_add_distrib, ← sum_mul, ← mul_sum, norm, one_mul, bits,
    mul_neg, sum_neg_distrib, neg_add]

private theorem past_law {D : Type} [DecidableEq D] (p : A → ℝ) (v : A → C → ℝ)
    (norm : ∀ t, ∑ a, v t a = 1) (g : A → D) :
    law (fun z : C × A => p z.2 * v z.2 z.1) (fun z => g z.2) = law p g := by
  funext y
  rw [law, law, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : g t = y <;> simp [h, ← mul_sum, norm]

/-- The compressed past is shared by the full past and the compressed observation. -/
theorem prefix_le (p : A → ℝ) (hp : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (v : A → C → ℝ) (hv : ∀ t a, 0 ≤ v t a) (norm : ∀ t, ∑ a, v t a = 1)
    (f : A → B) :
    bits (law p f) + ∑ t, p t * bits (v t) ≤
      bits (fun z : C × B => ∑ t, if f t = z.2 then p t * v t z.1 else 0) := by
  classical
  let q (z : C × A) := p z.2 * v z.2 z.1
  let g (z : C × A) := (z.1, f z.2)
  have q1 : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [q, ← mul_sum, norm, mul_one, one]
  have full : law q Prod.snd = p := by
    refine (past_law p v norm id).trans ?_
    funext t
    rw [law, sum_eq_single t]
    · exact if_pos rfl
    · exact fun x _ h => if_neg h
    · exact fun h => (h (mem_univ _)).elim
  have comp : law q g = (fun z : C × B => ∑ t, if f t = z.2 then p t * v t z.1 else 0) := by
    funext z
    rcases z with ⟨x,y⟩
    rw [law, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : f t = y <;> simp [q,g,h]
  have inj : Function.Injective (fun z : C × A => (z.2, g z)) := by
    intro z z' h
    exact Prod.ext (congrArg (fun u : A × C × B => u.2.1) h) (congrArg Prod.fst h)
  have h := shared_info q (fun z => mul_nonneg (hp _) (hv _ _)) q1
    Prod.snd g (fun z => f z.2) f Prod.snd (fun _ => rfl) (fun _ => rfl) inj
  rw [full, comp, show law q (fun z => f z.2) = _ from past_law p v norm f,
    show bits q = _ from prefix_eq p v norm] at h
  linarith only [h]

end Noncomputability.Control
end


