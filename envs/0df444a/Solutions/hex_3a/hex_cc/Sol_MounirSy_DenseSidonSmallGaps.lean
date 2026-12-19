-- Prove2me | solution 1 for MounirSy.DenseSidonSmallGaps
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T15:26:44.615995+00:00
-- url     : https://prove2.me/submissions/738b362c-d9bb-4d7d-a950-7dfe597b7826

/-
Dense Sidon sets with small maximum gap
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

A counterexample to Carter, O'Bryant and Tao, arXiv:2610.36207v2,
Conjecture 7.4, at gamma = 1 and b = 0. Begin with ShortGaps.Ruler,
Small, prime_orders, small_gaps and no_gap_constant in Part VIII.
Part I proves the uniform point count required in Part II.
The proof uses Ruzsa's construction and Stepanov's method.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000

/-! # I. Plane curves, interpolation and the point estimate -/
open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

/-- The two coordinates are indexed by false and true, respectively. -/
abbrev Plane (K : Type*) [CommSemiring K] := MvPolynomial Bool K

def sub2 {R : Type*} [CommRing R] (f : K →+* R) (x y : R) : Plane K →+* R :=
  eval₂Hom f (fun i : Bool => if i then y else x)

lemma sub_comp {R S : Type*} [CommRing R] [CommRing S] (f : K →+* R)
    (x y : R) (g : R →+* S) (P : Plane K) :
    g (sub2 f x y P) = sub2 (g.comp f) (g x) (g y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [sub2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, hp] <;> simp [sub2]

lemma plane_line (P : Plane K) (x y : Polynomial K)
    (hx : x.natDegree ≤ 1) (hy : y.natDegree ≤ 1) :
    (sub2 PC x y P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [sub2, eval₂Hom_monomial, Finsupp.prod]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hi))
  intro j _
  rw [Polynomial.natDegree_pow]
  cases j <;> simp <;> nlinarith

lemma ord_special {R : Type*} [CommRing R] [IsDomain R] (P Q : Polynomial R)
    (f : R →+* K) (n : ℕ) (hw : PX ^ n ∣ P * Q)
    (h0 : (P * Q).map f ≠ 0) (h1 : ((P * Q).map f).natTrailingDegree = n) :
    (P.map f).natTrailingDegree = P.natTrailingDegree := by
  have aux (A : Polynomial R) (h : A.map f ≠ 0) :
      A.natTrailingDegree ≤ (A.map f).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree h
    intro i hi
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi, map_zero]
  have hPQ : P * Q ≠ 0 := fun e => h0 (by simp [e])
  have hn := Polynomial.le_natTrailingDegree hPQ (Polynomial.X_pow_dvd_iff.mp hw)
  rw [Polynomial.map_mul] at h0 h1
  rw [Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul hPQ)
    (right_ne_zero_of_mul hPQ)] at hn
  rw [Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul h0)
    (right_ne_zero_of_mul h0)] at h1
  have := aux P (left_ne_zero_of_mul h0)
  have := aux Q (right_ne_zero_of_mul h0)
  omega

lemma ord_expand (P : Polynomial K) {e : ℕ} (he : 0 < e)
    (h : Polynomial.expand K e P ≠ 0) :
    e ∣ (Polynomial.expand K e P).natTrailingDegree := by
  by_contra hd
  have hn := Polynomial.coeff_natTrailingDegree_ne_zero.mpr h
  rw [Polynomial.coeff_expand he, if_neg hd] at hn
  contradiction

def curve (s t : K) (a b c d : ℕ) : Plane K :=
  C s * X false ^ a * (1 - X false) ^ b - C t * X true ^ c * (1 - X true) ^ d

def weight (K : Type*) [Field K] (a c : ℕ) :
    Plane K →+* Polynomial (Polynomial K) :=
  sub2 (Polynomial.C.comp Polynomial.C) (PC PX * PX ^ c) (PC (1 - PX) * PX ^ a)

lemma weight_right (P : Plane K) (a c : ℕ) :
    (weight K a c P).map (Polynomial.evalRingHom 1) =
      Polynomial.expand K c (sub2 PC PX 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [weight, sub2]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, Polynomial.map_mul, hp] <;> simp [weight, sub2]

lemma weight_left (P : Plane K) (a c : ℕ) :
    (weight K a c P).map (Polynomial.evalRingHom 0) =
      Polynomial.expand K a (sub2 PC 0 PX P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [weight, sub2]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, Polynomial.map_mul, hp] <;> simp [weight, sub2]

end ShortGaps
end

open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

lemma ord_axis {s : K} (hs : s ≠ 0) {a c : ℕ} (hc : c > 0) (b : ℕ) :
    (PC s * (PX ^ c) ^ a * (1 - PX ^ c) ^ b : Polynomial K) ≠ 0 ∧
    (PC s * (PX ^ c) ^ a * (1 - PX ^ c) ^ b : Polynomial K).natTrailingDegree = a*c := by
  have h : ((1 - PX ^ c) ^ b : Polynomial K).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [hc.ne']
  have h' : ((1 - PX ^ c) ^ b : Polynomial K) ≠ 0 := by
    intro he; rw [he] at h; simp at h
  rw [← pow_mul]
  have h1 : PC s * PX ^ (c*a) ≠ 0 := by simp [hs]
  refine ⟨mul_ne_zero h1 h', ?_⟩
  rw [Polynomial.natTrailingDegree_mul h1 h',
    Polynomial.natTrailingDegree_mul (by simp [hs]) (by simp),
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h),
    Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X_pow]
  simp [mul_comm]

lemma weight_curve (s t : K) (a b c d : ℕ) :
    PX ^ (a*c) ∣ weight K a c (curve s t a b c d) := by
  simp [curve, weight, sub2, mul_pow, ← pow_mul, mul_comm c a]
  apply dvd_sub <;> apply dvd_mul_of_dvd_left <;> apply dvd_mul_of_dvd_right <;>
    exact dvd_mul_left _ _

lemma nonvanish_origin {s t : K} {a b c d : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : 0 < a) (hc : 0 < c)
    (hac : Nat.Coprime a c)
    {P Q : Plane K} (hpq : curve s t a b c d = P * Q) (hP : P.totalDegree < a) :
    sub2 (RingHom.id K) 0 0 P ≠ 0 := by
  have hr : (weight K a c (P*Q)).map (Polynomial.evalRingHom 1) ≠ 0 ∧
      ((weight K a c (P*Q)).map (Polynomial.evalRingHom 1)).natTrailingDegree = a*c := by
    rw [← hpq, weight_right]
    simpa [curve, sub2, hc.ne'] using (ord_axis (a:=a) hs hc b)
  have hl : (weight K a c (P*Q)).map (Polynomial.evalRingHom 0) ≠ 0 ∧
      ((weight K a c (P*Q)).map (Polynomial.evalRingHom 0)).natTrailingDegree = a*c := by
    rw [← hpq, weight_left]
    simpa [curve, sub2, ha.ne', mul_comm c a] using (ord_axis (a:=c) (neg_ne_zero.mpr ht) ha d)
  have hw := weight_curve s t a b c d
  rw [hpq, map_mul] at hw
  rw [map_mul] at hr hl
  have hr' := ord_special _ _ _ _ hw hr.1 hr.2
  have hl' := ord_special _ _ _ _ hw hl.1 hl.2
  rw [Polynomial.map_mul, weight_right] at hr
  rw [Polynomial.map_mul, weight_left] at hl
  rw [weight_right] at hr'
  rw [weight_left] at hl'
  have e := hr'.trans hl'.symm
  have hv := left_ne_zero_of_mul hr.1
  have hc' := ord_expand _ hc hv
  have ha' := ord_expand _ ha (left_ne_zero_of_mul hl.1)
  rw [← e] at ha'
  have hb := Polynomial.natTrailingDegree_le_natDegree (Polynomial.expand K c (sub2 PC PX 0 P))
  rw [Polynomial.natDegree_expand] at hb
  have hlt := hb.trans_lt (Nat.mul_lt_mul_of_pos_right
    ((plane_line P PX 0 (by simp) (by simp)).trans_lt hP) hc)
  have hz := (Nat.eq_zero_of_dvd_of_lt (hac.mul_dvd_of_dvd_of_dvd ha' hc') hlt)
  have hn := (Polynomial.natTrailingDegree_eq_zero.mp hz).resolve_left hv
  rw [Polynomial.coeff_expand hc, if_pos (dvd_zero _), Nat.zero_div] at hn
  have hk : (Polynomial.evalRingHom (0 : K)).comp PC = RingHom.id K := by ext; simp
  rw [Polynomial.coeff_zero_eq_eval_zero] at hn
  change (Polynomial.evalRingHom (0 : K)) (sub2 PC PX 0 P) ≠ 0 at hn
  rw [sub_comp, hk] at hn
  simpa using hn

end ShortGaps
end

open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

lemma plane_affine (P : Plane K) (x y : Plane K)
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) :
    (sub2 C x y P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [sub2, eval₂Hom_monomial, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hi))
  intro j _
  apply (totalDegree_pow _ _).trans
  cases j <;> simp <;> nlinarith

lemma nonvanish_one {s t : K} {a b c d : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : 0 < a) (hd : 0 < d)
    (had : Nat.Coprime a d)
    {P Q : Plane K} (hpq : curve s t a b c d = P * Q) (hP : P.totalDegree < a) :
    sub2 (RingHom.id K) 0 1 P ≠ 0 := by
  let l := sub2 (C : K →+* Plane K) (X false) (1 - X true)
  have h : curve s t a b d c = l P * l Q := by
    rw [← map_mul, ← hpq]
    simp [l, sub2, curve]
    ring
  have de : (l P).totalDegree < a := (plane_affine P _ _ (by simp)
    ((totalDegree_sub _ _).trans (by simp))).trans_lt hP
  have hr := nonvanish_origin hs ht ha hd had h de
  have hf : (sub2 (RingHom.id K) 0 0).comp (C : K →+* Plane K) = RingHom.id K := by
    ext; simp [sub2]
  unfold l at hr
  rw [sub_comp, hf] at hr
  simpa [sub2] using hr

lemma half_curve (s : K) (i : Bool) (a b : ℕ) :
    (C s * X i ^ a * (1 - X i) ^ b).totalDegree ≤ a+b := by
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · exact (totalDegree_mul ..).trans (by simp)
  · apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left b ((totalDegree_sub ..).trans (show _ ≤ 1 by simp))).trans_eq (mul_one b)

lemma curve_degree {s t : K} {a b c d : ℕ} (ht : t ≠ 0) (ha : 0 < a)
    (he : a+b = c+d) :
    (sub2 PC 0 PX (curve s t a b c d)).natDegree = a+b ∧
    (curve s t a b c d).totalDegree = a+b := by
  have h : (sub2 PC 0 PX (curve s t a b c d)).natDegree = a+b := by
    have hd : (1 - PX : Polynomial K).natDegree = 1 := by
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp)]; simp
    have hn : (1 - PX : Polynomial K) ≠ 0 := by intro h; simp [h] at hd
    simp [curve, sub2, ha.ne', Polynomial.natDegree_mul, ht, hn, hd, he]
  refine ⟨h, le_antisymm ?_ (h ▸ plane_line (curve s t a b c d) 0 PX (by simp) (by simp))⟩
  exact (totalDegree_sub ..).trans (max_le (half_curve ..) ((half_curve ..).trans_eq he.symm))

lemma small_unit {s t : K} {a b c d : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hac : Nat.Coprime a c) (had : Nat.Coprime a d) (he : a+b = c+d)
    {P Q : Plane K} (hpq : curve s t a b c d = P * Q) (hP : P.totalDegree < a) :
    IsUnit P := by
  obtain ⟨hv, hw⟩ := curve_degree (s:=s) ht ha he
  let f := sub2 (PC : K →+* Polynomial K) 0 PX
  change (f _).natDegree = _ at hv
  rw [hpq, map_mul] at hv
  have hn : f P * f Q ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hv; omega
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have hp' : P ≠ 0 := by intro h; simp [h] at hp
  have hq' : Q ≠ 0 := by intro h; simp [h] at hq
  rw [hpq, totalDegree_mul_of_isDomain hp' hq'] at hw
  rw [Polynomial.natDegree_mul hp hq] at hv
  have hlin (R : Plane K) : (f R).natDegree ≤ R.totalDegree :=
    plane_line R 0 PX (by simp) (by simp)
  by_cases h : P.totalDegree = 0
  · have hu := totalDegree_eq_zero_iff_eq_C.mp h
    have hu' : coeff 0 P ≠ 0 := by intro e; rw [e, map_zero] at hu; contradiction
    exact isUnit_iff_totalDegree_of_isReduced.mpr ⟨hu'.isUnit,h⟩
  have hd' : (f P).degree ≠ 0 := by
    intro hz
    have heq := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hz)
    have := hlin Q
    omega
  have hsp : (f P * f Q).Splits := by
    rw [← map_mul, ← hpq]
    have ho : (1 - PX : Polynomial K).Splits :=
      .of_natDegree_le_one (Polynomial.natDegree_sub_le .. |>.trans (by simp))
    simpa [f, curve, sub2, ha.ne'] using
      (((Polynomial.Splits.C_mul_X_pow (-t) c).mul (ho.pow d)))
  obtain ⟨r,hr⟩ := (hsp.of_dvd hn (dvd_mul_right _ _)).exists_eval_eq_zero hd'
  have hroot : Polynomial.eval r (f (curve s t a b c d)) = 0 := by
    rw [hpq, map_mul, Polynomial.eval_mul, hr, zero_mul]
  have hr' : sub2 (RingHom.id K) 0 r P = 0 := by
    have hk : (Polynomial.evalRingHom r).comp PC = RingHom.id K := by ext; simp
    change (Polynomial.evalRingHom r) (sub2 PC 0 PX P) = 0 at hr
    rw [sub_comp,hk] at hr
    simpa using hr
  by_cases h0 : r = 0
  · subst r; exact (nonvanish_origin hs ht ha hc hac hpq hP hr').elim
  by_cases h1 : 1 - r = 0
  · rw [← sub_eq_zero.mp h1] at hr'
    exact (nonvanish_one hs ht ha hd had hpq hP hr').elim
  simp [f, curve, sub2, ha.ne', ht, h0, h1] at hroot

theorem curve_irreducible {s t : K} {a b c d : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hb : b < a) (hc : 0 < c) (hd : 0 < d)
    (hac : Nat.Coprime a c) (had : Nat.Coprime a d) (he : a+b = c+d) :
    Irreducible (curve s t a b c d) := by
  have ha : 0 < a := by omega
  have hv := (curve_degree (s:=s) ht ha he).2
  have hn : curve s t a b c d ≠ 0 := by intro e; simp [e] at hv; omega
  constructor
  · intro h
    have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  intro P Q e
  rw [e] at hn hv
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hv
  by_cases h : P.totalDegree < a
  · exact Or.inl (small_unit hs ht ha hc hd hac had he e h)
  · exact Or.inr (small_unit hs ht ha hc hd hac had he (e.trans (mul_comm _ _)) (by omega))

end ShortGaps
end

open Module
open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

abbrev Rel (F : Plane K) : Ideal (Plane K) := Ideal.span {F}
abbrev Coord (F : Plane K) := Plane K ⧸ Rel F
def pr (F : Plane K) : Plane K →ₐ[K] Coord F := Ideal.Quotient.mkₐ K (Rel F)

lemma pr_zero (F P : Plane K) : pr F P = 0 ↔ F ∣ P := by
  rw [pr, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Rel, Ideal.mem_span_singleton]

def sect (F : Plane K) (n : ℕ) : Submodule K (Coord F) :=
  (restrictTotalDegree Bool K n).map (pr F).toLinearMap

instance sect_finite (F : Plane K) (n : ℕ) : Module.Finite K (sect F n) :=
  Module.Finite.map _ _

lemma in_sect {F : Plane K} {n : ℕ} {x : Coord F} :
    x ∈ sect F n ↔ ∃ P : Plane K, P.totalDegree ≤ n ∧ pr F P = x := by
  simp only [sect, Submodule.mem_map, mem_restrictTotalDegree, AlgHom.toLinearMap_apply]

lemma sect_mono (F : Plane K) {i j : ℕ} (h : i ≤ j) : sect F i ≤ sect F j := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := in_sect.mp hx
  exact in_sect.mpr ⟨P,hP.trans h,rfl⟩

lemma sect_mul {F : Plane K} {x y : Coord F} {i j : ℕ}
    (hx : x ∈ sect F i) (hy : y ∈ sect F j) : x*y ∈ sect F (i+j) := by
  obtain ⟨P, hP, rfl⟩ := in_sect.mp hx
  obtain ⟨Q, hQ, rfl⟩ := in_sect.mp hy
  exact in_sect.mpr ⟨P*Q, (totalDegree_mul ..).trans (Nat.add_le_add hP hQ), map_mul ..⟩

lemma sect_pow {F : Plane K} {x : Coord F} {i : ℕ}
    (hx : x ∈ sect F i) (p : ℕ) : x^p ∈ sect F (p*i) := by
  obtain ⟨P,hP,rfl⟩ := in_sect.mp hx
  exact in_sect.mpr ⟨P^p, (totalDegree_pow ..).trans (Nat.mul_le_mul_left p hP), map_pow ..⟩

lemma deg_count (K : Type*) [Field K] (n : ℕ) :
    2 * finrank K (restrictTotalDegree Bool K n) = (n+1)*(n+2) := by
  let S : Set (Bool →₀ ℕ) := {f | f.sum (fun _ e => e) ≤ n}
  have hh (f : Bool →₀ ℕ) : f ∈ S ↔ f true + f false ≤ n := by
    change (f.sum fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (by intros; rfl), Fintype.sum_bool]
  let l : S ≃ Σ i : Fin (n+1), Fin (i.val+1) := {
    toFun := fun f => ⟨⟨f.val true + f.val false, Nat.lt_succ_of_le ((hh _).mp f.property)⟩,
      ⟨f.val true, by dsimp; omega⟩⟩
    invFun := fun ⟨i,j⟩ =>
      ⟨Finsupp.equivFunOnFinite.symm (fun t : Bool => if t then j.val else i.val - j.val),
        by rw [hh]; simp; omega⟩
    left_inv := by intro f; ext t; cases t <;> simp
    right_inv := by
      rintro ⟨i,j⟩
      apply Sigma.ext
      · apply Fin.ext; simp; omega
      · refine (Fin.heq_ext_iff ?_).mpr ?_ <;> simp
        omega }
  change 2 * finrank K (restrictSupport K S) = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport K S), Nat.card_congr l, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (n+1)]
  have h := Finset.sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at h
  nlinarith

lemma sect_dim (F : Plane K) (hn : F ≠ 0) (n : ℕ) :
    2 * finrank K (sect F (F.totalDegree + n)) =
      F.totalDegree * (F.totalDegree + 2*n + 3) := by
  let V := restrictTotalDegree Bool K n
  let W := restrictTotalDegree Bool K (F.totalDegree + n)
  let f := (pr F).toLinearMap.domRestrict W
  let g : V →ₗ[K] W := {
    toFun x := ⟨F*x.val, (mem_restrictTotalDegree ..).mpr <| (totalDegree_mul ..).trans
      (Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp x.property) _)⟩
    map_add' := by intros; ext1; exact mul_add ..
    map_smul' := by intros; ext1; exact mul_smul_comm .. }
  have inj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val h))
  have e : LinearMap.ker f = LinearMap.range g := by
    ext x
    rw [LinearMap.mem_ker]
    change pr F x.val = 0 ↔ _
    rw [pr_zero]
    constructor
    · rintro ⟨y,hy⟩
      have hd : y.totalDegree ≤ n := by
        by_cases h : y = 0
        · simp [h]
        have hz := (mem_restrictTotalDegree ..).mp x.property
        rw [hy, totalDegree_mul_of_isDomain hn h] at hz
        omega
      exact ⟨⟨y,(mem_restrictTotalDegree ..).mpr hd⟩, Subtype.ext hy.symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [e, LinearMap.finrank_range_of_inj inj] at h
  have hr : LinearMap.range f = sect F (F.totalDegree+n) := LinearMap.range_domRestrict ..
  rw [hr] at h
  dsimp [V,W] at h
  have h1 := deg_count K n
  have h2 := deg_count K (F.totalDegree+n)
  nlinarith

end ShortGaps
end


open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

lemma partial_degree (P : Plane K) (j : Bool) : (pderiv j P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ (le_totalDegree hi))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (by intros; rfl)

def tangent (F : Plane K) : Derivation K (Plane K) (Plane K) :=
  (pderiv true F) • (pderiv false) - (pderiv false F) • (pderiv true)

lemma tangent_apply (F P : Plane K) :
    tangent F P = pderiv true F * pderiv false P - pderiv false F * pderiv true P := rfl

lemma pr_surj (F : Plane K) : Function.Surjective (pr F) :=
  Ideal.Quotient.mkₐ_surjective K (Rel F)

lemma tangent_stable (F P : Plane K) (h : pr F P = 0) : pr F (tangent F P) = 0 := by
  obtain ⟨Q,rfl⟩ := (pr_zero ..).mp h
  have hf : tangent F F = 0 := by rw [tangent_apply, mul_comm, sub_self]
  have hc : pr F F = 0 := (pr_zero ..).mpr dvd_rfl
  rw [Derivation.leibniz, hf, smul_eq_mul, smul_zero, add_zero, map_mul, hc, zero_mul]

def diff (F : Plane K) : Derivation K (Coord F) (Coord F) :=
  Derivation.liftOfSurjective (pr_surj F) (d:=tangent F) (tangent_stable F)

lemma diff_pr (F P : Plane K) : diff F (pr F P) = pr F (tangent F P) :=
  Derivation.liftOfSurjective_apply (pr_surj F) (tangent_stable F) P

lemma diff_sect {F : Plane K} {n : ℕ} {x : Coord F} (hx : x ∈ sect F n) :
    diff F x ∈ sect F (F.totalDegree + n) := by
  obtain ⟨P,hP,rfl⟩ := in_sect.mp hx
  rw [diff_pr, tangent_apply]
  refine in_sect.mpr ⟨_,?_,rfl⟩
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add (partial_degree ..)
    ((partial_degree ..).trans hP))) ((totalDegree_mul ..).trans (Nat.add_le_add
    (partial_degree ..) ((partial_degree ..).trans hP)))

lemma diff_iter_sect {F : Plane K} {n : ℕ} {x : Coord F} (hx : x ∈ sect F n) (i : ℕ) :
    (diff F)^[i] x ∈ sect F (n + i * F.totalDegree) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    convert diff_sect ih using 2
    rw [Nat.succ_mul]; omega

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Module

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι]

def jet (D : Derivation K R R) (i : ℕ) : R →ₗ[K] R := D.toLinearMap ^ i

lemma jet_apply (D : Derivation K R R) (i : ℕ) (z : R) :
    jet D i z = D^[i] z := by simp [jet, Module.End.pow_apply]

lemma jet_zero (D : Derivation K R R) (z : R) : jet D 0 z = z := rfl

lemma jet_next (D : Derivation K R R) (i : ℕ) (z : R) :
    jet D (i+1) z = jet D i (D z) := by rw [jet_apply, jet_apply]; rfl

lemma jet_mul_zero (D : Derivation K R R) (e : R →ₐ[K] K) {x : R} (u : R) (i : ℕ)
    (hx : ∀ l ≤ i, e (jet D l x) = 0) : e (jet D i (x*u)) = 0 := by
  induction i generalizing x u with
  | zero => simpa [jet_zero, hx 0 le_rfl] using congrArg (· * e u) (hx 0 le_rfl)
  | succ i ih =>
    rw [jet_next, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u, map_add,
      map_add, ih (x:=x) (D u) (fun l h => hx l (by omega)),
      ih (x:=D x) u (fun l h => (jet_next D l x) ▸ hx (l+1) (by omega)), zero_add]

lemma jet_pow_zero (D : Derivation K R R) (e : R →ₐ[K] K) {x : R} (hx : e x = 0)
    {n i : ℕ} (hi : i < n) (u : R) : e (jet D i (x^n*u)) = 0 := by
  induction i generalizing n u with
  | zero =>
    rw [jet_zero, map_mul, map_pow, hx, zero_pow (by omega : n ≠ 0), zero_mul]
  | succ i ih =>
    rw [jet_next, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, map_add, map_add, ih (by omega)]
    rw [show u*((n:R)*(x^(n-1)*D x)) = x^(n-1)*(u*n*D x) by ring,
      ih (by omega), zero_add]

lemma jet_pow_top (D : Derivation K R R) (e : R →ₐ[K] K) {x : R}
    (hx : e x = 0) (n : ℕ) (u : R) :
    e (jet D n (x^n*u)) = (n.factorial:K) * (e (D x))^n * e u := by
  induction n generalizing u with
  | zero => simp [jet_zero]
  | succ i ih =>
    rw [jet_next, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, map_add, map_add, jet_pow_zero D e hx (by omega),
      Nat.add_sub_cancel, show u*(((i+1:ℕ):R)*(x^i*D x)) = x^i*(u*(i+1)*D x) by push_cast; ring,
      ih, Nat.factorial_succ, pow_succ]
    simp only [map_mul, map_add, map_one, map_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma separate (e : ι → R →ₐ[K] K) (he : Function.Injective e) (i : ι) :
    ∃ u : R, e i u ≠ 0 ∧ ∀ j, j ≠ i → e j u = 0 := by
  classical
  have h (j : ι) : ∃ x : R, e i x ≠ 0 ∧ (j ≠ i → e j x = 0) := by
    by_cases hj : j = i
    · exact ⟨1,by simp,fun hn => False.elim (hn hj)⟩
    have hne : ∃ x : R, e i x ≠ e j x := by
      by_contra! heq
      exact hj (he (AlgHom.ext (fun x => (heq x).symm)))
    obtain ⟨x,hx⟩ := hne
    exact ⟨x - algebraMap K R (e j x), by simp [sub_ne_zero.mpr hx],fun _ => by simp⟩
  choose u hu hv using h
  refine ⟨∏ j, u j, ?_, ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => hu j)
  intro j hj
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hv j hj)

lemma interpolate (D : Derivation K R R) (e : ι → R →ₐ[K] K) (he : Function.Injective e)
    (x : R) (hx : ∀ j, e j (D x) ≠ 0) (n : ℕ)
    (hp : ∀ k < n, (k.factorial:K) ≠ 0) (v : ι → ℕ → K) :
    ∃ u : R, ∀ j l, l < n → e j (jet D l u) = v j l := by
  classical
  induction n with
  | zero => exact ⟨0, by intros; omega⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (fun k hk => hp k (by omega))
    have aux (i : ι) : ∃ z : R, (∀ j l, l < n → e j (jet D l z) = 0) ∧
        ∀ j, e j (jet D n z) = if i=j then v j n - e j (jet D n w) else 0 := by
      obtain ⟨u,hu,hv⟩ := separate e he i
      let a := x - algebraMap K R (e i x)
      let y := a^n*u^(n+1)
      have ha : e i a = 0 := by simp [a]
      have hy (j : ι) (l : ℕ) (hl : l ≤ n) (hj : j ≠ i) :
          e j (jet D l y) = 0 := by
        rw [show y = u^(n+1)*a^n by exact mul_comm ..]
        exact jet_pow_zero D _ (hv j hj) (by omega) _
      have hn : e i (jet D n y) ≠ 0 := by
        have hd : D a = D x := by simp [a]
        rw [show y = a^n*u^(n+1) from rfl, jet_pow_top D _ ha, hd, map_pow]
        exact mul_ne_zero (mul_ne_zero (hp n (Nat.lt_succ_self n)) (pow_ne_zero _ (hx i)))
          (pow_ne_zero _ hu)
      refine ⟨((v i n - e i (jet D n w)) / e i (jet D n y)) • y, ?_, ?_⟩
      · intro j l hl
        rw [map_smul, map_smul]
        by_cases hi : j = i
        · subst j; rw [show y = a^n*u^(n+1) from rfl, jet_pow_zero D _ ha hl, smul_zero]
        rw [hy j l hl.le hi, smul_zero]
      · intro j
        rw [map_smul, map_smul, smul_eq_mul]
        by_cases hi : j = i
        · subst j; simp [hn]
        rw [hy j n le_rfl hi, mul_zero, if_neg (Ne.symm hi)]
    choose z hz hz' using aux
    refine ⟨w + ∑ i, z i, ?_⟩
    intro j l hl
    rw [map_add, map_sum, map_add, map_sum]
    have hl := Nat.lt_succ_iff.mp hl
    rcases hl.eq_or_lt with rfl | ht
    · simp [hz']
    · simp [hw j l ht, fun i => hz i j l ht]

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Module

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι]

def values (D : Derivation K R R) (e : ι → R →ₐ[K] K) (n : ℕ) :
    R →ₗ[K] ((ι × Fin n) → K) :=
  LinearMap.pi (fun i => (e i.1).toLinearMap.comp (jet D i.2.val))

omit [Fintype ι] in
lemma values_apply (D : Derivation K R R) (e : ι → R →ₐ[K] K) (n : ℕ) (z : R)
    (i : ι × Fin n) : values D e n z i = e i.1 (jet D i.2.val z) := rfl

lemma values_surj (D : Derivation K R R) (e : ι → R →ₐ[K] K) (he : Function.Injective e)
    (x : R) (hx : ∀ j, e j (D x) ≠ 0) (n : ℕ)
    (hp : ∀ k < n, (k.factorial:K) ≠ 0) : Function.Surjective (values D e n) := by
  intro v
  obtain ⟨u,hu⟩ := interpolate D e he x hx n hp
    (fun i k => if h : k < n then v (i,⟨k,h⟩) else 0)
  refine ⟨u, ?_⟩
  funext i
  rw [values_apply, hu i.1 i.2.val i.2.isLt, dif_pos i.2.isLt]

lemma bezout [Finite K] {F : Plane K} [IsDomain (Coord F)] (hf : F ≠ 0)
    (D : Derivation K (Coord F) (Coord F)) (e : ι → Coord F →ₐ[K] K)
    (he : Function.Injective e) (x : Coord F) (hx : ∀ j, e j (D x) ≠ 0) (n : ℕ)
    (hp : ∀ k < n, (k.factorial:K) ≠ 0) {y : Coord F} {d : ℕ}
    (hy : y ∈ sect F d) (hy' : y ≠ 0)
    (hz : ∀ j k, k < n → e j (jet D k y) = 0) :
    Fintype.card ι * n ≤ F.totalDegree * d := by
  classical
  let T := values D e n
  have hsur : ∀ v : (ι × Fin n) → K, ∃ P : Plane K, T (pr F P) = v := by
    intro v
    obtain ⟨z,hz⟩ := values_surj D e he x hx n hp v
    obtain ⟨P,rfl⟩ := pr_surj F z
    exact ⟨P,hz⟩
  choose P hP using hsur
  obtain ⟨u,hu⟩ := Finite.exists_le (fun v => (P v).totalDegree)
  let M := sect F (F.totalDegree + (u+d))
  let L := sect F (F.totalDegree + u)
  let f := T.domRestrict M
  have fsur : Function.Surjective f := by
    intro v
    exact ⟨⟨pr F (P v),in_sect.mpr ⟨P v,by have := hu v; omega,rfl⟩⟩,hP v⟩
  have hker (z : L) : T (y*z.val) = 0 := by
    ext i
    rw [Pi.zero_apply, values_apply]
    exact jet_mul_zero D _ _ _ (fun k hk => hz _ k (hk.trans_lt i.2.isLt))
  have hM (z : L) : y*z.val ∈ M := by
    exact sect_mono F (show d+(F.totalDegree+u) ≤ F.totalDegree+(u+d) by omega)
      (sect_mul hy z.property)
  let g : L →ₗ[K] LinearMap.ker f := {
    toFun := fun z => ⟨⟨y*z.val,hM z⟩, hker z⟩
    map_add' := by intros; ext1; ext1; exact mul_add ..
    map_smul' := by intros; ext1; ext1; exact mul_smul_comm .. }
  have hg : Function.Injective g := by
    intro i j hij
    exact Subtype.ext (mul_left_cancel₀ hy'
      (congrArg (fun w : LinearMap.ker f => w.val.val) hij))
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr fsur, finrank_top, finrank_pi, Fintype.card_prod,
    Fintype.card_fin] at h
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  have h1 := sect_dim F hf (u+d)
  have h2 := sect_dim F hf u
  unfold M L at *
  nlinarith

end ShortGaps
end

open Matrix
noncomputable section
namespace ShortGaps
open Module

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι]

lemma specialize_kernel {α : Type*} [Fintype α] [IsDomain R]
    (M : Matrix α ι R) (e : R →ₐ[K] K)
    (hi : ∀ v : ι → K, M.map e *ᵥ v = 0 → v = 0)
    (v : ι → R) (hv : M *ᵥ v = 0) : v = 0 := by
  classical
  have hk : LinearMap.ker (toLin' (M.map e)) = ⊥ := by
    apply bot_unique
    intro u hu
    exact LinearMap.mem_ker.mp hu |> hi u |> (Submodule.mem_bot _).mpr
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  apply_fun LinearMap.toMatrix' at hL
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at hL
  let A := (LinearMap.toMatrix' L).map (algebraMap K R)
  have he : (A*M).map e.toRingHom = 1 := by
    rw [Matrix.map_mul]
    have hl : A.map e.toRingHom = LinearMap.toMatrix' L := by
      ext i j
      exact e.commutes _
    rw [hl]
    exact hL
  have hd : (A*M).det ≠ 0 := by
    intro h
    have hh := e.toRingHom.map_det (A*M)
    rw [RingHom.mapMatrix_apply, he, h, map_zero, det_one] at hh
    exact zero_ne_one hh
  exact Matrix.eq_zero_of_mulVec_eq_zero hd (by rw [← mulVec_mulVec, hv, mulVec_zero])

lemma jet_smul_const (D : Derivation K R R) (u v : R) (hv : D v = 0) (n : ℕ) :
    jet D n (u*v) = jet D n u * v := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [jet_next, jet_next, Derivation.leibniz, hv, smul_zero, zero_add, smul_eq_mul,
      mul_comm v, ih]

lemma curve_independent [Finite K] {F : Plane K} [IsDomain (Coord F)] (hf : F ≠ 0)
    (e : Coord F →ₐ[K] K) (x : Coord F) (hx : e (diff F x) ≠ 0)
    (d : ℕ) (hp : ∀ k < F.totalDegree*d+1, (k.factorial:K) ≠ 0)
    (B : Basis ι K (sect F d)) (v : ι → Coord F)
    (hc : ∀ i, diff F (v i) = 0) (hv : ∑ i, (B i).val * v i = 0) :
    v = 0 := by
  classical
  let n := F.totalDegree*d+1
  let M : Matrix (Fin n) ι (Coord F) := Matrix.of (fun j i => jet (diff F) j.val (B i).val)
  apply specialize_kernel M e _ v
  · funext j
    have h := congrArg (jet (diff F) j.val) hv
    rw [map_sum, map_zero] at h
    simp_rw [fun i => jet_smul_const (diff F) (B i).val (v i) (hc i) j.val] at h
    exact h
  intro w hw
  let z := ∑ i, w i • B i
  have hz : z = 0 := by
    by_contra h
    have hne : z.val ≠ 0 := fun hh => h (Subtype.ext hh)
    have hj (j : ℕ) (hj : j < n) : e (jet (diff F) j z.val) = 0 := by
      have hh := congrFun hw ⟨j,hj⟩
      change (∑ i, e (jet (diff F) j (B i).val) * w i) = 0 at hh
      have ez : z.val = ∑ i, w i • (B i).val := by simp [z]
      rw [ez, map_sum, map_sum]
      simpa only [map_smul, smul_eq_mul, mul_comm] using hh
    have hb := bezout hf (diff F) (fun _ : Unit => e) (Function.injective_of_subsingleton _)
      x (fun _ => hx) n hp z.property hne (fun _ => hj)
    simp [n] at hb
  funext i
  have h := congrArg (fun u => B.repr u i) hz
  simpa [z, map_sum, Finsupp.sum_apply, Finsupp.single_apply] using h

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Module

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

lemma fac_nz {k : ℕ} (hk : k < p) : (k.factorial : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (fun h => (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk)
      ((ZMod.natCast_eq_zero_iff ..).mp h)) (ih (by omega))

lemma step_condition {F : Plane (ZMod p)} (d l n : ℕ)
    (hdim : n * finrank (ZMod p) (sect F (d+n*F.totalDegree+l)) <
      Fintype.card ι * finrank (ZMod p) (sect F l))
    (B : Basis ι (ZMod p) (sect F d)) :
    ∃ u : ι → sect F l, u ≠ 0 ∧ ∀ i < n,
      ∑ j, (jet (diff F) i (B j).val) * (u j).val = 0 := by
  let V := sect F (d+n*F.totalDegree+l)
  let L (i : Fin n) : (ι → sect F l) →ₗ[ZMod p] Coord F :=
    { toFun u := ∑ j, jet (diff F) i.val (B j).val * (u j).val
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul_comm] }
  have hm (i : Fin n) (u : ι → sect F l) : L i u ∈ V := by
    refine V.sum_mem fun j _ => sect_mul ?_ (u j).property
    rw [jet_apply]
    exact sect_mono F (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _)
      (diff_iter_sect (B j).property _)
  let M := LinearMap.pi fun i => (L i).codRestrict V (hm i)
  have h : finrank (ZMod p) (Fin n → V) < finrank (ZMod p) (ι → sect F l) := by
    simpa only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using hdim
  obtain ⟨u,hu,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) h)
  refine ⟨u,h0, fun i hi => ?_⟩
  exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩)

theorem step_bound {F : Plane (ZMod p)} [IsDomain (Coord F)] (hf : F ≠ 0)
    (e : ι → Coord F →ₐ[ZMod p] ZMod p) (he : Function.Injective e)
    (x : Coord F) (hx : ∀ j, e j (diff F x) ≠ 0)
    (d l n : ℕ) (hD : F.totalDegree*d < p) (hN : n ≤ p)
    (hdim : n * finrank (ZMod p) (sect F (d+n*F.totalDegree+l)) <
      finrank (ZMod p) (sect F d) * finrank (ZMod p) (sect F l)) :
    Fintype.card ι * n ≤ F.totalDegree * (d+p*l) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let i₀ := Classical.choice h
    let B := finBasis (ZMod p) (sect F d)
    obtain ⟨u,h0,hu⟩ := step_condition d l n (by simpa only [Fintype.card_fin] using hdim) B
    let y := ∑ j, (B j).val * (u j).val^p
    have hm : y ∈ sect F (d+p*l) :=
      (sect F _).sum_mem (fun j _ => sect_mul (B j).property (sect_pow (u j).property p))
    have hz (j) : diff F ((u j).val^p) = 0 := by
      rw [Derivation.leibniz_pow, nsmul_eq_mul]
      have hh : (p : Coord F) = 0 := by
        simpa only [map_natCast, map_zero] using
          congrArg (algebraMap (ZMod p) (Coord F)) (ZMod.natCast_self p)
      rw [hh, zero_mul]
    have hy : y ≠ 0 := by
      intro hc
      have hi := curve_independent hf (e i₀) x (hx i₀) d
        (fun _ hk => fac_nz (by omega)) B (fun j => (u j).val^p) hz hc
      apply h0
      funext j
      exact Subtype.ext (eq_zero_of_pow_eq_zero (congrFun hi j))
    apply bezout hf (diff F) e he x hx n (fun _ hk => fac_nz (hk.trans_le hN)) hm hy
    intro i k hk
    unfold y
    rw [map_sum, map_sum]
    have hc := congrArg (e i) (hu k hk)
    rw [map_sum, map_zero] at hc
    simp_rw [fun j => jet_smul_const (diff F) (B j).val ((u j).val^p) (hz j) k, map_mul,
      map_pow, ZMod.pow_card]
    simpa only [map_mul] using hc

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Module

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

def cost (m E : ℕ) : ℕ := m + E*(2*m + (m*E)*m + E + 2)

lemma needed_space {m E : ℕ} (hm : 0 < m) :
    m*E * (m*(cost m E + m*E*m + (m+E) + 2)) <
    m*(E*(2*m + m*E*m + E + 2)+1) * (m*(E+1)) := by
  unfold cost
  rw [show m*(E*(2*m + m*E*m + E + 2)+1) * (m*(E+1)) =
      m*E * (m*(m + E*(2*m + m*E*m + E + 2) + m*E*m + (m+E) + 2))
      + m*m*(E+1) by ring]
  exact Nat.lt_add_of_pos_right (by positivity)

lemma sect_bounds {F : Plane (ZMod p)} (hf : F ≠ 0) (n : ℕ) :
    F.totalDegree * (n+1) ≤ finrank (ZMod p) (sect F (F.totalDegree+n)) ∧
    finrank (ZMod p) (sect F (F.totalDegree+n)) ≤ F.totalDegree * (F.totalDegree+n+2) := by
  have h := sect_dim F hf n
  constructor <;> nlinarith

theorem stepanov {F : Plane (ZMod p)} [IsDomain (Coord F)] (hf : F ≠ 0)
    {m : ℕ} (hm : 0 < m) (heq : F.totalDegree = m)
    (e : ι → Coord F →ₐ[ZMod p] ZMod p) (he : Function.Injective e)
    (x : Coord F) (hx : ∀ j, e j (diff F x) ≠ 0)
    (E : ℕ) (hD : m*cost m E < p) (hN : m*E ≤ p) :
    Fintype.card ι * E ≤ cost m E + p*(m+E) := by
  subst m
  let m := F.totalDegree
  have hdim : m*E * finrank (ZMod p) (sect F (cost m E + m*E*m + (m+E))) <
      finrank (ZMod p) (sect F (cost m E)) * finrank (ZMod p) (sect F (m+E)) := by
    have hl := (sect_bounds hf (E*(2*m+m*E*m+E+2))).1
    have hr := (sect_bounds hf E).1
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul hl hr)
    have h := (sect_bounds hf (E*(2*m+m*E*m+E+2)+m*E*m+(m+E))).2
    rw [show F.totalDegree + (E*(2*m+m*E*m+E+2)+m*E*m+(m+E)) =
      cost m E + m*E*m+(m+E) by unfold cost; dsimp [m]; ring] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (needed_space hm)
  have h := step_bound hf e he x hx (cost m E) (m+E) (m*E) hD hN hdim
  apply Nat.le_of_mul_le_mul_left _ hm
  rwa [show F.totalDegree * (Fintype.card ι * E) = Fintype.card ι * (m*E) by dsimp [m]; ring]

end ShortGaps
end


open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

variable {p : ℕ} [Fact p.Prime]

def atPair (u : K × K) : Plane K →ₐ[K] K := aeval (fun i : Bool => if i then u.2 else u.1)

lemma at_curve (u : K × K) (s t : K) (a b c d : ℕ) :
    atPair u (curve s t a b c d) = s * u.1^a * (1-u.1)^b - t * u.2^c * (1-u.2)^d := by
  simp [atPair, curve]

lemma deriv_curve (u : K × K) (s t : K) (a b c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    atPair u (tangent (curve s t a b c d) (X false)) =
      -t * u.2^(c-1) * (1-u.2)^(d-1) * ((c:K) - ((c+d:ℕ):K)*u.2) := by
  simp [tangent_apply, pderiv_X, curve, atPair]
  rw [show u.2^c = u.2^(c-1) * u.2 by rw [← pow_succ, Nat.sub_add_cancel hc],
    show (1-u.2)^d = (1-u.2)^(d-1)*(1-u.2) by rw [← pow_succ, Nat.sub_add_cancel hd]]
  ring

def evPair {F : Plane K} (u : K × K) (h : atPair u F = 0) : Coord F →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Rel F) (atPair u) (by
    intro P hP
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp hP
    simp [h])

lemma ev_pr {F : Plane K} (u : K × K) (h : atPair u F = 0) (P : Plane K) :
    evPair u h (pr F P) = atPair u P := rfl

lemma count_good {F : Plane (ZMod p)} (hf : Irreducible F) {m : ℕ}
    (hm : 0 < m) (heq : F.totalDegree = m) (S : Finset (ZMod p × ZMod p))
    (hF : ∀ u ∈ S, atPair u F = 0)
    (hG : ∀ u ∈ S, atPair u (tangent F (X false)) ≠ 0)
    (E : ℕ) (hD : m*cost m E < p) (hN : m*E ≤ p) :
    S.card * E ≤ cost m E + p*(m+E) := by
  let : IsDomain (Coord F) := (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime)
  let e (i : S) := evPair i.val (hF i.val i.property)
  have he : Function.Injective e := by
    intro i j hij
    have hh (b : Bool) := DFunLike.congr_fun hij (pr F (X b))
    exact Subtype.ext (Prod.ext (by simpa [e, ev_pr, atPair] using hh false)
      (by simpa [e, ev_pr, atPair] using hh true))
  have hx (i : S) : e i (diff F (pr F (X false))) ≠ 0 := by
    rw [diff_pr]
    exact hG i.val i.property
  simpa only [Fintype.card_coe] using
    stepanov hf.ne_zero hm heq e he _ hx E hD hN

lemma count_row {s t : K} (hs : s ≠ 0) {a b c d : ℕ} (ha : 0 < a)
    (S : Finset (K × K)) (z : K)
    (hf : ∀ u ∈ S, atPair u (curve s t a b c d) = 0)
    (hz : ∀ u ∈ S, u.2 = z) :
    S.card ≤ a+b := by
  classical
  let P : Polynomial K := PC s * PX ^ a * (1-PX)^b - PC (t * z^c * (1-z)^d)
  have hd : (1 - PX : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp)]; simp
  have hn : (1 - PX : Polynomial K) ≠ 0 := by intro h; simp [h] at hd
  have dp : P.natDegree = a+b := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp [Polynomial.natDegree_mul,hs,hn,hd]
    · rw [Polynomial.natDegree_C]; simp [Polynomial.natDegree_mul,hs,hn,hd]; omega
  have h0 : P ≠ 0 := by intro e; rw [e, Polynomial.natDegree_zero] at dp; omega
  refine le_trans (b:=P.roots.toFinset.card) ?_
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans_eq dp))
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro u hu
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0]
    have h := hf u hu
    rw [at_curve, hz u hu] at h
    simpa [Polynomial.IsRoot, P] using h
  · exact fun u hu v hv he => Prod.ext he ((hz u hu).trans (hz v hv).symm)

end ShortGaps
end


open MvPolynomial
noncomputable section
namespace ShortGaps
open scoped BigOperators

local notation "PX" => Polynomial.X
local notation "PC" => Polynomial.C
variable {K : Type*} [Field K]

variable {p : ℕ} [Fact p.Prime]

/-- A point bound uniform in both nonzero coefficients. -/
theorem slice_bound {s t : ZMod p} {a b c d m : ℕ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hb : b < a) (hc : 0 < c) (hd : 0 < d)
    (hac : Nat.Coprime a c) (had : Nat.Coprime a d) (he : a+b = m) (he' : c+d = m)
    (S : Finset (ZMod p × ZMod p))
    (hS : ∀ u ∈ S, u.2 ≠ 0 ∧ 1-u.2 ≠ 0 ∧
      s*u.1^a*(1-u.1)^b = t*u.2^c*(1-u.2)^d)
    (E : ℕ) (hm : m < p) (hD : m*cost m E < p) (hN : m*E ≤ p) :
    S.card * E ≤ cost m E + p*(m+E) + m*E := by
  have ha : 0 < a := by omega
  have hp : 0 < m := by omega
  have hn : (m : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hp hm ((ZMod.natCast_eq_zero_iff ..).mp h)
  let z := (c:ZMod p)/(m:ZMod p)
  let f (u : ZMod p × ZMod p) := u.2 ≠ z
  let _ : DecidablePred f := fun u => inferInstanceAs (Decidable (u.2 ≠ z))
  let F := curve s t a b c d
  have hF : Irreducible F := curve_irreducible hs ht hb hc hd hac had (he.trans he'.symm)
  have hdeg : F.totalDegree = m :=
    (curve_degree (s:=s) ht ha (he.trans he'.symm)).2.trans he
  have hval (u) (hu : u ∈ S) : atPair u F = 0 := by
    unfold F
    rw [at_curve, (hS _ hu).2.2, sub_self]
  have hg (u) (hu : u ∈ S.filter f) : atPair u (tangent F (X false)) ≠ 0 := by
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp hu
    obtain ⟨h0,h1,_⟩ := hS u h
    unfold F
    rw [deriv_curve _ _ _ _ _ _ _ hc hd, he']
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (pow_ne_zero _ h0))
      (pow_ne_zero _ h1)) (sub_ne_zero.mpr ?_)
    intro hv
    exact hh ((eq_div_iff hn).mpr ((mul_comm ..).trans hv.symm))
  have good := count_good hF hp hdeg (S.filter f)
    (fun u h => hval u (Finset.mem_filter.mp h).1) hg E hD hN
  have bad := count_row (t:=t) (c:=c) (d:=d) (b:=b) hs ha (S.filter (fun u => ¬ f u)) z
    (fun u h => hval u (Finset.mem_filter.mp h).1)
    (fun u h => not_ne_iff.mp (Finset.mem_filter.mp h).2)
  rw [← Finset.card_filter_add_card_filter_not f, add_mul]
  exact Nat.add_le_add good (Nat.mul_le_mul_right E (bad.trans_eq he))

end ShortGaps
end

/-! # II. Ruzsa sets and weighted coincidences -/

noncomputable section
namespace ShortGaps

variable {p : ℕ} [Fact p.Prime]

abbrev period (p : ℕ) := p*(p-1)
abbrev Marks (p : ℕ) := (ZMod p)ˣ
abbrev Quad (p : ℕ) := (Marks p × Marks p) × (Marks p × Marks p)

instance perNe (p : ℕ) [hp : Fact p.Prime] : NeZero (period p) :=
  ⟨Nat.mul_ne_zero hp.out.ne_zero (by have := hp.out.one_lt; omega)⟩

lemma index_card (p : ℕ) [Fact p.Prime] : Fintype.card (Marks p) = p-1 := ZMod.card_units p

def idx (p : ℕ) [Fact p.Prime] : ZMod (p-1) ≃+ Additive (Marks p) :=
  zmodAddEquivOfGenerator (IsAddCyclic.exists_generator (α:=Additive (Marks p)) |>.choose_spec)
    (by rw [Nat.card_congr (Additive.toMul : Additive (Marks p) ≃ Marks p), Nat.card_eq_fintype_card]; exact index_card p)

def crt (p : ℕ) [h : Fact p.Prime] :
    ZMod (period p) ≃+* ZMod p × ZMod (p-1) :=
  ZMod.chineseRemainder ((Nat.coprime_self_sub_right h.out.one_le).mpr (by simp))

def mark (x : Marks p) : ZMod (period p) :=
  (crt p).symm (x.val, (idx p).symm (Additive.ofMul x))

lemma fst_mark (x : Marks p) : (crt p (mark x)).1 = x.val := by simp [mark]

lemma idx_mark (x : Marks p) : idx p (crt p (mark x)).2 = Additive.ofMul x := by simp [mark]

lemma mark_inj : Function.Injective (mark (p:=p)) := by
  intro x y h
  exact Units.val_injective (by rw [← fst_mark x, ← fst_mark y, h])

lemma mark_sum {x y z w : Marks p} {a b c d : ℕ}
    (h : (a:ZMod (period p)) * mark x + b * mark y = c * mark z + d * mark w) :
    (a:ZMod p)*x.val + b*y.val = c*z.val + d*w.val ∧
    x.val^a * y.val^b = z.val^c * w.val^d := by
  have h1 := congrArg (fun t => (crt p t).1) h
  have h2 := congrArg (fun t => idx p (crt p t).2) h
  constructor
  · simpa only [map_add,map_mul,map_natCast,Prod.fst_add,Prod.fst_mul,Prod.fst_natCast,
      fst_mark] using h1
  · simp only [map_add,map_mul,map_natCast,Prod.snd_add,Prod.snd_mul,Prod.snd_natCast] at h2
    simp only [← nsmul_eq_mul,map_nsmul,idx_mark] at h2
    have h3 := congrArg Additive.toMul h2
    simpa using congrArg Units.val h3

lemma mark_sidon {x y z w : Marks p} (hne : x ≠ y) (h : mark x - mark y = mark z - mark w) :
    x=z ∧ y=w := by
  have he : mark x + mark w = mark z + mark y := sub_eq_sub_iff_add_eq_add.mp h
  obtain ⟨h1,h2⟩ := mark_sum (a:=1) (b:=1) (c:=1) (d:=1) (x:=x) (y:=w) (z:=z) (w:=y)
    (by simpa)
  simp only [Nat.cast_one, one_mul, pow_one] at h1 h2
  have hz : (x.val-y.val)*(x.val-z.val) = 0 := by
    linear_combination x.val*h1 - h2
  have hxz := Units.val_injective (sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun heq => hne (Units.val_injective heq)))))
  subst z
  exact ⟨rfl, Units.val_injective (add_left_cancel h1).symm⟩

def relation (p : ℕ) [Fact p.Prime] (a b c d : ℕ) : Finset (Quad p) :=
  Finset.univ.filter fun q =>
    a * mark q.1.1 + b * mark q.1.2 = c * mark q.2.1 + d * mark q.2.2

def level (a b : ℕ) (q : Quad p) : ZMod p := a*q.1.1.val + b*q.1.2.val

lemma level_eq {a b c d : ℕ} {q : Quad p} (hq : q ∈ relation p a b c d) :
    level a b q = (c:ZMod p)*q.2.1.val + d*q.2.2.val ∧
    q.1.1.val^a * q.1.2.val^b = q.2.1.val^c * q.2.2.val^d :=
  mark_sum (Finset.mem_filter.mp hq).2

end ShortGaps
end


noncomputable section
namespace ShortGaps

variable {p : ℕ} [Fact p.Prime]

lemma scale_pair {a b : ℕ} {x y r : ZMod p}
    (hs : (a:ZMod p)*x+b*y=r) (hr : r ≠ 0) :
    1-((a:ZMod p)*x/r) = b*y/r ∧
    ((a:ZMod p)*x/r)^a * (1-((a:ZMod p)*x/r))^b =
      ((a:ZMod p)^a*b^b)*(x^a*y^b)/r^(a+b) := by
  have h1 : 1 - ((a:ZMod p)*x/r) = b*y/r := by
    rw [sub_eq_iff_eq_add, ← add_div, add_comm, hs, div_self hr]
  refine ⟨h1,?_⟩
  rw [h1, div_pow, div_pow, pow_add, mul_pow, mul_pow, div_mul_div_comm]; ring

lemma quad_ext {a b c d : ℕ} (hb : (b:ZMod p) ≠ 0) (hd : (d:ZMod p) ≠ 0)
    {q r : Quad p} (hq : q ∈ relation p a b c d) (hr : r ∈ relation p a b c d)
    (hs : level a b q = level a b r) (hx : q.1.1.val = r.1.1.val) (hz : q.2.1.val = r.2.1.val) :
    q = r := by
  have h2 := (level_eq hq).1.symm.trans (hs.trans (level_eq hr).1)
  unfold level at hs
  rw [hx] at hs
  rw [hz] at h2
  exact Prod.ext (Prod.ext (Units.val_injective hx)
    (Units.val_injective (mul_left_cancel₀ hb (add_left_cancel hs))))
    (Prod.ext (Units.val_injective hz)
      (Units.val_injective (mul_left_cancel₀ hd (add_left_cancel h2))))

lemma normal_bound {a b c d m : ℕ}
    (ha : (a:ZMod p) ≠ 0) (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (hd : (d:ZMod p) ≠ 0)
    (hab : b < a) (hC : 0 < c) (hD : 0 < d)
    (hac : Nat.Coprime a c) (had : Nat.Coprime a d) (he : a+b=m) (he' : c+d=m)
    (E : ℕ) (hm : m < p) (hsize : m*cost m E < p) (hN : m*E ≤ p)
    (S : Finset (Quad p)) (hS : S ⊆ relation p a b c d) (hr : ∀ q ∈ S, level a b q ≠ 0) :
    S.card * E ≤ p * (cost m E + p*(m+E) + m*E) := by
  let f (q : Quad p) := ((a:ZMod p)*q.1.1.val/level a b q, (c:ZMod p)*q.2.1.val/level a b q)
  let T := S.image f
  have hl : S.card ≤ p * T.card := by
    rw [show p*T.card = ((Finset.univ : Finset (ZMod p)) ×ˢ T).card by simp [ZMod.card]]
    apply Finset.card_le_card_of_injOn (fun q => (level a b q, f q))
    · exact fun q hq => Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ hq⟩
    intro q hq r hr' heq
    obtain ⟨h,hu⟩ := Prod.mk.inj heq
    unfold f at hu
    rw [← h] at hu
    obtain ⟨h1,h2⟩ := Prod.mk.inj hu
    exact quad_ext hb hd (hS hq) (hS hr') h (mul_left_cancel₀ ha ((div_left_inj' (hr q hq)).mp h1))
      (mul_left_cancel₀ hc ((div_left_inj' (hr q hq)).mp h2))
  let s := (c:ZMod p)^c*d^d
  let t := (a:ZMod p)^a*b^b
  have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd)
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  refine le_trans (Nat.mul_le_mul_right E hl) ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply slice_bound hs ht hab hC hD hac had he he' T _ E hm hsize hN
  intro u hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨h1,h2⟩ := level_eq (hS hq)
  obtain ⟨_,hv⟩ := scale_pair (a:=a) (b:=b) (r:=level a b q) (x:=q.1.1.val) (y:=q.1.2.val) rfl (hr q hq)
  obtain ⟨h3,hw⟩ := scale_pair (a:=c) (b:=d) (x:=q.2.1.val) (y:=q.2.2.val) h1.symm (hr q hq)
  dsimp only [f]
  refine ⟨div_ne_zero (mul_ne_zero hc q.2.1.ne_zero) (hr q hq), by rw [h3]; exact div_ne_zero (mul_ne_zero hd q.2.2.ne_zero) (hr q hq), ?_⟩
  rw [mul_assoc, mul_assoc t, hv, hw, he, he', h2]
  unfold s t
  ring

end ShortGaps
end


noncomputable section
namespace ShortGaps

variable {p : ℕ} [Fact p.Prime]

lemma line_zero {x y : ZMod p} {a b : ℕ} (hb : (b:ZMod p) ≠ 0)
    (h : (a:ZMod p)*x+b*y=0) :
    x^a*y^b = (- (a:ZMod p) / b)^b * x^(a+b) := by
  have he : y = (-(a:ZMod p) / b) * x := by
    apply mul_left_cancel₀ hb
    rw [← mul_assoc, mul_div_cancel₀ _ hb, neg_mul]
    linear_combination h
  rw [he, pow_add, mul_pow]
  ring

lemma ratio_zero {a b c d m : ℕ}
    (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0) (hd : (d:ZMod p) ≠ 0)
    (he : a+b=m) (he' : c+d=m) (q : Quad p)
    (hq : q ∈ relation p a b c d) (hz : level a b q = 0) :
    (q.2.1.val/q.1.1.val)^m = (-(a:ZMod p) / b)^b/(-(c:ZMod p) / d)^d := by
  obtain ⟨h1,h2⟩ := level_eq hq
  rw [line_zero (a:=a) (b:=b) hb hz, line_zero (a:=c) (b:=d) hd (h1.symm.trans hz),
    he,he'] at h2
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ q.1.1.ne_zero)
    (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hc) hd)), mul_comm]
  exact h2.symm

lemma special_bound {a b c d m : ℕ}
    (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0) (hd : (d:ZMod p) ≠ 0)
    (he : a+b=m) (he' : c+d=m) (hm : 0 < m)
    (S : Finset (Quad p)) (hS : S ⊆ relation p a b c d) (hr : ∀ q ∈ S, level a b q = 0) :
    S.card ≤ p*m := by
  let P := Polynomial.X^m - Polynomial.C ((-(a:ZMod p)/b)^b/(-(c:ZMod p)/d)^d)
  have hm' : P.natDegree = m := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hm]), Polynomial.natDegree_X_pow]
  have h0 : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hm'; omega
  refine le_trans (b:=((Finset.univ : Finset (ZMod p)) ×ˢ P.roots.toFinset).card) ?_ ?_
  · apply Finset.card_le_card_of_injOn (fun q => (q.1.1.val, q.2.1.val / q.1.1.val))
    · intro q hq
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
      simp [Polynomial.IsRoot,P,ratio_zero hb hc hd he he' q (hS hq) (hr q hq)]
    intro q hq r hr' heq
    obtain ⟨h,hu⟩ := Prod.mk.inj heq
    rw [← h] at hu
    exact quad_ext hb hd (hS hq) (hS hr') ((hr q hq).trans (hr r hr').symm) h
      ((div_left_inj' q.1.1.ne_zero).mp hu)
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  exact Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans_eq hm'))

end ShortGaps
end


noncomputable section
namespace ShortGaps

variable {p : ℕ} [Fact p.Prime]

theorem relation_bound {a b c d m : ℕ}
    (hA : 0 < a) (hB : 0 < b) (hC : 0 < c) (hD : 0 < d)
    (hab : b < a) (hac : Nat.Coprime a c) (had : Nat.Coprime a d)
    (he : a+b=m) (he' : c+d=m)
    (E : ℕ) (hm : m < p) (hsize : m*cost m E < p) (hN : m*E ≤ p) :
    (relation p a b c d).card * E ≤ p^2*(E+m+3) := by
  have h (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k:ZMod p) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt hk hkp ((ZMod.natCast_eq_zero_iff ..).mp h0)
  have ha := h a hA (by omega)
  have hb := h b hB (by omega)
  have hc := h c hC (by omega)
  have hd := h d hD (by omega)
  let S := relation p a b c d
  let f (q : Quad p) := level a b q ≠ 0
  let _ : DecidablePred f := fun q => inferInstanceAs (Decidable (level a b q ≠ 0))
  have h1 := normal_bound ha hb hc hd hab hC hD hac had he he' E hm hsize hN
    (S.filter f) (Finset.filter_subset ..) (fun _ hq => (Finset.mem_filter.mp hq).2)
  have h2 := special_bound hb hc hd he he' (by omega) (S.filter (fun q => ¬ f q))
    (Finset.filter_subset ..) (fun _ hq => not_ne_iff.mp (Finset.mem_filter.mp hq).2)
  rw [← Finset.card_filter_add_card_filter_not f, add_mul]
  refine le_trans (Nat.add_le_add h1 (Nat.mul_le_mul_right E h2)) ?_
  have hs : cost m E ≤ p := (Nat.le_mul_of_pos_left _ (show 0 < m by omega)).trans hsize.le
  have hi := Nat.mul_le_mul_left p hs
  have hj := Nat.mul_le_mul_left p hN
  nlinarith

end ShortGaps
end

/-! # III. Character sums and correlations at prime multipliers -/

open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def wave (u x : ZMod n) : ℂ := ZMod.stdAddChar (u*x)

lemma wave_unit (u x : ZMod n) : ‖wave u x‖ = 1 := by
  rw [wave, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma wave_zero (x : ZMod n) : wave 0 x = 1 := by simp [wave]

lemma wave_add (u x y : ZMod n) : wave u (x+y) = wave u x * wave u y := by
  rw [wave, mul_add, map_add_eq_mul]; rfl

lemma wave_sub (u x y : ZMod n) : wave u (x-y) = wave u x * conj (wave u y) := by
  simp only [wave, sub_eq_add_neg, mul_add, mul_neg, map_add_eq_mul, map_neg_eq_inv,
    ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

lemma wave_sum (x : ZMod n) :
    ∑ u, wave u x = if x = 0 then (n:ℂ) else 0 := by
  unfold wave
  rw [sum_mulShift x (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  split <;> simp

def W (u : ZMod (period p)) : ℂ := ∑ x : Marks p, wave u (mark x)

lemma W_zero (p : ℕ) [Fact p.Prime] : W (p:=p) 0 = ((p-1:ℕ):ℂ) := by
  simp [W, wave_zero, Nat.totient_prime (Fact.out : p.Prime)]

lemma W_square (u : ZMod (period p)) :
    ((‖W u‖^2 : ℝ) : ℂ) =
      ∑ x : Marks p × Marks p, wave u (mark x.1 - mark x.2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, W, map_sum, sum_mul,
    Fintype.sum_prod_type]
  simp only [mul_sum, wave_sub]

def distinctPairs (α : Type*) [Fintype α] [DecidableEq α] :=
  (univ : Finset α).offDiag

lemma pairs_diff (u : ZMod (period p)) :
    ((‖W u‖^2 : ℝ) : ℂ) =
      ((p-1:ℕ):ℂ) + ∑ x ∈ distinctPairs (Marks p), wave u (mark x.1 - mark x.2) := by
  rw [W_square]
  let f (x : Marks p × Marks p) := wave u (mark x.1 - mark x.2)
  have he : (univ : Finset (Marks p × Marks p)) =
      univ.diag ∪ distinctPairs (Marks p) := by
    ext v; simp [distinctPairs]
  have hd : Disjoint (univ.diag : Finset (Marks p × Marks p)) (distinctPairs (Marks p)) := by
    simp [Finset.disjoint_left, distinctPairs]
  rw [he, sum_union hd]
  congr 1
  rw [Finset.sum_diag]
  simp [wave,Nat.totient_prime (Fact.out : p.Prime)]

lemma W_bound (u : ZMod (period p)) (hu : u ≠ 0) : ‖W u‖^2 ≤ 3*(p:ℝ) := by
  let f (x : Marks p × Marks p) := mark x.1 - mark x.2
  let D := distinctPairs (Marks p)
  let S := D.image f
  have hi : Set.InjOn f ↑D := by
    intro x hx y _ h
    have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    exact Prod.ext (mark_sidon hne h).1 (mark_sidon hne h).2
  have hc : S.card = (p-1)*(p-1) - (p-1) := by
    unfold S
    rw [Finset.card_image_of_injOn hi]
    simp [D, distinctPairs, Finset.offDiag_card, Nat.totient_prime (Fact.out : p.Prime)]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hcomp : (Sᶜ).card ≤ 2*p := by
    rw [Finset.card_compl, ZMod.card, hc, period]
    have h' : (p-1)*(p-1)+ (p-1) = p*(p-1) := by
      rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    omega
  have hz : ∑ x ∈ Sᶜ, wave u x + ∑ x ∈ D, wave u (f x) = 0 := by
    rw [← Finset.sum_image hi, ← show S = D.image f from rfl, sum_compl_add_sum]
    simpa [wave,mul_comm,hu] using wave_sum u
  have hsum := pairs_diff u
  change _ = _ + ∑ x ∈ D, wave u (f x) at hsum
  rw [eq_neg_of_add_eq_zero_right hz] at hsum
  have h := norm_add_le (((p-1:ℕ):ℂ)) (-(∑ x ∈ Sᶜ, wave u x))
  rw [← hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Complex.norm_natCast, norm_neg] at h
  refine h.trans ?_
  have hw := norm_sum_le Sᶜ (wave u)
  simp only [wave_unit,sum_const,nsmul_eq_mul, mul_one] at hw
  have hl : ((Sᶜ).card : ℝ) ≤ 2*p := by exact_mod_cast hcomp
  have hk : ((p-1:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  linarith

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def part (u : ZMod (period p)) (a : ℕ) : ℂ := W (u*(a:ZMod (period p)))

def cross (a b c d : ℕ) (u : ZMod (period p)) : ℂ :=
  (part u a * part u b) * conj (part u c * part u d)

lemma terms_two (a b : ℕ) (u : ZMod (period p)) :
    part u a * part u b = ∑ z : Marks p × Marks p,
      wave u (a * mark z.1 + b * mark z.2) := by
  rw [part, part, W, W, sum_mul, Fintype.sum_prod_type]
  simp only [mul_sum,wave,mul_assoc,mul_add,map_add_eq_mul]

lemma terms_four (a b c d : ℕ) (u : ZMod (period p)) :
    cross a b c d u = ∑ z : Quad p,
      wave u ((a * mark z.1.1 + b * mark z.1.2) - (c*mark z.2.1 + d*mark z.2.2)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [cross, terms_two, terms_two, map_sum, sum_mul]
  simp only [mul_sum, wave_sub]

lemma sum_cross (p : ℕ) [Fact p.Prime] (a b c d : ℕ) :
    ∑ u : ZMod (period p), cross a b c d u = (relation p a b c d).card * (period p:ℂ) := by
  simp_rw [terms_four]
  rw [sum_comm]
  simp_rw [wave_sum, sub_eq_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

def nz (n : ℕ) [NeZero n] : Finset (ZMod n) := univ.erase 0

def corr (p : ℕ) [Fact p.Prime] (a b c d : ℕ) : ℝ :=
  ∑ u ∈ nz (period p), (cross a b c d u).re

lemma corr_id (p : ℕ) [Fact p.Prime] (a b c d : ℕ) :
    corr p a b c d + ((p-1:ℕ):ℝ)^4 =
      (relation p a b c d).card * (period p:ℝ) := by
  have h := sum_cross p a b c d
  rw [← add_sum_erase _ _ (mem_univ 0)] at h
  have hz : cross a b c d (0:ZMod (period p)) = ((p-1:ℕ):ℂ)^4 := by
    simp [cross, part, W_zero]; ring
  rw [hz, add_comm] at h
  have hc := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hc
  exact hc

lemma per_lower (p : ℕ) [Fact p.Prime] : (p:ℝ)^2 ≤ 2 * period p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [period,Nat.cast_mul,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
  nlinarith

lemma corr_bound_aux {a b c d E m : ℕ} (he : E ≤ p)
    (h : (relation p a b c d).card * E ≤ p^2*(E+m+3)) :
    (E:ℝ) * corr p a b c d ≤ (period p:ℝ) * p^2 * (m+7) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have he' : (E:ℝ) ≤ p := by exact_mod_cast he
  have hh : ((relation p a b c d).card:ℝ)*E ≤ (p:ℝ)^2*(E+m+3) := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ period p by positivity)
  have h0 := corr_id p a b c d
  rw [Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one] at h0
  have h2 : (period p:ℝ)*p^2 - ((p:ℝ)-1)^4 ≤ 4 * period p * p := by
    rw [period,Nat.cast_mul,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
    have h3 := pow_nonneg (show (0:ℝ) ≤ p-1 by linarith) 3
    nlinarith
  have h4 := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (E:ℝ) by positivity)).trans
    (mul_le_mul_of_nonneg_right he' (by positivity))
  linarith only [h1, h4, congrArg (fun z : ℝ => z*E) h0]

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

omit [NeZero n] in
lemma simultaneous {a b : ℕ} (hab : a.Coprime b)
    {u : ZMod n} (hu : u ≠ 0) (ha : u*(a:ZMod n) = 0) (hb : u*(b:ZMod n) = 0) : False := by
  have he : (a:ZMod n) * (a.gcdA b:ZMod n) + b * (a.gcdB b:ZMod n) = 1 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod n)) (Nat.gcd_eq_gcd_ab a b)
    rw [hab.gcd_eq_one] at hh
    push_cast at hh
    exact hh.symm
  apply hu
  simpa only [mul_add,← mul_assoc,ha,hb,zero_mul,add_zero,mul_one] using
    congrArg (fun z => u*z) he.symm

def exception (a : ℕ) (u : ZMod n) : ℝ := if u*(a:ZMod n) = 0 then 1 else 0

lemma exception_bound {a : ℕ} (ha : 0 < a) :
    ∑ u ∈ nz n, exception a u ≤ (a:ℝ) := by
  have hn := IsAddCyclic.card_nsmul_eq_zero_le (α:=ZMod n) ha
  have h : #{u ∈ nz n | u*(a:ZMod n) = 0} ≤ a := by
    refine le_trans (card_le_card ?_) hn
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [nsmul_eq_mul,mul_comm]; exact (mem_filter.mp hu).2⟩
  unfold exception
  rw [sum_boole]
  exact_mod_cast h

lemma per_upper (p : ℕ) : (period p:ℝ) ≤ (p:ℝ)^2 := by
  exact_mod_cast (show period p ≤ p^2 by rw [period,sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))

lemma part_sq (u : ZMod (period p)) (a : ℕ) :
    ‖part u a‖^2 ≤ 3*(p:ℝ) + (p:ℝ)^2*exception a u := by
  unfold part exception
  split_ifs with h
  · rw [h,W_zero, Complex.norm_natCast]
    have h1 : ((p-1:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    nlinarith [show (0:ℝ) ≤ ((p-1:ℕ):ℝ) by positivity]
  · simpa using W_bound _ h

lemma self_bound {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h1 : a ≤ p) (h2 : b ≤ p) :
    corr p a b a b ≤ (15 + if a=b then (a:ℝ) else 0) * (p:ℝ)^4 := by
  have hp : (0:ℝ) ≤ p := by positivity
  let U := nz (period p)
  let h := if a=b then (1:ℝ) else 0
  have haux (u) (hu : u ∈ U) :
      (cross a b a b u).re ≤ 9*(p:ℝ)^2 + 3*(p:ℝ)^3 * (exception a u + exception b u) +
      h * (p:ℝ)^4 * exception a u := by
    have he : exception a u * exception b u = h * exception a u := by
      unfold exception h
      split_ifs with hx hy heq
      all_goals first | ring1 | skip
      all_goals first | (subst b; contradiction) | skip
      exact False.elim (simultaneous (ha.coprime_iff_not_dvd.mpr
        (fun hh => heq ((Nat.prime_dvd_prime_iff_eq ha hb).mp hh)))
        (mem_erase.mp hu).1 hx hy)
    rw [cross, Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_mul,mul_pow]
    refine le_trans (mul_le_mul (part_sq u a) (part_sq u b) (sq_nonneg _)
      ((sq_nonneg _).trans (part_sq u a))) ?_
    exact le_of_eq (by linear_combination (p:ℝ)^4*he)
  have hc : (U.card:ℝ) ≤ (p:ℝ)^2 := by
    have hle : U.card ≤ period p := by simpa [ZMod.card] using card_le_univ U
    exact le_trans (by exact_mod_cast hle) (per_upper p)
  have hs := sum_le_sum haux
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum,
    sum_add_distrib] at hs
  have ha' := exception_bound (n:=period p) ha.pos
  have hb' := exception_bound (n:=period p) hb.pos
  have ht := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 9*p^2 by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (ha'.trans (show (a:ℝ) ≤ p by exact_mod_cast h1))
      (hb'.trans (show (b:ℝ) ≤ p by exact_mod_cast h2)))
    (show (0:ℝ) ≤ 3*p^3 by positivity)
  have hx := mul_le_mul_of_nonneg_left ha' (show (0:ℝ) ≤ p^4 by positivity)
  apply hs.trans
  unfold h
  unfold U at *
  split_ifs <;> linarith

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def precision (T : ℕ) := (2*T+7) * T^2

def ample (p T : ℕ) : Prop :=
  0 < T ∧ 2*T < p ∧ precision T ≤ p ∧
  ∀ m ≤ 2*T, m * cost m (precision T) < p ∧ m*precision T ≤ p

lemma flip_corr (p : ℕ) [Fact p.Prime] (a b c d : ℕ) :
    corr p a b c d = corr p c d a b := by
  unfold corr
  apply sum_congr rfl
  intro u _
  simp only [cross, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma swap_corr (p : ℕ) [Fact p.Prime] (a b c d : ℕ) :
    corr p a b c d = corr p b a c d := by simp only [corr,cross,mul_comm (part _ a) (part _ b)]

lemma tiny_corr' {a b c d T : ℕ}
    (h : ample p T) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha' : a ≤ T) (hb' : b ≤ T) (he : a+b=c+d)
    (hab : b<a) (hac : a ≠ c) (had : a ≠ d) :
    (T:ℝ)^2 * corr p a b c d ≤ (p:ℝ)^4 := by
  have hm : a+b ≤ 2*T := by rw [two_mul]; exact Nat.add_le_add ha' hb'
  obtain ⟨hT,hp,hE,hi⟩ := h
  have h1 := corr_bound_aux hE (relation_bound ha.pos hb.pos hc.pos hd.pos hab
    (Nat.coprime_primes ha hc |>.mpr hac) (Nat.coprime_primes ha hd |>.mpr had)
    rfl he.symm (precision T) (hm.trans_lt hp) (hi _ hm).1 (hi _ hm).2)
  have hm' : (a:ℝ) + b ≤ 2*T := by exact_mod_cast hm
  have h2 := mul_le_mul_of_nonneg_right (per_upper p)
    (show 0 ≤ (p:ℝ)^2 * (a+b+7:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hm' (7:ℝ))
    (show (0:ℝ) ≤ p^4 by positivity)
  unfold precision at h1
  push_cast at h1 h2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*T+7 by positivity)
  linarith only [h1,h2,h3]

lemma tiny_corr {a b c d T : ℕ}
    (h : ample p T) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha' : a ≤ T) (hb' : b ≤ T) (hc' : c ≤ T) (hd' : d ≤ T) (he : a+b=c+d)
    (hac : a ≠ c) (had : a ≠ d) :
    (T:ℝ)^2 * corr p a b c d ≤ (p:ℝ)^4 := by
  rcases lt_trichotomy b a with hi | hi | hi
  · exact tiny_corr' h ha hb hc hd ha' hb' he hi hac had
  · rw [flip_corr]
    rcases lt_or_ge d c with h1 | h1
    · exact tiny_corr' h hc hd ha hb hc' hd' he.symm h1 (by omega) (by omega)
    rw [swap_corr]
    exact tiny_corr' h hd hc ha hb hd' hc' (by omega) (by omega) (by omega) (by omega)
  rw [swap_corr]
  exact tiny_corr' h hb ha hc hd hb' ha' (by omega) hi (by omega) (by omega)

def diagCost (p a b : ℕ) : ℝ := (15 + if a=b then (a:ℝ) else 0) * (p:ℝ)^4

lemma corr_all {a b c d T : ℕ}
    (h : ample p T) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha' : a ≤ T) (hb' : b ≤ T) (hc' : c ≤ T) (hd' : d ≤ T) (he : a+b=c+d) :
    corr p a b c d ≤ (p:ℝ)^4 / (T:ℝ)^2 +
      (if (c,d)=(a,b) then diagCost p a b else 0) +
      (if (c,d)=(b,a) then diagCost p a b else 0) := by
  have htp : T ≤ p := by have := h.2.1; omega
  have h0 : (0:ℝ) ≤ (p:ℝ)^4 / (T:ℝ)^2 := by positivity
  have h1 : 0 ≤ diagCost p a b := by unfold diagCost; split <;> positivity
  have hs : corr p a b a b ≤ diagCost p a b := self_bound ha hb (ha'.trans htp) (hb'.trans htp)
  by_cases heq : (c,d)=(a,b)
  · rw [if_pos heq]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    split <;> linarith
  rw [if_neg heq,add_zero]
  by_cases heq' : (c,d)=(b,a)
  · rw [if_pos heq']
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq'
    rw [flip_corr,swap_corr]
    linarith
  rw [if_neg heq',add_zero]
  have ht := h.1
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact tiny_corr h ha hb hc hd ha' hb' hc' hd' he
    (fun he' => heq (Prod.ext he'.symm (by omega)))
    (fun he' => heq' (Prod.ext (by omega) he'.symm))

end ShortGaps
end

/-! # IV. A fourth moment uniform in the phase -/

open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def pairSum (v : ℕ × ℕ) := v.1 + v.2

def fiberPairs (S : Finset ℕ) (k : ℕ) := (S ×ˢ S).filter fun v => pairSum v = k

lemma card_primes {S : Finset ℕ} {T : ℕ} (h : ∀ i ∈ S, i.Prime ∧ i ≤ T) :
    S.card ≤ T := by
  have hs : S ⊆ Icc 1 T := fun i hi => mem_Icc.mpr ⟨(h i hi).1.pos,(h i hi).2⟩
  simpa using card_le_card hs

lemma sum_one_pair {T : ℕ} (h : ample p T)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T)
    (k : ℕ) (x : ℕ × ℕ) (hx : x ∈ fiberPairs S k) :
    (∑ y ∈ fiberPairs S k, corr p x.1 x.2 y.1 y.2) ≤
      (p:ℝ)^4 + 2 * diagCost p x.1 x.2 := by
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  have haux (y) (hy : y ∈ fiberPairs S k) :
      corr p x.1 x.2 y.1 y.2 ≤ (p:ℝ)^4 / (T:ℝ)^2 +
        (if y=x then diagCost p x.1 x.2 else 0) +
        (if y=(x.2,x.1) then diagCost p x.1 x.2 else 0) := by
    obtain ⟨hy,hk'⟩ := mem_filter.mp hy
    obtain ⟨h3,h4⟩ := mem_product.mp hy
    exact corr_all h (hs _ h1).1 (hs _ h2).1 (hs _ h3).1 (hs _ h4).1
      (hs _ h1).2 (hs _ h2).2 (hs _ h3).2 (hs _ h4).2 (hk.trans hk'.symm)
  have hh := sum_le_sum haux
  have hi : x ∈ fiberPairs S k := mem_filter.mpr ⟨hx,hk⟩
  have hj : (x.2,x.1) ∈ fiberPairs S k := mem_filter.mpr
    ⟨mem_product.mpr ⟨h2,h1⟩, (Nat.add_comm ..).trans hk⟩
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', sum_ite_eq',
    if_pos hi, if_pos hj] at hh
  have hs' : (fiberPairs S k).card ≤ T^2 := by
    refine (card_filter_le ..).trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul (card_primes hs) (card_primes hs)
  have ht := h.1
  have hk' := mul_le_mul_of_nonneg_right (show ((fiberPairs S k).card:ℝ) ≤ (T:ℝ)^2 by
    exact_mod_cast hs') (show (0:ℝ) ≤ (p:ℝ)^4 / (T:ℝ)^2 by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hk'
  linarith

def coeffPair (S : Finset ℕ) (k : ℕ) (u : ZMod (period p)) :=
  ∑ v ∈ fiberPairs S k, part u v.1 * part u v.2

lemma fiber_cost {T : ℕ} (h : ample p T)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (k : ℕ) :
    (∑ u ∈ nz (period p), ‖coeffPair S k u‖^2) ≤
      ∑ x ∈ fiberPairs S k, ((p:ℝ)^4 + 2 * diagCost p x.1 x.2) := by
  have aux (u : ZMod (period p)) : ‖coeffPair S k u‖^2 =
      ∑ x ∈ fiberPairs S k, ∑ y ∈ fiberPairs S k, (cross x.1 x.2 y.1 y.2 u).re := by
    have hh := Complex.mul_conj (coeffPair S k u)
    rw [Complex.normSq_eq_norm_sq, coeffPair, map_sum, sum_mul] at hh
    simp only [mul_sum] at hh
    have he := congrArg Complex.re hh
    simp only [Complex.re_sum, Complex.ofReal_re] at he
    exact he.symm
  simp_rw [aux]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  exact sum_one_pair h S hs k x hx

lemma total_charge {S : Finset ℕ} {L : ℕ} (p : ℕ)
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ L) :
    ∑ x ∈ S ×ˢ S, ((p:ℝ)^4 + 2 * diagCost p x.1 x.2) ≤ 33 * (L:ℝ)^2 * p^4 := by
  have hcard : (S.card:ℝ) ≤ L := by exact_mod_cast card_primes hs
  rw [sum_product]
  have h1 (a) (ha : a ∈ S) :
      (∑ b ∈ S, ((p:ℝ)^4 + 2 * diagCost p a b)) ≤ 33 * L * (p:ℝ)^4 := by
    unfold diagCost
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, sum_add_distrib,
      sum_const, nsmul_eq_mul, sum_ite_eq, if_pos ha]
    have ha' : (a:ℝ) ≤ L := by exact_mod_cast (hs a ha).2
    nlinarith [mul_le_mul_of_nonneg_right hcard (show (0:ℝ) ≤ p^4 by positivity),
      mul_le_mul_of_nonneg_right ha' (show (0:ℝ) ≤ p^4 by positivity)]
  have h := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def rt (x : ℝ) : ℝ := √(√x)

lemma rt_nn (x : ℝ) : 0 ≤ rt x := Real.sqrt_nonneg _

lemma rt_four {x : ℝ} (hx : 0 ≤ x) : rt x ^4 = x := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, rt, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

lemma rt_mono {x y : ℝ} (h : x ≤ y) : rt x ≤ rt y := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma rt_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : rt (x*y) = rt x * rt y := by
  rw [rt,Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg _)]; rfl

lemma fourth_mono {x y : ℝ} (hy : 0 ≤ y) (h : x^4 ≤ y^4) : x ≤ y := by
  by_contra! hn
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hn hy (by decide))

lemma sq_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

lemma fourth_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i)^4 ≤ (S.card:ℝ)^3 * ∑ i ∈ S, (f i)^4 := by
  have h := sq_sum S f
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h 2
  have hh := mul_le_mul_of_nonneg_left (sq_sum S (fun i => (f i)^2)) (sq_nonneg (S.card:ℝ))
  rw [mul_pow,← pow_mul] at h2
  simp only [← pow_mul, show (2:ℕ)*2=4 by decide] at hh h2
  exact (h2.trans hh).trans_eq (by ring)

lemma fourth_interval (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    y-x ≤ 4 * (rt y-rt x) * rt y^3 := by
  have h1 := rt_mono h
  have h2 := rt_nn x
  have hy := hx.trans h
  have ha : rt y^3 + rt y^2*rt x + rt y*rt x^2 + rt x^3 ≤ 4 * rt y^3 := by
    have ha : rt y^2 * rt x ≤ rt y^3 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (rt y))]
    have hb : rt y * rt x^2 ≤ rt y^3 := by
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) (rt_nn y)]
    linarith [pow_le_pow_left₀ h2 h1 3]
  have hb := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1)
  linarith only [hb, rt_four hx, rt_four hy]

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def mass (S : Finset ℕ) (L : ℕ) (u : ZMod (period p)) : ℝ :=
  ∑ k ∈ range (2*L+1), ‖coeffPair S k u‖^2

def ceilingWave (S : Finset ℕ) (L : ℕ) (u : ZMod (period p)) : ℝ :=
  if u=0 then 0 else min (2*√(p:ℝ)*L) (rt ((2*L+1:ℝ) * mass S L u))

lemma mass_nn (S : Finset ℕ) (L : ℕ) (u : ZMod (period p)) : 0 ≤ mass S L u :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma ceiling_bounds (S : Finset ℕ) (L : ℕ) (u : ZMod (period p)) :
    0 ≤ ceilingWave S L u ∧ ceilingWave S L u ≤ 2*√(p:ℝ)*L := by
  unfold ceilingWave
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_min (by positivity) (rt_nn _),min_le_left _ _⟩

lemma fiber_maps {S : Finset ℕ} {L : ℕ} (hS : ∀ i ∈ S, i.Prime ∧ i ≤ L) :
    ∀ v ∈ S ×ˢ S, pairSum v ∈ range (2*L+1) := by
  intro v hv
  have h1 := (hS _ (mem_product.mp hv).1).2
  have h2 := (hS _ (mem_product.mp hv).2).2
  rw [mem_range,pairSum]; omega

lemma total_mass {T L : ℕ} (h : ample p T) (hL : L ≤ T)
    {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ L) :
    ∑ u ∈ nz (period p), mass S L u ≤ 33 * (L:ℝ)^2 * p^4 := by
  have hh (i) (hi : i ∈ S) : i.Prime ∧ i ≤ T := ⟨(hs i hi).1, (hs i hi).2.trans hL⟩
  unfold mass
  rw [sum_comm]
  refine (sum_le_sum (fun k _ => fiber_cost h S hh k)).trans ?_
  unfold fiberPairs
  rw [sum_fiberwise_of_maps_to (fiber_maps hs)]
  exact total_charge _ hs

lemma prime_wave {L : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ L)
    (u : ZMod (period p)) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ t ∈ S, part u t * z^t‖^4 ≤ (2*L+1:ℝ) * mass S L u := by
  have h : (∑ t ∈ S, part u t * z^t)^2 =
      ∑ k ∈ range (2*L+1), coeffPair S k u * z^k := by
    let f (x : ℕ × ℕ) := (part u x.1*z^x.1)*(part u x.2*z^x.2)
    rw [show (∑ t ∈ S, part u t * z^t)^2 = ∑ x ∈ S ×ˢ S, f x by
      rw [sq, sum_mul, sum_product]; simp only [f,mul_sum]]
    rw [← sum_fiberwise_of_maps_to (fiber_maps hs) f]
    refine sum_congr rfl fun k _ => ?_
    rw [coeffPair, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.mp hx).2, pairSum,pow_add]
    unfold f; ring
  rw [show (4:ℕ)=2*2 by decide, pow_mul, ← norm_pow, h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,norm_pow,hz,one_pow,mul_one]
  simpa only [mass,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    sq_sum (range (2*L+1)) (fun k => ‖coeffPair S k u‖)

lemma prime_block {L : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ L)
    (u : ZMod (period p)) (hu : u ≠ 0) (hn : ∀ t ∈ S, u*(t:ZMod (period p)) ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ t ∈ S, part u t * z^t‖ ≤ ceilingWave S L u := by
  rw [ceilingWave, if_neg hu]
  apply le_min
  · have ha (i) (hi : i ∈ S) : ‖part u i * z^i‖ ≤ 2*√(p:ℝ) := by
      rw [norm_mul,norm_pow,hz,one_pow,mul_one,part]
      have h := W_bound _ (hn i hi)
      exact le_of_sq_le_sq (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)])
        (by positivity)
    have h := (norm_sum_le _ _).trans (sum_le_sum ha)
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_primes hs) (by positivity))
  apply fourth_mono (rt_nn _)
  rw [rt_four (mul_nonneg (by positivity) (mass_nn ..))]
  exact prime_wave hs u z hz

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

theorem block_mean {T L : ℕ} (h : ample p T) (hL : L ≤ T)
    {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ L) :
    ∑ u : ZMod (period p), ceilingWave S L u ≤
      (period p:ℝ) * (4*√(p:ℝ)*rt L^3) := by
  have hw (u : ZMod (period p)) :
      (ceilingWave S L u)^4 ≤ (2*L+1:ℝ) * mass S L u := by
    have hm := mul_nonneg (show (0:ℝ) ≤ 2*L+1 by positivity) (mass_nn S L u)
    have ha : ceilingWave S L u ≤ rt ((2*L+1:ℝ)*mass S L u) := by
      unfold ceilingWave
      split
      · exact rt_nn _
      · exact min_le_right _ _
    exact (pow_le_pow_left₀ (ceiling_bounds S L u).1 ha 4).trans_eq (rt_four hm)
  have hh : ∑ u : ZMod (period p), (ceilingWave S L u)^4 ≤ 99 * (L:ℝ)^3 * (p:ℝ)^4 := by
    rw [← add_sum_erase _ _ (mem_univ 0), show ceilingWave S L (0 : ZMod (period p)) = 0 by
      simp [ceilingWave], zero_pow (by decide : (4:ℕ) ≠ 0), zero_add]
    have hh := sum_le_sum (s:=nz (period p)) (fun i _ => hw i)
    rw [← mul_sum] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (total_mass h hL hs) (by positivity)).trans ?_)
    rcases Nat.eq_zero_or_pos L with hz|hp
    · simp [hz]
    have h1 : (2*L+1:ℝ) ≤ 3*L := by
      have : (1:ℝ) ≤ L := by exact_mod_cast hp
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hn := rt_nn L
  apply fourth_mono (by positivity)
  have h1 := fourth_sum univ (ceilingWave (p:=p) S L)
  rw [card_univ,ZMod.card] at h1
  apply (h1.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans
  have he : ((period p:ℝ)*(4*√(p:ℝ)*rt L^3))^4 =
      256*(period p:ℝ)^4*(p:ℝ)^2*(L:ℝ)^3 := by
    rw [mul_pow,mul_pow,mul_pow, show (√(p:ℝ))^4 = (p:ℝ)^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
    rw [← pow_mul, mul_comm 3 4, pow_mul, rt_four (by positivity)]
    ring
  rw [he]
  have he' := mul_le_mul_of_nonneg_right (per_lower p)
    (show (0:ℝ) ≤ 99*(period p:ℝ)^3*(L:ℝ)^3*(p:ℝ)^2 by positivity)
  linarith only [he', show 0 ≤ (period p:ℝ)^4*(p:ℝ)^2*(L:ℝ)^3 by positivity]

end ShortGaps
end

/-! # V. Averages over units in a short range of frequencies -/

noncomputable section
namespace ShortGaps
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma small_power_cost (k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, (j+1)^k ≤ C * 2^j := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨2+M^k, by omega, fun j => ?_⟩
  by_cases hj : M ≤ j+1
  · have he := (div_lt_one (by positivity : (0:ℝ) < 2^(j+1))).mp (hM (j+1) hj)
    have he' : (j+1)^k < 2^(j+1) := by exact_mod_cast he
    rw [pow_succ'] at he'
    exact he'.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have h0 : (j+1)^k ≤ M^k := Nat.pow_le_pow_left (by omega) k
    exact h0.trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (by positivity)))

lemma divisor_power (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ k ≤ C*n := by
  obtain ⟨B,hB,hb⟩ := small_power_cost k
  refine ⟨B^(2^k), fun n hn => ?_⟩
  let f (p : ℕ) := if p < 2^k then B else 1
  have ha (p) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^k ≤ f p * p^(n.factorization p) := by
    have hp' := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
    unfold f
    split_ifs with h
    · exact (hb _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp' _))
    · rw [one_mul]
      refine (Nat.pow_le_pow_left (show n.factorization p+1 ≤ 2^(n.factorization p) from Nat.lt_two_pow_self) k).trans ?_
      rw [←pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  have hf : n.primeFactors.prod f ≤ B^(2^k) := by
    unfold f
    rw [← Finset.prod_filter,prod_const]
    apply Nat.pow_le_pow_right hB
    have hh : n.primeFactors.filter (fun p => p < 2^k) ⊆ range (2^k) :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    simpa using card_le_card hh
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  refine (Finset.prod_le_prod' ha).trans ?_
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
  exact Nat.mul_le_mul_right n hf

end ShortGaps
end

noncomputable section
namespace ShortGaps
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma factor_dvd {r a b : ℕ} (hr : r ∣ n) (u : ZMod n)
    (hu : (a:ZMod n) = u*(b:ZMod n)) (hb : r ∣ b) : r ∣ a := by
  let f := ZMod.castHom hr (ZMod r)
  have h := congrArg f hu
  rw [map_natCast,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff ..).mpr hb,mul_zero] at h
  exact (ZMod.natCast_eq_zero_iff ..).mp h

omit [NeZero n] in
lemma orbit_unit (a : ℕ) : ∃ u : (ZMod n)ˣ, (a:ZMod n) = u.val*(a.gcd n:ZMod n) := by
  obtain ⟨d,hd,v,hv,h⟩ := ZMod.eq_unit_mul_divisor (a:ZMod n)
  obtain ⟨u,rfl⟩ := hv
  have ha : d ∣ a := factor_dvd hd u.val h (dvd_refl _)
  have hd' : a.gcd n ∣ d := by
    apply factor_dvd (Nat.gcd_dvd_right a n) (↑u⁻¹) _ (Nat.gcd_dvd_left a n)
    rw [h, ← mul_assoc, Units.inv_mul, one_mul]
  rw [Nat.dvd_antisymm hd' (Nat.dvd_gcd ha hd)]
  exact ⟨u,h⟩

def orbit (f : ZMod n → ℝ) (a : ℕ) : ℝ :=
  ∑ d : (ZMod n)ˣ, f (d.val * (a:ZMod n))

lemma orbit_gcd (f : ZMod n → ℝ) (a : ℕ) : orbit f a = orbit f (a.gcd n) := by
  obtain ⟨u,hu⟩ := orbit_unit (n:=n) a
  exact Fintype.sum_equiv (Equiv.mulRight u) _ _ (by intro d; simp [hu, mul_assoc])

lemma cast_period (f : ZMod n → ℝ) :
    ∑ i ∈ Ioc 0 n, f (i:ZMod n) = ∑ x, f x := by
  have h : (Ioc 0 n) = (range n).image Nat.succ := by
    ext i
    simp only [mem_Ioc, mem_image, mem_range]
    exact ⟨fun hi => ⟨i-1, by omega,by omega⟩,fun ⟨j,hj,e⟩ => by omega⟩
  rw [h,sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (↑(i+1))) n]
  apply Fintype.sum_equiv ((ZMod.finEquiv n).toEquiv.trans (Equiv.addRight (1:ZMod n)))
  intro i
  have hi : ZMod.finEquiv n i = (i.val:ZMod n) := by
    apply ZMod.val_injective n
    rw [ZMod.val_natCast_of_lt i.isLt]
    cases n with
    | zero => exact (Fin.elim0 i)
    | succ => rfl
  simp [hi]

lemma orbit_sum (f : ZMod n → ℝ) :
    ∑ i ∈ Ioc 0 n, orbit f i =
      (Fintype.card (ZMod n)ˣ:ℝ)*∑ x, f x := by
  unfold orbit
  rw [sum_comm]
  have h (d : (ZMod n)ˣ) : ∑ i ∈ Ioc 0 n, f (d.val*(i:ZMod n)) = ∑ x, f x := by
    rw [cast_period (fun x => f (d.val*x))]
    exact Equiv.sum_comp (d.mulLeft) f
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul]

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n]

def invsum (g : ℕ → ℝ) (m : ℕ) :=
  ∑ w ∈ m.divisorsAntidiagonal, (μ w.1 : ℝ) * g w.2

lemma inv_bound (g : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i, |g i| ≤ B)
    (d : ℕ) (hd : d ∈ n.divisors) : |invsum g d| ≤ (n.divisors.card:ℝ)*B := by
  have h (w : ℕ × ℕ) : |(μ w.1:ℝ) * g w.2| ≤ B := by
    have hμ : |(μ w.1:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=w.1))
    rw [abs_mul]
    exact (mul_le_mul hμ (hg _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun w _ => h w)).trans ?_)
  rw [sum_const,nsmul_eq_mul, ← Nat.map_div_right_divisors,card_map]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne n) (Nat.mem_divisors.mp hd).1)) hB

lemma gcd_expand (g : ℕ → ℝ) (i : ℕ) :
    g (i.gcd n) = ∑ d ∈ n.divisors, if d ∣ i then invsum g d else 0 := by
  have he := (sum_eq_iff_sum_mul_moebius_eq (g:=g) (f:=invsum g)).mpr
    (fun _ _ => rfl) (i.gcd n) (Nat.gcd_pos_of_pos_right i (NeZero.pos n))
  rw [← he, ← sum_filter]
  congr 1
  ext d
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, NeZero.ne n,
    Nat.gcd_ne_zero_right (NeZero.ne n), and_comm]

lemma gcd_sum (g : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ Ioc 0 l, g (i.gcd n) =
      ∑ d ∈ n.divisors, ((l/d:ℕ):ℝ) * invsum g d := by
  simp_rw [gcd_expand (n:=n) g]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]

omit [NeZero n] in
lemma floor_err (l d : ℕ) (hd : d ∈ n.divisors) :
    |((n:ℝ) * ((l/d:ℕ):ℝ) - (l:ℝ) * ((n/d:ℕ):ℝ))| ≤ n := by
  have hn := (Nat.mem_divisors.mp hd).1
  have hp := Nat.pos_of_mem_divisors hd
  have h1 : n*(l/d) ≤ l*(n/d) := by
    have h := Nat.mul_le_mul_right (n/d) (Nat.mul_div_le l d)
    rw [show d*(l/d)*(n/d) = d*(n/d)*(l/d) by ring,Nat.mul_div_cancel' hn] at h
    exact h
  have h2 : l*(n/d) ≤ n*(l/d)+n := by
    have h := Nat.mul_le_mul_right (n/d) (Nat.lt_mul_div_succ l hp).le
    rw [show d*(l/d+1)*(n/d) = d*(n/d)*(l/d+1) by ring,Nat.mul_div_cancel' hn, mul_add,mul_one] at h
    exact h
  have he : (n:ℝ) * ((l/d:ℕ):ℝ) ≤ (l:ℝ) * ((n/d:ℕ):ℝ) := by exact_mod_cast h1
  have he' : (l:ℝ) * ((n/d:ℕ):ℝ) ≤ (n:ℝ) * ((l/d:ℕ):ℝ) + n := by exact_mod_cast h2
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem gcd_discrepancy (g : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i, |g i| ≤ B) (l : ℕ) :
    |(n:ℝ) * (∑ i ∈ Ioc 0 l, g (i.gcd n)) - l * (∑ i ∈ Ioc 0 n, g (i.gcd n))| ≤
    n * (n.divisors.card:ℝ)^2 * B := by
  rw [gcd_sum, gcd_sum,mul_sum,mul_sum,← sum_sub_distrib]
  have h (d) (hd : d ∈ n.divisors) :
      |(n:ℝ)*(((l/d:ℕ):ℝ)*invsum g d) - l*(((n/d:ℕ):ℝ)*invsum g d)| ≤
      (n:ℝ)*(n.divisors.card*B) := by
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, abs_mul]
    exact mul_le_mul (floor_err l d hd) (inv_bound g hB hg _ hd) (abs_nonneg _) (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n]

abbrev phi (n : ℕ) [NeZero n] := (Fintype.card (ZMod n)ˣ:ℝ)
abbrev loss (n : ℕ) := (n.divisors.card:ℝ)^2

lemma phi_pos (n : ℕ) [NeZero n] : 0 < phi n := by unfold phi; positivity

lemma scaled_discrepancy (f : ZMod n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ u, |f u| ≤ B)
    (l : ℕ) :
    |(n:ℝ) * (∑ i ∈ Ioc 0 l, orbit f i) - l * (phi n * ∑ u, f u)| ≤
      n * loss n * (phi n * B) := by
  have hg (i : ℕ) : |orbit f i| ≤ phi n * B := by
    unfold orbit
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [sum_const,card_univ,nsmul_eq_mul,phi] using
      sum_le_sum (s:=univ) (fun d : (ZMod n)ˣ => fun _ => hf (d.val*(i:ZMod n)))
  have h := gcd_discrepancy (n:=n) _ (mul_nonneg (phi_pos n).le hB) hg l
  simp_rw [← orbit_gcd f, orbit_sum] at h
  exact h

lemma orbit_interval (f : ZMod n → ℝ) {B A : ℝ}
    (hB : 0 ≤ B) (hf : ∀ u, |f u| ≤ B)
    (hm : ∑ u, f u ≤ (n:ℝ)*A) {l r : ℕ} (hl : l ≤ r) :
    ∑ i ∈ Ioc l r, orbit f i ≤
      phi n * (((Ioc l r).card:ℝ)*A + 2*loss n*B) := by
  have h1 := (abs_le.mp (scaled_discrepancy f hB hf l)).1
  have h2 := (abs_le.mp (scaled_discrepancy f hB hf r)).2
  have hd : Disjoint (Ioc 0 l) (Ioc l r) := by
    simp only [disjoint_left,mem_Ioc]; intros; omega
  have hu : Ioc 0 l ∪ Ioc l r = Ioc 0 r := by
    ext; simp only [mem_union,mem_Ioc]; omega
  rw [← hu, sum_union hd] at h2
  rw [Nat.card_Ioc,Nat.cast_sub hl]
  have h3 := mul_le_mul_of_nonneg_left hm (mul_nonneg (phi_pos n).le
    (sub_nonneg.mpr (show (l:ℝ) ≤ r by exact_mod_cast hl)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast NeZero.pos n)
  linarith only [h1,h2,h3]

lemma control_loss : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → loss n ^ 6 ≤ (C:ℝ) * n := by
  obtain ⟨C,h⟩ := divisor_power 12
  refine ⟨C,fun n hn => ?_⟩
  unfold loss
  rw [← pow_mul, show (2:ℕ)*6=12 by decide]
  exact_mod_cast h n hn

end ShortGaps
end


noncomputable section
namespace ShortGaps
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def cutoff (L T r : ℕ) := min T (L/r)

lemma cut_maps {T : ℕ} (ht : 1 ≤ T) (L : ℕ) (r : ℕ) (hr : r ∈ Ioc 0 L) :
    cutoff L T r ∈ Ioc 0 T := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hr
  exact mem_Ioc.mpr ⟨lt_min ht (Nat.div_pos h2 h1),min_le_left ..⟩

lemma bins (L T : ℕ) (i : ℕ) (hi : i ∈ Ioc 0 T) :
    ∃ l r, l ≤ r ∧ (Ioc 0 L).filter (fun j => cutoff L T j = i) = Ioc l r := by
  obtain ⟨hi,hT⟩ := mem_Ioc.mp hi
  have h1 (j : ℕ) (hj : 0 < j) : i ≤ L/j ↔ j ≤ L/i := by
    rw [Nat.le_div_iff_mul_le hj, Nat.le_div_iff_mul_le hi, Nat.mul_comm]
  have h2 (j : ℕ) (hj : 0 < j) : i+1 ≤ L/j ↔ j ≤ L/(i+1) := by
    rw [Nat.le_div_iff_mul_le hj, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
  have hm : L/i ≤ L := Nat.div_le_self L i
  rcases hT.eq_or_lt with he | he
  · refine ⟨0,L/i,Nat.zero_le _,?_⟩
    ext j
    rw [Finset.mem_filter,mem_Ioc,mem_Ioc,cutoff]
    by_cases hj : 0 < j
    · have := h1 _ hj
      omega
    omega
  refine ⟨L/(i+1),L/i,Nat.div_le_div_left (by omega) hi,?_⟩
  ext j
  rw [Finset.mem_filter,mem_Ioc,mem_Ioc,cutoff]
  by_cases hj : 0 < j
  · have := h1 _ hj
    have := h2 _ hj
    omega
  have := Nat.zero_le (L/(i+1))
  omega

lemma range_telescope (f : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, (f j - f (j-1)) = f L - f 0 := by
  induction L with
  | zero => simp
  | succ i ih =>
    have h : Ioc 0 (i+1) = insert (i+1) (Ioc 0 i) := by
      ext; simp only [mem_insert,mem_Ioc]; omega
    rw [h,sum_insert (by simp),ih,Nat.add_sub_cancel]
    ring

lemma cutoff_sum (L T : ℕ) :
    ∑ i ∈ Ioc 0 L, rt (cutoff L T i)^3 ≤ 4*(L:ℝ) := by
  have haux (i) (hi : i ∈ Ioc 0 L) :
      rt (cutoff L T i)^3 ≤
        4 * rt L^3 * (rt i - rt ((i-1:ℕ):ℝ)) := by
    have h1 := mem_Ioc.mp hi
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast h1.1
    have h2 : (cutoff L T i:ℝ)*i ≤ L := by
      exact_mod_cast (show cutoff L T i*i ≤ L by
        rw [mul_comm]; exact (Nat.mul_le_mul_left _ (min_le_right ..)).trans (Nat.mul_div_le ..))
    have h3 := rt_mono h2
    rw [rt_mul (by positivity)] at h3
    have h4 := fourth_interval ((i-1:ℕ):ℝ) (i:ℝ) (by positivity) (by exact_mod_cast Nat.sub_le _ _)
    rw [Nat.cast_sub h1.1,Nat.cast_one,sub_sub_cancel] at h4
    have h5 := rt_mono (show ((i-1:ℕ):ℝ) ≤ i by exact_mod_cast Nat.sub_le _ _)
    rw [Nat.cast_sub h1.1,Nat.cast_one] at h5
    rw [Nat.cast_sub h1.1,Nat.cast_one]
    have h6 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (rt_nn (cutoff L T i)) 3)
    have h7 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (rt_nn _) (rt_nn _)) h3 3)
      (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sub_nonneg.mpr h5))
    linarith only [h6,h7]
  have h := sum_le_sum haux
  rw [← mul_sum, range_telescope (fun i => rt i),Nat.cast_zero,
    show rt 0 = 0 by simp [rt],sub_zero] at h
  exact h.trans_eq (by linear_combination 4 * (rt_four (x:=(L:ℝ)) (by positivity)))

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def subPrimes (S : Finset ℕ) (i : ℕ) := S.filter (· ≤ i)

def costAt (S : Finset ℕ) (i : ℕ) (u : ZMod (period p)) : ℝ :=
  ceilingWave (subPrimes S i) i u

def score (S : Finset ℕ) (T L : ℕ) (d : (ZMod (period p))ˣ) : ℝ :=
  ∑ r ∈ Ioc 0 L, costAt S (cutoff L T r) (d.val * (r:ZMod (period p)))

lemma score_nn (S : Finset ℕ) (T L : ℕ) (d : (ZMod (period p))ˣ) :
    0 ≤ score S T L d := sum_nonneg fun _ _ => (ceiling_bounds ..).1

lemma average_bin {S : Finset ℕ} {T : ℕ} (h : ample p T)
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (L : ℕ) (i : ℕ) (hi : i ∈ Ioc 0 T) :
    ∑ r ∈ (Ioc 0 L).filter (fun j => cutoff L T j = i),
        orbit (costAt (p:=p) S (cutoff L T r)) r ≤
      (∑ r ∈ (Ioc 0 L).filter (fun j => cutoff L T j = i),
        phi (period p) * (4*√(p:ℝ)*rt (cutoff L T r)^3)) +
      phi (period p) * (2*loss (period p)*(2*√(p:ℝ)*T)) := by
  have hle := (mem_Ioc.mp hi).2
  have hh (r) (hr : r ∈ (Ioc 0 L).filter (fun j => cutoff L T j = i)) :
      cutoff L T r = i := (mem_filter.mp hr).2
  rw [sum_congr rfl (fun j hj => congrArg (fun k => orbit (costAt (p:=p) S k) j) (hh j hj)),
    sum_congr (f:=fun r => phi (period p) * (4*√(p:ℝ)*rt (cutoff L T r)^3)) rfl
      (fun j hj => congrArg (fun k : ℕ => phi (period p) * (4*√(p:ℝ)*rt k^3)) (hh j hj))]
  obtain ⟨l,r,hl,e⟩ := bins L T i hi
  rw [e,sum_const,nsmul_eq_mul]
  have hb (u : ZMod (period p)) : |costAt S i u| ≤ 2*√(p:ℝ)*T := by
    have h1 := ceiling_bounds (subPrimes S i) i u
    unfold costAt
    rw [abs_of_nonneg h1.1]
    exact h1.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))
  have hsub (a) (ha : a ∈ subPrimes S i) : a.Prime ∧ a ≤ i :=
    ⟨(hs _ (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  exact (orbit_interval _ (by positivity) hb (block_mean h hle hsub) hl).trans_eq (by ring)

lemma average_score {S : Finset ℕ} {T : ℕ} (h : ample p T)
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (L : ℕ) :
    ∑ d : (ZMod (period p))ˣ, score S T L d ≤
      phi (period p)*√(p:ℝ)*(16*L + 4*T^2 * loss (period p)) := by
  have ha := sum_le_sum (average_bin h hs L)
  rw [sum_fiberwise_of_maps_to (cut_maps h.1 L), sum_add_distrib,
    sum_fiberwise_of_maps_to (cut_maps h.1 L), sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, ← mul_sum, ← mul_sum] at ha
  unfold score
  rw [sum_comm]
  apply ha.trans
  have h1 := mul_le_mul_of_nonneg_left (cutoff_sum L T)
    (show 0 ≤ phi (period p) * (4*√(p:ℝ)) from mul_nonneg (phi_pos _).le (by positivity))
  linarith only [h1]

theorem choose_unit {S : Finset ℕ} {T : ℕ} (h : ample p T)
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (H : ℕ) (hL : T^2 * loss (period p) ≤ (H:ℝ)) :
    ∃ d : (ZMod (period p))ˣ,
      ∑ L ∈ Ioc 0 H, score S T L d ≤ 20 * H^2 * √(p:ℝ) := by
  have h1 (L) (hL' : L ∈ Ioc 0 H) :
      ∑ d : (ZMod (period p))ˣ, score S T L d ≤ phi (period p)*√(p:ℝ)*(20*H) := by
    refine (average_score h hs L).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (phi_pos _).le (by positivity)))
    have he : (L:ℝ) ≤ H := by exact_mod_cast (mem_Ioc.mp hL').2
    linarith
  have ha := sum_le_sum h1
  rw [sum_comm,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at ha
  by_contra! hno
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun d _ => hno d)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  unfold phi at ha
  linarith

end ShortGaps
end

/-! # VI. Removing the weights on multiples of primes -/

open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def hit (t j : ℕ) : ℝ := if t ∣ j then 1 else 0
def hits (S : Finset ℕ) (j : ℕ) : ℝ := ∑ t ∈ S, hit t j
def loadP (S : Finset ℕ) : ℝ := ∑ t ∈ S, 1/(t:ℝ)

lemma load_nn (S : Finset ℕ) : 0 ≤ loadP S := sum_nonneg fun _ _ => by positivity

lemma many_primes (b : ℝ) : ∃ (T : ℕ) (S : Finset ℕ),
    0 < T ∧ (∀ i ∈ S, i.Prime ∧ i ≤ T) ∧ b < loadP S := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c:=b)
  · intro i
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  intro u
  have h0 := h (u.sup id + 1) (u.filter Nat.Prime) (Nat.succ_pos _)
  simp only [Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter]
  apply h0
  intro i hi
  obtain ⟨hu,hp⟩ := mem_filter.mp hi
  exact ⟨hp,(show i ≤ u.sup id from le_sup (f:=id) hu).trans (Nat.le_succ _)⟩

lemma hit_count (t L : ℕ) : ∑ j ∈ Ioc 0 L, hit t j = ((L/t:ℕ):ℝ) := by
  unfold hit
  rw [sum_boole,Nat.Ioc_filter_dvd_card_eq_div]

lemma hit_up {t : ℕ} (ht : 0 < t) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, hit t j ≤ L*(1/(t:ℝ)) := by
  rw [hit_count,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast Nat.mul_div_le L t

lemma hit_low {t : ℕ} (ht : 0 < t) (L : ℕ) :
    L*(1/(t:ℝ))-1 ≤ ∑ j ∈ Ioc 0 L, hit t j := by
  rw [hit_count,sub_le_iff_le_add,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ L ht).le

lemma hit_pair {t r : ℕ} (ht : Nat.Prime t) (hr : Nat.Prime r) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, hit t j * hit r j ≤ L*(1/(t:ℝ))*(1/(r:ℝ)) +
      (if t=r then L*(1/(t:ℝ)) else 0) := by
  by_cases he : t=r
  · subst r
    have h (j) : hit t j * hit t j = hit t j := by unfold hit; split <;> simp
    simp only [h, ↓reduceIte]
    exact (hit_up ht.pos L).trans (le_add_of_nonneg_left (by positivity))
  rw [if_neg he,add_zero]
  have htr := (Nat.coprime_primes ht hr).mpr he
  have h (j) : hit t j * hit r j = hit (t*r) j := by
    have heq : t*r ∣ j ↔ t ∣ j ∧ r ∣ j :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun h => htr.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hit,heq]
    by_cases ht' : t ∣ j <;> by_cases hr' : r ∣ j <;> simp [ht',hr']
  simp_rw [h]
  exact (hit_up (Nat.mul_pos ht.pos hr.pos) L).trans_eq (by push_cast; ring)

lemma hits_moment {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, (hits S j)^2 ≤ L*loadP S*loadP S + L*loadP S := by
  have aux (t) (ht : t ∈ S) : (∑ j ∈ Ioc 0 L, hit t j * hits S j) ≤
      L*(1/(t:ℝ))*loadP S + L*(1/(t:ℝ)) := by
    unfold hits loadP
    simp_rw [mul_sum]
    rw [sum_comm]
    have h := sum_le_sum (s:=S) (fun r hr => hit_pair (hs _ ht).1 (hs _ hr).1 L)
    rw [sum_add_distrib,sum_ite_eq,if_pos ht] at h
    exact h
  have h := sum_le_sum aux
  rw [sum_comm,sum_add_distrib, ← sum_mul, ← mul_sum] at h
  simp_rw [← sum_mul] at h
  simp only [sq,hits,loadP]
  simpa only [hits, loadP, ← mul_sum] using h

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

lemma hit_variance {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, (loadP S - hits S j)^2 ≤ loadP S * (L+2*T) := by
  have ha : L * loadP S - T ≤ ∑ j ∈ Ioc 0 L, hits S j := by
    have h := sum_le_sum (s:=S) (fun i hi => hit_low (hs _ hi).1.pos L)
    rw [sum_comm (s:=S) (t:=Ioc 0 L),sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      ← mul_sum] at h
    exact le_trans (sub_le_sub_left (show (S.card:ℝ) ≤ T by exact_mod_cast card_primes hs) _) h
  have he (j) : (loadP S - hits S j)^2 =
      loadP S ^2 - (2 * loadP S)*(hits S j) + (hits S j)^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    ← mul_sum]
  have hh := mul_le_mul_of_nonneg_left ha (load_nn S)
  linarith only [hits_moment hs L, hh]

lemma hit_error {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (L : ℕ) :
    ∑ j ∈ Ioc 0 L, |loadP S - hits S j| ≤ √(loadP S) * (L+T) := by
  have h := sq_sum (Ioc 0 L) (fun j => |loadP S - hits S j|)
  simp only [sq_abs,Nat.card_Ioc,Nat.sub_zero] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (hit_variance hs L) (by positivity)).trans ?_)
  rw [mul_pow, Real.sq_sqrt (load_nn S)]
  nlinarith only [mul_nonneg (load_nn S) (sq_nonneg (T:ℝ))]

lemma hit_swap {t : ℕ} (ht : 0 < t) (L : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Ioc 0 L, (hit t j:ℂ)*f j =
      ∑ r ∈ Ioc 0 L, if t ≤ L/r then f (r*t) else 0 := by
  have h (j) : (hit t j:ℂ)*f j = if t ∣ j then f j else 0 := by
    unfold hit; split <;> simp
  simp_rw [h]
  rw [← sum_filter,← sum_filter]
  symm
  apply sum_bij (fun r _ => r*t)
  · intro r hr
    obtain ⟨hh,h1⟩ := mem_filter.mp hr
    have h2 := (mem_Ioc.mp hh).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h2 ht,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le h2).mp h1⟩,dvd_mul_left ..⟩
  · exact fun i _ j _ he => Nat.eq_of_mul_eq_mul_right ht he
  · intro j hj
    obtain ⟨hj,t',h'⟩ := mem_filter.mp hj
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hj
    rw [h'] at hp hl
    have ht' : 0 < t' := Nat.pos_of_mul_pos_left hp
    refine ⟨t',mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht',?_⟩,(Nat.le_div_iff_mul_le ht').mpr hl⟩,?_⟩
    · exact (Nat.le_mul_of_pos_left _ ht).trans hl
    exact (mul_comm ..).trans h'.symm
  · intros; rfl

lemma divisor_swap {S : Finset ℕ} {T : ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T)
    (L : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Ioc 0 L, (hits S j:ℂ)*f j =
      ∑ r ∈ Ioc 0 L, ∑ t ∈ subPrimes S (cutoff L T r), f (r*t) := by
  unfold hits
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm, sum_congr rfl (fun t ht => hit_swap (hs _ ht).1.pos L f),sum_comm]
  apply sum_congr rfl
  intro r _
  unfold subPrimes
  rw [sum_filter]
  refine sum_congr rfl fun t ht => ?_
  simp [cutoff,(hs _ ht).2]

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

omit [NeZero n] in
lemma unit_shift {k : ℕ} (hk : 0 < k) (hk' : k < n) (d : (ZMod n)ˣ) :
    d.val * (k:ZMod n) ≠ 0 := by
  intro h
  have hh := congrArg (fun v => (d⁻¹: (ZMod n)ˣ).val * v) h
  simp only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] at hh
  exact Nat.not_dvd_of_pos_of_lt hk hk' ((ZMod.natCast_eq_zero_iff ..).mp hh)

lemma weighted_prefix {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T)
    (d : (ZMod (period p))ˣ) (z : ℂ) (hz : ‖z‖ = 1)
    (L : ℕ) (hL : L < period p) :
    ‖∑ j ∈ Ioc 0 L, (hits S j:ℂ) * (part d.val j*z^j)‖ ≤ score S T L d := by
  rw [divisor_swap hs L (fun j => part d.val j*z^j)]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro r hr
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hr
  have hh (i) (hi : i ∈ subPrimes S (cutoff L T r)) :
      i.Prime ∧ i ≤ cutoff L T r := ⟨(hs _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hu := unit_shift h1 (h2.trans_lt hL) d
  have hne (i) (hi : i ∈ subPrimes S (cutoff L T r)) :
      d.val * (r:ZMod (period p)) * (i:ZMod (period p)) ≠ 0 := by
    have hl := ((hh i hi).2.trans (min_le_right T (L/r)))
    have hm : r*i ≤ L := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h1).mp hl
    rw [mul_assoc,← Nat.cast_mul]
    exact unit_shift (Nat.mul_pos h1 (hh _ hi).1.pos) (hm.trans_lt hL) d
  have hq := prime_block hh _ hu hne (z^r) (by simp [hz])
  simpa only [costAt,part,Nat.cast_mul,← mul_assoc,pow_mul] using hq

def segment (d : (ZMod (period p))ˣ) (z : ℂ) (L : ℕ) :=
  ∑ j ∈ Ioc 0 L, part d.val j*z^j

lemma prefix_cost {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T)
    (d : (ZMod (period p))ˣ) (z : ℂ) (hz : ‖z‖ = 1)
    (L : ℕ) (hL : L < period p) :
    loadP S * ‖segment d z L‖ ≤
      score S T L d + 2*√(p:ℝ)*(√(loadP S)*(L+T)) := by
  let f (j : ℕ) := part d.val j * z^j
  have hsum : (loadP S:ℂ) * segment d z L =
      (∑ j ∈ Ioc 0 L, (hits S j:ℂ)*f j) +
      (∑ j ∈ Ioc 0 L, ((loadP S-hits S j:ℝ):ℂ)*f j) := by
    unfold segment
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [Complex.ofReal_sub,sub_mul]
    unfold f; ring
  rw [show loadP S * ‖segment d z L‖ = ‖(loadP S:ℂ) * segment d z L‖ by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (load_nn S)],hsum]
  refine (norm_add_le ..).trans (add_le_add (weighted_prefix hs d z hz L hL) ?_)
  have haux (j) (hj : j ∈ Ioc 0 L) :
      ‖((loadP S-hits S j:ℝ):ℂ)*f j‖ ≤ 2*√(p:ℝ)*|loadP S - hits S j| := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold f
    rw [norm_mul,norm_pow,hz,one_pow,mul_one,part]
    have h := W_bound _ (unit_shift h1 (h2.trans_lt hL) d)
    exact le_of_sq_le_sq (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)])
      (by positivity)
  have h := sum_le_sum haux
  rw [← mul_sum] at h
  exact (norm_sum_le ..).trans (h.trans (mul_le_mul_of_nonneg_left (hit_error hs L) (by positivity)))

end ShortGaps
end

/-! # VII. Two geometric sums and the covering property -/

open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

def geom (z : ℂ) (l : ℕ) := ∑ i ∈ range l, z^i

lemma geom_mul (z : ℂ) (l : ℕ) :
    z*geom z l = ∑ i ∈ Ioc 0 l, z^i := by
  induction l with
  | zero => simp [geom]
  | succ l ih =>
    rw [geom, sum_range_succ,mul_add,mul_comm z (z^l),← pow_succ, sum_Ioc_succ_top (by omega),← ih]
    rfl

lemma geom_suc (z : ℂ) (hz : ‖z‖ = 1) (l : ℕ) :
    ‖geom z (l+1)‖^2 = ‖geom z l‖^2 + 1 + 2*(∑ i ∈ Ioc 0 l, z^i).re := by
  have he : geom z (l+1) = z*geom z l + 1 := geom_sum_succ
  rw [he,← Complex.normSq_eq_norm_sq,Complex.normSq_add, Complex.normSq_eq_norm_sq,
    norm_mul,hz,one_mul,Complex.normSq_one,map_one,mul_one,geom_mul]

lemma geom_away (z : ℂ) (hz : ‖z‖ = 1) {h : ℕ}
    (hfar : 4 ≤ (h:ℝ)*‖z-1‖) (L : ℕ) :
    (h:ℝ)*‖geom z L‖^2 ≤ 4 * ∑ j ∈ range h, ‖geom z j‖^2 := by
  have hub (l : ℕ) : ‖z^l-1‖ ≤ 2 := by
    exact (norm_sub_le (z^l) 1).trans (by rw [norm_pow,hz,one_pow,norm_one];norm_num)
  have hg : 2*(geom z h).re ≤ (h:ℝ) := by
    have he : ‖geom z h‖ * ‖z-1‖ ≤ 2 := by
      rw [← norm_mul,geom,geom_sum_mul]; exact hub _
    have hh := mul_le_mul_of_nonneg_left hfar (norm_nonneg (geom z h))
    have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ (h:ℝ) by positivity)
    linarith only [hh,hs,(geom z h).re_le_norm]
  have hl : (h:ℝ) ≤ ∑ j ∈ range h, ‖z^j - 1‖^2 := by
    have e (j : ℕ) : ‖z^j - 1‖^2 = 2 - 2*(z^j).re := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        norm_pow,hz,Complex.normSq_one,map_one,mul_one,one_pow]; ring
    simp_rw [e]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,← Complex.re_sum]
    unfold geom at hg
    linarith
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he : geom z L * (z^j-1) = geom z j * (z^L-1) := by
    unfold geom
    rw [← geom_sum_mul z j, ← geom_sum_mul z L]; ring
  rw [← mul_pow, ← norm_mul, he, norm_mul,mul_pow,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (hub L) 2).trans (by norm_num)) (sq_nonneg _)

def intensity (d : (ZMod (period p))ˣ) (z : ℂ) (J : ℕ) : ℝ :=
  ∑ x : Marks p, ‖geom (wave d.val (mark x)*z) J‖^2

lemma frequency (d : (ZMod (period p))ˣ) (z : ℂ) (L : ℕ) :
    ∑ x : Marks p, ∑ j ∈ Ioc 0 L, (wave d.val (mark x)*z)^j = segment d z L := by
  rw [sum_comm,segment]
  refine sum_congr rfl fun j _ => ?_
  rw [part,W,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow,wave,wave,show d.val * (j:ZMod (period p)) * mark x =
    j • (d.val*mark x) by rw [nsmul_eq_mul];ring, map_nsmul_eq_pow]

lemma intensity_next (d : (ZMod (period p))ˣ) (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
    intensity d z (L+1) = intensity d z L + ((p-1:ℕ):ℝ) + 2*(segment d z L).re := by
  unfold intensity
  simp_rw [fun x => geom_suc (wave d.val (mark x)*z) (by rw [norm_mul,wave_unit,hz,mul_one]) L]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,index_card,
    ← mul_sum, ← Complex.re_sum, frequency]

lemma intensity_error (d : (ZMod (period p))ˣ) (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
    |intensity d z L - ((p-1:ℕ):ℝ)*L| ≤
      2 * (∑ i ∈ range L, ‖segment d z i‖) := by
  induction L with
  | zero => simp [intensity,geom]
  | succ L ih =>
    rw [intensity_next d z hz, Nat.cast_succ,sum_range_succ, abs_le]
    have hl := abs_le.mp ih
    have he := abs_le.mp (Complex.abs_re_le_norm (segment d z L))
    constructor <;> linarith

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

lemma segment_range (d : (ZMod (period p))ˣ) (z : ℂ) {J H : ℕ} (h : J ≤ H) :
    (∑ i ∈ range J, ‖segment d z i‖) ≤ ∑ i ∈ Ioc 0 H, ‖segment d z i‖ := by
  have h1 : Ioc 0 H = (range (H+1)).erase 0 := by
    ext i; rw [mem_Ioc,mem_erase,mem_range]; omega
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i => ‖segment d z i‖)
    (range_mono (h.trans (Nat.le_succ _))) (fun _ _ _ => norm_nonneg _)
  rw [← add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ H)),
    show segment d z 0 = 0 by simp [segment], norm_zero,zero_add, ← h1] at h2
  exact h2

lemma net_error {S : Finset ℕ} {T H : ℕ}
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (d : (ZMod (period p))ˣ)
    (hscore : ∑ L ∈ Ioc 0 H, score S T L d ≤ 20 * H^2 * √(p:ℝ))
    (ht : T ≤ H) (hh : H < period p)
    (z : ℂ) (hz : ‖z‖ = 1) {J : ℕ} (hj : J ≤ H) :
    loadP S * |intensity d z J - ((p-1:ℕ):ℝ)*J| ≤
      (40+8*√(loadP S))*(H:ℝ)^2*√(p:ℝ) := by
  have ht' : (T:ℝ) ≤ H := by exact_mod_cast ht
  have haux (i) (hi : i ∈ Ioc 0 H) :
      loadP S * ‖segment d z i‖ ≤
        score S T i d + 2*√(p:ℝ)*(√(loadP S)*(H+H:ℝ)) := by
    have hi' := (mem_Ioc.mp hi).2
    apply (prefix_cost hs d z hz i (hi'.trans_lt hh)).trans
    gcongr
  have h := sum_le_sum haux
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,Nat.card_Ioc, Nat.sub_zero] at h
  have h1 := mul_le_mul_of_nonneg_left
    ((intensity_error d z hz J).trans (mul_le_mul_of_nonneg_left (segment_range d z hj)
      (show (0:ℝ) ≤ 2 by norm_num))) (load_nn S)
  linarith only [h1,h,hscore]

lemma uniform_error {S : Finset ℕ} {T B h : ℕ}
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (d : (ZMod (period p))ˣ)
    (hscore : ∑ L ∈ Ioc 0 (32*h), score S T L d ≤ 20 * (32*h:ℝ)^2 * √(p:ℝ))
    (ht : T ≤ 32*h) (hh : 32*h < period p)
    (hb : 1 ≤ B) (hhb : (h:ℝ) ≤ B*√(p:ℝ)) (hM : 100000*(B:ℝ) ≤ √(loadP S))
    (z : ℂ) (hz : ‖z‖ = 1) {J : ℕ} (hj : J ≤ 32*h) :
    |intensity d z J - ((p-1:ℕ):ℝ)*J| ≤ ((p-1:ℕ):ℝ)*h := by
  have h0 := net_error hs d (H:=32*h) (by push_cast; exact hscore) ht hh z hz hj
  rw [Nat.cast_mul,Nat.cast_ofNat] at h0
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast hb
  have h2 : 1 ≤ √(loadP S) := by linarith
  have h3 : (p:ℝ) ≤ 2 * ((p-1:ℕ):ℝ) := by
    exact_mod_cast (show p ≤ 2*(p-1) by have := (Fact.out : p.Prime).one_lt; omega)
  have h4 : (h:ℝ)*√(p:ℝ) ≤ B*p := by
    apply (mul_le_mul_of_nonneg_right hhb (Real.sqrt_nonneg _)).trans
    rw [mul_assoc,← sq, Real.sq_sqrt (by positivity)]
  have h5 : 49152*((h:ℝ)*√(p:ℝ)) ≤ √(loadP S)*((p-1:ℕ):ℝ) := by
    have h6 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ B by positivity)
    have h7 := mul_le_mul_of_nonneg_right hM (show (0:ℝ) ≤ ((p-1:ℕ):ℝ) by positivity)
    linarith only [h6,h7,h4, show 0 ≤ (B:ℝ)*((p-1:ℕ):ℝ) by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < loadP S by
    nlinarith [Real.sq_sqrt (load_nn S)])
  apply h0.trans
  calc
    _ ≤ (48*√(loadP S))*(32*h:ℝ)^2*√(p:ℝ) := by gcongr; linarith
    _ = 49152*((h:ℝ)*√(p:ℝ)) * (√(loadP S)*h) := by ring
    _ ≤ (√(loadP S)*((p-1:ℕ):ℝ)) * (√(loadP S)*h) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by linear_combination ((p-1:ℕ):ℝ)*h * Real.sq_sqrt (load_nn S)

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

lemma must_hit (d : (ZMod (period p))ˣ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ℕ) (hh : 0 < h)
    (hgood : ∀ j ≤ 32*h, |intensity d z j - ((p-1:ℕ):ℝ)*j| ≤ ((p-1:ℕ):ℝ)*h) :
    ∃ x : Marks p, (h:ℝ)*‖wave d.val (mark x)*z-1‖ < 4 := by
  by_contra! ha
  have h1 (x : Marks p) :=
    geom_away (wave d.val (mark x)*z) (by rw [norm_mul,wave_unit,hz,mul_one]) (h:=h)
      (ha x) (32*h)
  have h2 := sum_le_sum (s:=univ) (fun x _ => h1 x)
  rw [← mul_sum,← mul_sum,sum_comm (s:=univ) (t:=range h)] at h2
  change (h:ℝ)*intensity d z (32*h) ≤ 4 * ∑ j ∈ range h, intensity d z j at h2
  have h3 (j) (hj : j ∈ range h) : intensity d z j ≤ 2*((p-1:ℕ):ℝ)*h := by
    have ht := (mem_range.mp hj).le
    have hu := (abs_le.mp (hgood j (by omega))).2
    have he := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ h by exact_mod_cast ht)
      (show 0 ≤ ((p-1:ℕ):ℝ) by positivity)
    linarith
  have h4 := sum_le_sum h3
  rw [sum_const,card_range,nsmul_eq_mul] at h4
  have h5 := (abs_le.mp (hgood _ le_rfl)).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at h5
  have hp : 0 < p-1 := by have := (Fact.out : p.Prime).one_lt;omega
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (h:ℝ) by positivity)
  linarith only [h2,h4,h6,show 0 < ((p-1:ℕ):ℝ)*(h:ℝ)^2 by positivity]

def densePhase (d : (ZMod (period p))ˣ) (h : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∃ x : Marks p, (h:ℝ)*‖wave d.val (mark x)*z-1‖ < 4

lemma phase_criterion {S : Finset ℕ} {T B h : ℕ} (hb : 1 ≤ B)
    (hs : ∀ i ∈ S, i.Prime ∧ i ≤ T) (hM : 100000*(B:ℝ) ≤ √(loadP S))
    (ha : ample p T) (ht : T ≤ 32*h) (hh : 32*h < period p)
    (hhb : (h:ℝ) ≤ B*√(p:ℝ)) (hloss : T^2 * loss (period p) ≤ (32*h:ℝ)) :
    ∃ d : (ZMod (period p))ˣ, densePhase d h := by
  obtain ⟨d,hd⟩ := choose_unit ha hs (32*h) (by push_cast;exact hloss)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  refine ⟨d,fun z hz => must_hit d z hz h (by have := ha.1;omega) ?_⟩
  exact fun _ hj => uniform_error hs d hd ht hh hb hhb hM z hz hj

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

lemma eventual_ample (T : ℕ) (hT : 0 < T) :
    ∃ N, ∀ p : ℕ, N ≤ p → ample p T := by
  let f (m : ℕ) := m*cost m (precision T) + m*precision T
  let U := (range (2*T+1)).sup f
  refine ⟨U + precision T + 2*T + 1, fun p hp => ⟨hT,by omega,by omega,?_⟩⟩
  intro m hm
  have h : m*cost m (precision T) + m*precision T ≤ U :=
    le_sup (f:=f) (mem_range.mpr (by omega : m < 2*T+1))
  omega

lemma root_orders (p : ℕ) (hp : 2 ≤ p) :
    ((p-1).sqrt:ℝ) ≤ √(p:ℝ) ∧ p ≤ 4*(p-1).sqrt^2 := by
  have hp' : 0 < (p-1).sqrt := Nat.sqrt_pos.mpr (by omega)
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast ((Nat.sqrt_le' (p-1)).trans (Nat.sub_le _ 1)))
  · have h := Nat.lt_succ_sqrt' (p-1)
    rw [Nat.succ_eq_add_one] at h
    have hl : p ≤ ((p-1).sqrt+1)^2 := by omega
    nlinarith

lemma eventual_loss (T : ℕ) :
    ∃ N : ℕ, ∀ p ≥ N, p ≥ 2 → (T:ℝ)^2*loss (period p) ≤ √(p:ℝ) := by
  obtain ⟨C,hC⟩ := control_loss
  refine ⟨T^12*C, fun p hp hp' => ?_⟩
  have h1 := hC (period p) (Nat.mul_ne_zero (by omega) (by omega))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (per_upper p) (by positivity))
  have h3 : (T:ℝ)^12*C ≤ p := by exact_mod_cast hp
  have h4 : ((T:ℝ)^2*loss (period p))^6 ≤ (√(p:ℝ))^6 := by
    rw [mul_pow, ← pow_mul, show (2:ℕ)*6 = 12 by decide,
      show (√(p:ℝ))^6 = (p:ℝ)^3 by
        rw [show (6:ℕ)=2*3 by decide,pow_mul, Real.sq_sqrt (by positivity)]]
    exact (mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ T^12 by positivity)).trans (by
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring))
  by_contra! h
  exact (not_lt_of_ge h4) (pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide))

theorem eventual_phase {B : ℕ} (hb : 1 ≤ B) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime],
      ∃ d : (ZMod (period p))ˣ, densePhase d (B * (p-1).sqrt) := by
  obtain ⟨T,S,hT,hs,hM⟩ := many_primes ((100000*(B:ℝ))^2)
  obtain ⟨N,hN⟩ := eventual_ample T hT
  obtain ⟨M,hM'⟩ := eventual_loss T
  refine ⟨N+M+T*T+32*B+2, ?_⟩
  intro p hp hprime
  have hrt := root_orders p (by omega)
  have hg : T ≤ (p-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hh : 32*(B*(p-1).sqrt) < period p := by
    rw [period,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hh' : (p-1).sqrt ≤ B*(p-1).sqrt := Nat.le_mul_of_pos_left _ hb
  refine phase_criterion hb hs (Real.le_sqrt_of_sq_le hM.le) (hN _ (by omega)) (by omega) hh ?_ ?_
  · rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hrt.1 (by positivity)
  apply (hM' p (by omega) (by omega)).trans
  have h1 : √(p:ℝ) ≤ 2*((p-1).sqrt:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast hrt.2
  exact h1.trans (by exact_mod_cast (show 2*(p-1).sqrt ≤ 32*(B*(p-1).sqrt) by omega))

end ShortGaps
end

/-! # VIII. Integer marks and the failure of a positive gap constant -/

open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

open Real in
lemma chord_floor {x t : ℝ} (ht : 0 ≤ t) (h : t ≤ x) (h' : x+t ≤ 1) :
    4*t ≤ ‖Complex.exp (Complex.I * ((2 * π * x:ℝ):ℂ)) - 1‖ := by
  have hm (y : ℝ) (hy : t ≤ y) (hy' : y ≤ 1/2) : 2*t ≤ Real.sin (π*y) := by
    have h1 := Real.le_sin_mul (x:=2*y) (by linarith) (by linarith)
    rw [show π/2*(2*y) = π*y by ring] at h1
    linarith
  have hl : 2*t ≤ Real.sin (π*x) := by
    rcases le_total x (1/2) with hx|hx
    · exact hm x h hx
    have he := hm (1-x) (by linarith) (by linarith)
    rwa [show π*(1-x) = π-π*x by ring, Real.sin_pi_sub] at he
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,show 2*π*x/2 = π*x by ring]
  exact (show 4*t ≤ 2*Real.sin (π*x) by linarith).trans (le_abs_self _)

lemma lower_chord (g : ZMod n) (r : ℕ) (h : r ≤ g.val) (h' : g.val+r ≤ n) :
    4 * ((r:ℝ)/n) ≤ ‖ZMod.stdAddChar g - 1‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h1 := chord_floor (x:=(g.val:ℝ)/n) (t:=(r:ℝ)/n) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast h) hn.le)
    (by rw [← add_div,div_le_iff₀ hn,one_mul];exact_mod_cast h')
  rw [ZMod.stdAddChar_apply]
  have hh := ZMod.toCircle_natCast (N:=n) g.val
  rw [ZMod.natCast_zmod_val] at hh
  rw [hh]
  have he : 2*(Real.pi:ℂ)*Complex.I*g.val/n =
      Complex.I*((2*Real.pi*((g.val:ℝ)/n):ℝ):ℂ) := by push_cast; ring
  rwa [he]

lemma chord_bound (u v : ZMod n) (r : ℕ) (h : v.val+r ≤ u.val)
    (h' : u.val-v.val+r ≤ n) :
    4 * ((r:ℝ)/n) ≤ ‖ZMod.stdAddChar (u-v) - 1‖ := by
  apply lower_chord
  · rw [ZMod.val_sub (by omega)];omega
  rwa [ZMod.val_sub (by omega)]

lemma chord_flip (u v : ZMod n) :
    ‖ZMod.stdAddChar (u-v) - 1‖ = ‖ZMod.stdAddChar (v-u) - 1‖ := by
  have h : ZMod.stdAddChar (u-v) = conj (ZMod.stdAddChar (v-u)) := by
    rw [← neg_sub v u,map_neg_eq_inv,ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [h,← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj,map_one]

lemma middle_bound {a b : ℕ} (hab : a < b) (hb : b < n) (u : ZMod n)
    (he : u.val ≤ a ∨ b ≤ u.val) :
    4 * ((((b-a)/2:ℕ):ℝ)/n) ≤
      ‖ZMod.stdAddChar (u-((a+(b-a)/2:ℕ):ZMod n))-1‖ := by
  have hc := ZMod.val_natCast_of_lt (show a+(b-a)/2 < n by omega)
  have hu := u.val_lt
  rcases he with he|he
  · rw [chord_flip]
    apply chord_bound <;> omega
  apply chord_bound <;> omega

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

/-- Distinct ordered pairs of marks have distinct nonzero differences. -/
def Ruler (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → a+d=c+b → a=c ∧ b=d

/-- Every internal gap between consecutive marks is strictly below the given scale. -/
def Small (A : Finset ℕ) (t : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ x ∈ A, x ≤ a ∨ b ≤ x) → (b:ℝ)-a < t

def liftMark (d : (ZMod (period p))ˣ) (v : ZMod (period p)) (x : Marks p) : ℕ :=
  (d.val * mark x + v).val

def actual (d : (ZMod (period p))ˣ) (v : ZMod (period p)) :=
  univ.image (liftMark d v)

lemma total_marks (d : (ZMod (period p))ˣ) (v : ZMod (period p)) :
    (actual d v).card = p-1 := by
  have hi : Function.Injective (liftMark d v) := by
    intro x y h
    exact mark_inj (d.mulLeft.injective (add_right_cancel (ZMod.val_injective _ h)))
  rw [actual, card_image_of_injective _ hi, card_univ, index_card]

lemma ruler_marks (d : (ZMod (period p))ˣ) (v : ZMod (period p)) :
    Ruler (actual d v) := by
  intro a ha b hb c hc e he hne hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  obtain ⟨w,_,rfl⟩ := mem_image.mp he
  have h := congrArg (fun n : ℕ => (n:ZMod (period p))) hs
  simp only [Nat.cast_add, liftMark,ZMod.natCast_zmod_val] at h
  have hh : mark x - mark y = mark z - mark w := by
    apply d.mulLeft.injective
    change d.val * _ = d.val * _
    linear_combination h
  obtain ⟨rfl,rfl⟩ := mark_sidon (fun hxy => hne (congrArg (liftMark d v) hxy)) hh
  exact ⟨rfl,rfl⟩

lemma choose_cut (d : (ZMod (period p))ˣ) :
    ∃ v, ∀ j ∈ actual d v, j < (p-1)^2 := by
  let S := (univ : Finset (Marks p)) ×ˢ Ico ((p-1)^2) (period p)
  let f (x : Marks p × ℕ) := (x.2:ZMod (period p)) - d.val * mark x.1
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : period p = (p-1)^2 + (p-1) := by
    rw [period,sq,← Nat.succ_mul,show (p-1).succ=p by omega]
  have hcard : (S.image f).card < Fintype.card (ZMod (period p)) := by
    apply lt_of_le_of_lt card_image_le
    unfold S
    rw [ZMod.card,card_product,card_univ,index_card,Nat.card_Ico,h1,
      Nat.add_sub_cancel_left,← sq]
    omega
  have hcard' : (S.image f).card < (univ : Finset (ZMod (period p))).card := by
    rwa [card_univ]
  obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card hcard'
  refine ⟨v,?_⟩
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  by_contra! hj
  apply hv.2
  refine mem_image.mpr ⟨(x,liftMark d v x),mem_product.mpr
    ⟨mem_univ _, mem_Ico.mpr ⟨hj,ZMod.val_lt _⟩⟩, ?_⟩
  simp [f,liftMark]

lemma nearby {d : (ZMod (period p))ˣ} {h : ℕ} (hd : densePhase d h)
    (v : ZMod (period p)) {a b : ℕ}
    (hb : b ∈ actual d v) (hab : a < b) (he : ∀ x ∈ actual d v, x ≤ a ∨ b ≤ x) :
    h*((b-a)/2) < period p := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  let b := liftMark d v y
  let c := a+(b-a)/2
  obtain ⟨x,hx⟩ := hd (ZMod.stdAddChar (v-(c:ZMod (period p))))
    (by rw [ZMod.stdAddChar_apply,Circle.norm_coe])
  rw [wave,← AddChar.map_add_eq_mul,← add_sub_assoc] at hx
  have he' := he _ (mem_image_of_mem _ (mem_univ x))
  have hc := middle_bound (n:=period p) hab (ZMod.val_lt _) (d.val * mark x + v) he'
  have hn : 0 < (period p:ℝ) := by exact_mod_cast NeZero.pos (period p)
  have hs := (mul_le_mul_of_nonneg_left hc (show 0 ≤ (h:ℝ) by positivity)).trans_lt hx
  have hh : (h:ℝ) * (((b-a)/2:ℕ):ℝ) / period p < 1 := by
    rw [mul_div_assoc]
    change (h:ℝ) * (4 * ((((b-a)/2:ℕ):ℝ)/period p)) < 4 at hs
    linarith
  rw [div_lt_iff₀ hn,one_mul] at hh
  exact_mod_cast hh

end ShortGaps
end


open scoped ComplexConjugate
noncomputable section
namespace ShortGaps
open AddChar Finset

variable {n : ℕ} [NeZero n]
variable {p : ℕ} [Fact p.Prime]

lemma convert_gap {r p g : ℕ} (hp : 2 ≤ p) (hs : 2*r ≤ p-1)
    (h : (16*r*(p-1).sqrt)*(g/2) < period p) :
    r*g < (p-1)*(p-1).sqrt := by
  have hh := (root_orders p hp).2
  have hn := Nat.sqrt_pos.mpr (show 0 < p-1 by omega)
  have hh' := h.trans_le (Nat.mul_le_mul_right (p-1) hh)
  have h2 : 4*(4*(r*(g/2)))*(p-1).sqrt < 4*((p-1)*(p-1).sqrt)*(p-1).sqrt := by
    calc
      _ = 16*r*(p-1).sqrt*(g/2) := by ring
      _ < (4*(p-1).sqrt^2)*(p-1) := hh'
      _ = _ := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  have h4 := Nat.le_mul_of_pos_right (p-1) hn
  have h5 := Nat.mul_le_mul_left r (show g ≤ 2*(g/2)+1 by omega)
  nlinarith

lemma convert_scale {r p g : ℕ} {ε : ℝ}
    (hr : 0 < r) (he : 1 ≤ (r:ℝ)*ε) (h : r*g < (p-1)*(p-1).sqrt) :
    (g:ℝ) < ε * ((p-1:ℕ):ℝ) * √((p-1:ℕ):ℝ) := by
  have hl : ((p-1).sqrt:ℝ) ≤ √((p-1:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' (p-1))
  have h1 : (r:ℝ)*g < ((p-1:ℕ):ℝ)*((p-1).sqrt:ℝ) := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (r:ℝ))
  refine h1.trans_le ?_
  calc
    _ ≤ ((p-1:ℕ):ℝ)*√((p-1:ℕ):ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (r*ε)*(((p-1:ℕ):ℝ)*√((p-1:ℕ):ℝ)) := le_mul_of_one_le_left (by positivity) he
    _ = _ := by ring

/-- A translate of a unit dilate of Ruzsa's modular Sidon set works at each sufficiently
large prime. The scale is measured using the actual number of marks. -/
theorem dilated_sets {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ [Fact p.Prime],
    ∃ (d : (ZMod (period p))ˣ) (v : ZMod (period p)),
      (actual d v).card = p-1 ∧ (∀ x ∈ actual d v, x < (p-1)^2) ∧
      Ruler (actual d v) ∧ Small (actual d v) (ε*((p-1:ℕ):ℝ)*√((p-1:ℕ):ℝ)) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  have hl := ((div_lt_iff₀ hε).mp hr).le
  obtain ⟨N,hN⟩ := eventual_phase (B:=16*r) (by omega)
  refine ⟨N+2*r+2, fun p hp _ => ?_⟩
  obtain ⟨d,hd⟩ := hN p (by omega)
  obtain ⟨v,hv⟩ := choose_cut d
  refine ⟨d,v,total_marks d v,hv,ruler_marks d v,?_⟩
  intro a _ b hb hab he
  have hg := nearby hd v hb hab he
  rw [← Nat.cast_sub hab.le]
  exact convert_scale hr0 hl (convert_gap (by omega) (by omega) hg)

/-- For every fixed positive constant, the largest internal gap can be made smaller
than that constant times the three-halves power of the number of marks. -/
theorem prime_orders {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
    ∃ A : Finset ℕ, A.card = p-1 ∧ (∀ x ∈ A, x < A.card^2) ∧ Ruler A ∧
      Small A (ε * A.card * √(A.card:ℝ)) := by
  obtain ⟨N,hN⟩ := dilated_sets hε
  refine ⟨N,fun p hp hprime => ?_⟩
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨d,v,hc,hb,hr,hs⟩ := hN p hp
  refine ⟨actual d v,hc,?_⟩
  rw [hc]
  exact ⟨hb,hr,hs⟩

theorem small_gaps {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ A : Finset ℕ, K ≤ A.card ∧ (∀ x ∈ A, x < A.card^2) ∧ Ruler A ∧
      Small A (ε * A.card * √(A.card:ℝ)) := by
  obtain ⟨N,hN⟩ := prime_orders hε
  obtain ⟨p,hp,ht⟩ := Nat.exists_infinite_primes (N+K+2)
  obtain ⟨A,ha,hh⟩ := hN p (by omega) ht
  exact ⟨A, by omega, hh⟩

/-- Negation of the eventual positive lower bound at γ = 1, b = 0.
A lower bound with a little-o error would give such a bound by halving the constant. -/
theorem no_gap_constant :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ A : Finset ℕ, K ≤ A.card →
      (∀ x ∈ A, x < A.card^2) → Ruler A →
      ∃ a ∈ A, ∃ b ∈ A, a < b ∧ (∀ x ∈ A, x ≤ a ∨ b ≤ x) ∧
        c * A.card * √(A.card:ℝ) ≤ (b:ℝ) - a := by
  rintro ⟨c,hc,K,h⟩
  obtain ⟨A,hA,hm,hr,hs⟩ := small_gaps hc K
  obtain ⟨a,ha,b,hb,hab,he,hl⟩ := h A hA hm hr
  exact (not_lt_of_ge hl) (hs a ha b hb hab he)

end ShortGaps
end

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∃ A : Finset ℕ, A.card = p-1 ∧ (∀ x ∈ A, x < A.card^2) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → a+d=c+b → a=c ∧ b=d) ∧
      ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ x ∈ A, x ≤ a ∨ b ≤ x) →
        (b:ℝ)-a < ε * A.card * Real.sqrt (A.card:ℝ) := by
  intro ε hε
  exact ShortGaps.prime_orders hε
