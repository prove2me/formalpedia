-- Prove2me | solution 1 for P06CnfExactCoverTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:21:30.616958+00:00
-- url     : https://prove2.me/submissions/33537c9e-7aa3-413a-aff6-98613a78e904

import Definitions.hex_67.hex_db.Def_P06CnfExactCover


/-!
A Boolean-cube degree obstruction over `F₂`. This is an auxiliary theorem
for the P06 chain lower bound, not a completed IPS lower bound.
-/

namespace BooleanCubeDegree

open MvPolynomial
open scoped BigOperators















































end BooleanCubeDegree

namespace SinglePointIPS

open MvPolynomial BooleanCubeDegree
open scoped BigOperators

















end SinglePointIPS

namespace TransitiveChainLower

open MvPolynomial BooleanCubeDegree
open scoped BigOperators

abbrev Var {h : ℕ} (len : Fin h → ℕ) := Option (Σ i : Fin h, Fin (len i))

inductive Slot {h : ℕ} (len : Fin h → ℕ)
  | sink
  | sinkUnit
  | edge (i : Fin h) (j : Fin (len i))
  | boolean (v : Var len)
  deriving DecidableEq



































































end TransitiveChainLower



/-!
Finite counting lemmas for the reported X3C-to-source-degree reduction.
These do not formalize the CNF construction, its degree characterization,
Laurent cancellation, a Turing reduction, or NP-completeness.
-/

namespace X3CCountingAux

open scoped BigOperators

variable {U T : Type*} [Fintype U] [Fintype T] [DecidableEq U]

/-- Multiplicity-weighted coverage of one universe element. -/
def coverage (sets : T → Finset U) (count : T → ℕ) (u : U) : ℕ :=
  ∑ t : T, if u ∈ sets t then count t else 0

/-- Double counting counts each selected triple once at each element. -/
theorem sum_coverage (sets : T → Finset U) (count : T → ℕ) :
    (∑ u : U, coverage sets count u) =
      ∑ t : T, (sets t).card * count t := by
  classical
  unfold coverage
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [← Finset.sum_filter]

/-- Constant coverage `c` on `3q` elements requires exactly `q*c`
weighted triples. -/
theorem weighted_triples_of_constant_cover (sets : T → Finset U) (count : T → ℕ)
    (q c : ℕ) (huniv : Fintype.card U = 3 * q)
    (htriple : ∀ t, (sets t).card = 3)
    (hcover : ∀ u, coverage sets count u = c) :
    (∑ t : T, count t) = q * c := by
  classical
  have hleft : (∑ u : U, coverage sets count u) = (3 * q) * c := by
    simp [hcover, huniv]
  have hright : (∑ u : U, coverage sets count u) = 3 * (∑ t : T, count t) := by
    rw [sum_coverage]
    simp only [htriple, ← Finset.mul_sum]
  have hh : 3 * (∑ t : T, count t) = 3 * (q * c) := by
    calc
      3 * (∑ t : T, count t) = (3 * q) * c := hright.symm.trans hleft
      _ = 3 * (q * c) := by ring
  omega



/-- A triple's multiplicity contributes to the coverage of each element in it. -/
theorem count_le_coverage (sets : T → Finset U) (count : T → ℕ)
    (t : T) (u : U) (hu : u ∈ sets t) : count t ≤ coverage sets count u := by
  classical
  have hle : (if u ∈ sets t then count t else 0) ≤ coverage sets count u := by
    unfold coverage
    exact Finset.single_le_sum
      (f := fun j : T => if u ∈ sets j then count j else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ t)
  simpa [hu] using hle

/-- In a cover of multiplicity one, every nonempty triple has weight at most one. -/
theorem count_le_one (sets : T → Finset U) (count : T → ℕ)
    (htriple : ∀ t, (sets t).card = 3)
    (hcover : ∀ u, coverage sets count u = 1) (t : T) : count t ≤ 1 := by
  classical
  have hne : (sets t).Nonempty := by
    apply Finset.card_pos.mp
    rw [htriple t]
    decide
  obtain ⟨u, hu⟩ := hne
  simpa [hcover u] using count_le_coverage sets count t u hu

/-- Positive weights select a genuine exact cover: every element occurs in
exactly one selected triple. -/
theorem support_is_exact_cover (sets : T → Finset U) (count : T → ℕ)
    (htriple : ∀ t, (sets t).card = 3)
    (hcover : ∀ u, coverage sets count u = 1) :
    ∀ u, ((Finset.univ : Finset T).filter
      (fun t => count t = 1 ∧ u ∈ sets t)).card = 1 := by
  classical
  intro u
  have heq : coverage sets count u =
      ((Finset.univ : Finset T).filter
        (fun t => count t = 1 ∧ u ∈ sets t)).card := by
    calc
      coverage sets count u =
          ∑ t : T, if count t = 1 ∧ u ∈ sets t then 1 else 0 := by
        unfold coverage
        apply Finset.sum_congr rfl
        intro t _
        have hc := count_le_one sets count htriple hcover t
        by_cases hu : u ∈ sets t <;> by_cases ht : count t = 1 <;>
          simp [hu, ht] <;> omega
      _ = ((Finset.univ : Finset T).filter
          (fun t => count t = 1 ∧ u ∈ sets t)).card := by
        simp [← Finset.sum_filter]
  rw [hcover u] at heq
  exact heq.symm













/-- Count decreasing positions, rather than the sizes of the decreases. -/
def strictLinearDrops {n : ℕ} (v : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i : Fin n, if v i.succ < v i.castSucc then 1 else 0

def strictWrapDrop {n : ℕ} (v : Fin (n + 1) → ℕ) : ℕ :=
  if v 0 < v (Fin.last n) then 1 else 0

def strictTerminalDrop {n : ℕ} (v : Fin (n + 1) → ℕ) : ℕ :=
  if 0 < v (Fin.last n) then 1 else 0

/-- A nonconstant cyclic vector has an actual decreasing position. -/
theorem strict_cyclic_drop_positive {n : ℕ} (v : Fin (n + 1) → ℕ)
    (hnc : ∃ i, v i ≠ v 0) :
    1 ≤ strictLinearDrops v + strictWrapDrop v := by
  classical
  by_contra hn
  have hlinear : strictLinearDrops v = 0 := by omega
  have hwrap : strictWrapDrop v = 0 := by omega
  have hmono : Monotone v := Fin.monotone_iff_le_succ.mpr (by
    intro i
    have hi : (if v i.succ < v i.castSucc then 1 else 0) ≤ strictLinearDrops v := by
      unfold strictLinearDrops
      exact Finset.single_le_sum
        (f := fun j : Fin n => if v j.succ < v j.castSucc then 1 else 0)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    split_ifs at hi <;> omega)
  have hback : v (Fin.last n) ≤ v 0 := by
    unfold strictWrapDrop at hwrap
    split_ifs at hwrap <;> omega
  obtain ⟨i, hi⟩ := hnc
  have hfirst : v 0 ≤ v i := hmono (Fin.zero_le i)
  have hlast : v i ≤ v (Fin.last n) := hmono (Fin.le_last i)
  apply hi
  omega

/-- Number of distinct downward positions in repeated blocks followed by
a terminal zero. -/
def strictRepeatedDrops {n : ℕ} (v : Fin (n + 1) → ℕ) (r : ℕ) : ℕ :=
  r * strictLinearDrops v + (r - 1) * strictWrapDrop v + strictTerminalDrop v

theorem repeated_nonconstant_distinct_drops {n : ℕ} (v : Fin (n + 1) → ℕ)
    (r : ℕ) (hr : 1 ≤ r) (hnc : ∃ i, v i ≠ v 0) :
    r ≤ strictRepeatedDrops v r := by
  have hw : strictWrapDrop v ≤ strictTerminalDrop v := by
    unfold strictWrapDrop strictTerminalDrop
    split_ifs <;> omega
  have hr' : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hdom : r * (strictLinearDrops v + strictWrapDrop v) ≤ strictRepeatedDrops v r := by
    unfold strictRepeatedDrops
    calc
      r * (strictLinearDrops v + strictWrapDrop v) =
          r * strictLinearDrops v + ((r - 1) + 1) * strictWrapDrop v := by
        rw [hr']
        ring
      _ = r * strictLinearDrops v + (r - 1) * strictWrapDrop v + strictWrapDrop v := by ring
      _ ≤ r * strictLinearDrops v + (r - 1) * strictWrapDrop v + strictTerminalDrop v :=
        Nat.add_le_add_left hw _
  have hm := Nat.mul_le_mul_left r (strict_cyclic_drop_positive v hnc)
  simpa using hm.trans hdom

/-- Removing at most `d-m` positions cannot hide a repeated support larger
than twice the degree budget. This counts positions, not exponent mass. -/
theorem distinct_support_survives {α : Type*} [DecidableEq α]
    (support cancelled : Finset α) (r d m : ℕ)
    (hsupport : r ≤ support.card) (hcancel : cancelled.card ≤ d - m)
    (hm : 1 ≤ m) (hr : 2 * d + 1 ≤ r) :
    d ≤ (support \ cancelled).card := by
  have hcard := Finset.card_le_card_sdiff_add_card (s := support) (t := cancelled)
  omega

/-- A block contains one marker and the weighted coverage at every element. -/
def coverageBlock (sets : T → Finset U) (count : T → ℕ) (marker : ℕ)
    (index : Fin (Fintype.card U + 1) ≃ Option U) :
    Fin (Fintype.card U + 1) → ℕ :=
  fun i => match index i with
    | none => marker
    | some u => coverage sets count u







end X3CCountingAux



/-! Over F₂, taking the difference of two constant substitutions on control
variables reduces total degree by at least one. This is a general algebraic
step towards extracting a low-degree Laurent witness from a certificate. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.EvalDifferenceDegree

open scoped BigOperators

abbrev F := ZMod 2
abbrev P (α : Type*) := MvPolynomial α F

noncomputable def images {L C : Type*} (values : C → F) : L ⊕ C → P L :=
  Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (values i))

def localWeight {L C : Type*} (e : (L ⊕ C) →₀ ℕ) : L ⊕ C → ℕ
  | .inl i => e (.inl i)
  | .inr _ => 0

theorem eval_monomial_local_bound {L C : Type*} (values : C → F)
    (e : (L ⊕ C) →₀ ℕ) (c : F) :
    (MvPolynomial.aeval (images values) (MvPolynomial.monomial e c)).totalDegree ≤
      ∑ v ∈ e.support, localWeight e v := by
  classical
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  rw [Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd e.support _).trans ?_
  apply Finset.sum_le_sum
  intro v _
  cases v with
  | inl i =>
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp [images, localWeight]
  | inr i =>
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp [images, localWeight]

theorem local_sum_lt {L C : Type*} (e : (L ⊕ C) →₀ ℕ)
    (h : ∃ i : C, 0 < e (.inr i)) :
    (∑ v ∈ e.support, localWeight e v) < e.sum (fun _ n => n) := by
  classical
  rw [Finsupp.sum]
  apply Finset.sum_lt_sum
  · intro v _
    cases v <;> simp [localWeight]
  · obtain ⟨i, hi⟩ := h
    refine ⟨.inr i, Finsupp.mem_support_iff.mpr (by omega), ?_⟩
    simpa [localWeight] using hi

theorem eval_monomial_eq_of_no_control {L C : Type*} (u v : C → F)
    (e : (L ⊕ C) →₀ ℕ) (c : F) (h : ∀ i : C, e (.inr i) = 0) :
    MvPolynomial.aeval (images u) (MvPolynomial.monomial e c) =
      MvPolynomial.aeval (images v) (MvPolynomial.monomial e c) := by
  classical
  simp only [MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  apply Finset.prod_congr rfl
  intro x hx
  cases x with
  | inl i => rfl
  | inr i =>
    have hn := Finsupp.mem_support_iff.mp hx
    exact (hn (h i)).elim

theorem monomial_difference_degree {L C : Type*} (u v : C → F)
    (e : (L ⊕ C) →₀ ℕ) (c : F) :
    (MvPolynomial.aeval (images u) (MvPolynomial.monomial e c) +
      MvPolynomial.aeval (images v) (MvPolynomial.monomial e c)).totalDegree ≤
        e.sum (fun _ n => n) - 1 := by
  classical
  by_cases hc : ∃ i : C, 0 < e (.inr i)
  · have hl := local_sum_lt e hc
    have hu := eval_monomial_local_bound u e c
    have hv := eval_monomial_local_bound v e c
    have hd := MvPolynomial.totalDegree_add
      (MvPolynomial.aeval (images u) (MvPolynomial.monomial e c))
      (MvPolynomial.aeval (images v) (MvPolynomial.monomial e c))
    exact hd.trans (max_le (by omega) (by omega))
  · have hz : ∀ i : C, e (.inr i) = 0 := by
      intro i
      by_contra hn
      exact hc ⟨i, Nat.pos_of_ne_zero hn⟩
    rw [eval_monomial_eq_of_no_control u v e c hz, CharTwo.add_self_eq_zero]
    simp

/-- Any two constant control assignments give a difference of degree at
most `totalDegree p - 1`; no nonzero-degree hypothesis is needed. -/
theorem evaluation_difference_degree {L C : Type*} (u v : C → F)
    (p : P (L ⊕ C)) :
    (MvPolynomial.aeval (images u) p + MvPolynomial.aeval (images v) p).totalDegree ≤
      p.totalDegree - 1 := by
  classical
  have hu : MvPolynomial.aeval (images u) p = ∑ e ∈ p.support,
      MvPolynomial.aeval (images u) (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  have hv : MvPolynomial.aeval (images v) p = ∑ e ∈ p.support,
      MvPolynomial.aeval (images v) (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hu, hv, ← Finset.sum_add_distrib]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  exact (monomial_difference_degree u v e _).trans
    (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree he) 1)

/-- Replacing the remaining variables after control specialization is the
same as one simultaneous substitution. -/
theorem eval_after_specialization {L C R : Type*} [CommSemiring R] [Algebra F R]
    (values : C → F) (localImages : L → R) (p : P (L ⊕ C)) :
    MvPolynomial.aeval localImages (MvPolynomial.aeval (images values) p) =
      MvPolynomial.aeval (Sum.elim localImages (fun c => algebraMap F R (values c))) p := by
  have hh : (MvPolynomial.aeval localImages).comp (MvPolynomial.aeval (images values)) =
      MvPolynomial.aeval (Sum.elim localImages (fun c => algebraMap F R (values c))) := by
    ext x
    cases x <;> simp [images]
  exact DFunLike.congr_fun hh p

/-- Two separated control evaluations extract a nonzero polynomial of strictly
smaller degree. The two evaluation values are hypotheses to be established
from the certificate identities. -/
theorem extract_nonzero_difference {L C R : Type*} [CommSemiring R] [Algebra F R]
    (u v : C → F) (localImages : L → R) (probe : R →+* F)
    (p : P (L ⊕ C)) (d : ℕ) (hd : 1 ≤ d) (hdeg : p.totalDegree ≤ d)
    (hu : probe (MvPolynomial.aeval
      (Sum.elim localImages (fun c => algebraMap F R (u c))) p) = 1)
    (hv : probe (MvPolynomial.aeval
      (Sum.elim localImages (fun c => algebraMap F R (v c))) p) = 0) :
    let q := MvPolynomial.aeval (images u) p + MvPolynomial.aeval (images v) p
    q.totalDegree < d ∧ MvPolynomial.aeval localImages q ≠ 0 := by
  let q := MvPolynomial.aeval (images u) p + MvPolynomial.aeval (images v) p
  change q.totalDegree < d ∧ MvPolynomial.aeval localImages q ≠ 0
  have hq : q.totalDegree ≤ p.totalDegree - 1 :=
    evaluation_difference_degree u v p
  refine ⟨by omega, ?_⟩
  have hprobe : probe (MvPolynomial.aeval localImages q) = 1 := by
    simp only [q, map_add, eval_after_specialization, hu, hv, add_zero]
  intro hz
  rw [hz, map_zero] at hprobe
  exact zero_ne_one hprobe

/-- Control slots are the input `z`, its unit-clause source `z`, and sink
sources. Zero/one denote the value of the sink factor `1 + z`. -/
def zeroSwitchControl {T : Type*} : Option (Option T) → F
  | none => 1
  | some none => 1
  | some (some _) => 0

def oneSwitchControl {T : Type*} : Option (Option T) → F
  | none => 0
  | some _ => 0

def weakValuation {X Y T : Type*} (x : X → F) (switch : F) :
    (X ⊕ Y) ⊕ Option (Option T) → F
  | .inl (.inl i) => x i
  | .inl (.inr _) => 0
  | .inr none => switch
  | .inr (some _) => 0

/-- The weak IPS identity and the strong identity on the zero-switch slice
produce the nonzero lower-degree witness, provided local source images vanish
under the Laurent all-one probe. -/
theorem weak_strong_extract_difference {X Y T R : Type*}
    [CommSemiring R] [Algebra F R] (localImages : X ⊕ Y → R) (probe : R →ₐ[F] F)
    (hsource : ∀ y : Y, probe (localImages (.inr y)) = 0)
    (p : P ((X ⊕ Y) ⊕ Option (Option T))) (d : ℕ)
    (hd : 1 ≤ d) (hdeg : p.totalDegree ≤ d)
    (hweak : ∀ (x : X → F) (switch : F),
      MvPolynomial.eval (weakValuation (T := T) x switch) p = 0)
    (hstrongSlice : MvPolynomial.aeval
      (Sum.elim localImages (fun c => algebraMap F R ((zeroSwitchControl (T := T)) c))) p = 1) :
    let q := MvPolynomial.aeval (images (zeroSwitchControl (T := T))) p +
      MvPolynomial.aeval (images (oneSwitchControl (T := T))) p
    q.totalDegree < d ∧ MvPolynomial.aeval localImages q ≠ 0 := by
  apply extract_nonzero_difference (zeroSwitchControl (T := T)) (oneSwitchControl (T := T))
    localImages probe.toRingHom p d hd hdeg
  · simp [hstrongSlice]
  · have hcomp : probe.comp (MvPolynomial.aeval
        (Sum.elim localImages (fun c => algebraMap F R ((oneSwitchControl (T := T)) c)))) =
      MvPolynomial.aeval (fun z => probe
        (Sum.elim localImages (fun c => algebraMap F R ((oneSwitchControl (T := T)) c)) z)) := by
      ext z
      simp
    have heval := DFunLike.congr_fun hcomp p
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] at heval
    change probe (MvPolynomial.aeval (Sum.elim localImages
      (fun c => algebraMap F R ((oneSwitchControl (T := T)) c))) p) = 0
    rw [heval]
    have hvaluation :
        (fun z => probe (Sum.elim localImages
          (fun c => algebraMap F R ((oneSwitchControl (T := T)) c)) z)) =
        weakValuation (T := T) (fun x => probe (localImages (.inl x))) 0 := by
      funext z
      rcases z with (x | y) | (ctl | ctl)
      · rfl
      · simp [weakValuation, hsource]
      · simp [weakValuation, oneSwitchControl]
      · simp [weakValuation, oneSwitchControl]
    rw [hvaluation]
    exact hweak _ _

end TwelveSeats.EvalDifferenceDegree



/-! A genuine exact cover is a partition: this lets the selected sink
monomials multiply to exactly the monomial of the covered chain nodes. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.ExactCoverProducts

open scoped BigOperators

noncomputable section

variable {U T M : Type*} [Fintype U] [DecidableEq U] [DecidableEq T]

variable (sets : T → Finset U) (chosen : Finset T)
variable (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1)
include hcover

theorem pairwise_disjoint : (↑chosen : Set T).PairwiseDisjoint sets := by
  intro i hi j hj hij
  change i ∈ chosen at hi
  change j ∈ chosen at hj
  apply Finset.disjoint_left.mpr
  intro u hui huj
  obtain ⟨k, hk, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp (hcover u)
  apply hij
  have hi' : i ∈ chosen.filter (fun t => u ∈ sets t) := by simp [hi, hui]
  have hj' : j ∈ chosen.filter (fun t => u ∈ sets t) := by simp [hj, huj]
  exact (huniq i hi').trans (huniq j hj').symm

theorem union_eq_univ : chosen.biUnion sets = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro u
  obtain ⟨t, ht, _⟩ := Finset.card_eq_one_iff_existsUnique.mp (hcover u)
  simp only [Finset.mem_filter] at ht
  exact Finset.mem_biUnion.mpr ⟨t, ht.1, ht.2⟩

theorem selected_product [CommMonoid M] (f : U → M) :
    (∏ t ∈ chosen, ∏ u ∈ sets t, f u) = ∏ u : U, f u := by
  have hd := pairwise_disjoint sets chosen hcover
  have hu := union_eq_univ sets chosen hcover
  simpa [hu] using (Finset.prod_biUnion (f := f) hd).symm

theorem selected_card (q : ℕ) (huniv : Fintype.card U = 3*q)
    (htriple : ∀ t, (sets t).card = 3) : chosen.card = q := by
  have hd := pairwise_disjoint sets chosen hcover
  have hu := union_eq_univ sets chosen hcover
  have hh := Finset.card_biUnion hd
  rw [hu] at hh
  simp [htriple, huniv] at hh
  omega

end
end TwelveSeats.ExactCoverProducts



/-! Explicit list encoding of the repeated-block, fully transitive chain CNF.
This establishes the finite construction and a polynomial literal-count bound;
it does not by itself establish the X3C reduction or its runtime in a
particular machine model. Positive literals are tagged true. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSCnfEncoding



























theorem chain_clause_violation (i : ℕ) :
    clauseViolation (chainClause i) =
      ((List.range i).map (fun j => (MvPolynomial.X j : P))).prod *
        (1 + MvPolynomial.X i) := by
  simp [clauseViolation, chainClause, literalViolation, List.map_map, Function.comp_def]

theorem guard_clause_violation (q : ℕ) :
    clauseViolation (guardClause q) = MvPolynomial.X (chainLength q) := by
  simp [clauseViolation, guardClause, literalViolation]

theorem marker_clause_violation (q : ℕ) :
    clauseViolation (markerClause q) =
      (1 + MvPolynomial.X (chainLength q)) *
        ((List.range (repeats q)).map
          (fun b => (MvPolynomial.X (node q b 0) : P))).prod := by
  simp [clauseViolation, markerClause, literalViolation, List.map_map, Function.comp_def]

theorem triple_clause_violation (q : ℕ) (u : Fin 3 → Fin (3*q)) :
    clauseViolation (tripleClause q u) =
      (1 + MvPolynomial.X (chainLength q)) *
        (((List.range (repeats q)).flatMap
          (fun b => (List.finRange 3).map
            (fun k => (MvPolynomial.X (node q b (u k).val.succ) : P)))).prod) := by
  simp [clauseViolation, tripleClause, literalViolation, List.map_flatMap,
    List.map_map, Function.comp_def]











theorem node_lt_chainLength (q b slot : ℕ) (hb : b < repeats q)
    (hs : slot < blockWidth q) : node q b slot < chainLength q := by
  have hb' : b + 1 ≤ repeats q := by omega
  have hmul := Nat.mul_le_mul_right (blockWidth q) hb'
  unfold node chainLength
  nlinarith









end TwelveSeats.IPSCnfEncoding



/-! A source-only certificate for a group of sink rules under an explicit
product identity. Relating that identity to the repeated-chain CNF and an
exact cover is a separate task. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSGroupedCertificate

open scoped BigOperators





noncomputable section

variable {C T X : Type*} [Fintype C] [DecidableEq C] [DecidableEq T]

def chainValue : P (Slot C T) := 1 + ∑ i : C, MvPolynomial.X (.inl i)
def initialValue (first : C) : P (Slot C T) := 1 + MvPolynomial.X (.inl first)
def unitSource : P (Slot C T) := MvPolynomial.X (.inr none)
def sinkSource (t : T) : P (Slot C T) := MvPolynomial.X (.inr (some t))

def certificate (first : C) (selected : Finset T) : P (Slot C T) :=
  (∏ t ∈ selected, sinkSource t) * initialValue first +
    chainValue * ((1 + unitSource)^selected.card + 1) + chainValue + 1

theorem chainValue_degree : (chainValue : P (Slot C T)).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  simp only [MvPolynomial.totalDegree_one, zero_max]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  simp

theorem initialValue_degree (first : C) : (initialValue (T := T) first).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp [initialValue])



theorem sink_product_degree (selected : Finset T) :
    (∏ t ∈ selected, (sinkSource t : P (Slot C T))).totalDegree ≤ selected.card := by
  refine (MvPolynomial.totalDegree_finsetProd selected _).trans ?_
  simpa [sinkSource] using (Finset.sum_le_sum (s := selected)
    (f := fun t => (sinkSource t : P (Slot C T)).totalDegree) (g := fun _ => 1)
    (fun t _ => by simp [sinkSource]))

theorem certificate_degree (first : C) (selected : Finset T) :
    (certificate (C := C) first selected).totalDegree ≤ selected.card + 1 := by
  have hD := initialValue_degree (T := T) first
  have hA := chainValue_degree (C := C) (T := T)
  have hN : ((1 + (unitSource : P (Slot C T))) ^ selected.card + 1).totalDegree ≤ selected.card := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    simp only [MvPolynomial.totalDegree_one, Nat.max_zero]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hh : (1 + (unitSource : P (Slot C T))).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (by simp [unitSource])
    simpa using Nat.mul_le_mul_left selected.card hh
  have hpart1 : ((∏ t ∈ selected, (sinkSource t : P (Slot C T))) * initialValue first).totalDegree ≤ selected.card + 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (sink_product_degree selected) hD)
  have hpart2 : ((chainValue : P (Slot C T)) * ((1 + unitSource)^selected.card + 1)).totalDegree ≤ selected.card + 1 := by
    have hh := (MvPolynomial.totalDegree_mul (chainValue : P (Slot C T)) _).trans (Nat.add_le_add hA hN)
    omega
  have hA' : (chainValue : P (Slot C T)).totalDegree ≤ selected.card + 1 := by omega
  have hh := (MvPolynomial.totalDegree_add
    ((∏ t ∈ selected, (sinkSource t : P (Slot C T))) * initialValue first +
      chainValue * ((1 + unitSource)^selected.card + 1) + chainValue) 1)
  apply hh.trans
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le hpart1 hpart2)
    · exact hA'
  · simp

theorem certificate_weak (first : C) (selected : Finset T) (hne : selected.Nonempty) :
    MvPolynomial.aeval (fun _ : Slot C T => (0 : P X)) (certificate first selected) = 0 := by
  obtain ⟨t, ht⟩ := hne
  have hz : (∏ t ∈ selected, MvPolynomial.aeval (fun _ : Slot C T => (0 : P X))
      (sinkSource t)) = 0 := by
    apply Finset.prod_eq_zero ht
    simp [sinkSource]
  simp only [certificate, map_add, map_mul, map_pow, map_one, map_prod]
  rw [hz]
  simp [chainValue, initialValue, unitSource, map_sum, CharTwo.add_self_eq_zero]

/-- Given the concrete product relation, the certificate is a formal
polynomial identity, not merely a Boolean-point identity. -/
theorem certificate_strong (first : C) (selected : Finset T)
    (sourceImages : Slot C T → P X)
    (hproduct :
      (∏ t ∈ selected, sourceImages (.inr (some t))) *
          MvPolynomial.aeval sourceImages (initialValue first) =
        (1 + sourceImages (.inr none)) ^ selected.card *
          MvPolynomial.aeval sourceImages (chainValue : P (Slot C T))) :
    MvPolynomial.aeval sourceImages (certificate first selected) = 1 := by
  have htwo : ∀ a : P X, a+a=0 := fun a => CharTwo.add_self_eq_zero a
  simp only [certificate, map_add, map_mul, map_pow, map_one, map_prod,
    sinkSource, unitSource, MvPolynomial.aeval_X]
  rw [hproduct]
  simp only [mul_add, mul_one]
  rw [mul_comm ((1 + sourceImages (Sum.inr none)) ^ selected.card)
    (MvPolynomial.aeval sourceImages (chainValue : P (Slot C T)))]
  simp [add_assoc, htwo]

end
end TwelveSeats.IPSGroupedCertificate



/-! A finite signed-exponent lemma for the repeated-chain argument. It
proves only the support-counting step, not the extraction of Laurent
monomials from an IPS certificate or an NP-hardness theorem. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.LaurentSupport

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def positive (v : I → ℤ) : Finset I := Finset.univ.filter fun i => 0 < v i
def negative (v : I → ℤ) : Finset I := Finset.univ.filter fun i => v i < 0





theorem positive_survives (a b : I → ℤ) :
    positive a \ negative b ⊆ positive (fun i => a i + b i) := by
  intro i hi
  have hpos : 0 < a i := by simpa [positive] using (Finset.mem_sdiff.mp hi).1
  have hnot : ¬ b i < 0 := by simpa [negative] using (Finset.mem_sdiff.mp hi).2
  have hsum : 0 < a i + b i := by omega
  simpa [positive] using hsum

/-- Positive support is subadditive under addition of signed exponent
vectors. Therefore polynomial cancellation cannot introduce a monomial
with more positive coordinates than the contributing products have. -/
theorem positive_add_subset (a b : I → ℤ) :
    positive (fun i => a i + b i) ⊆ positive a ∪ positive b := by
  intro i hi
  have h : 0 < a i + b i := by simpa [positive] using hi
  apply Finset.mem_union.mpr
  by_cases ha : 0 < a i
  · exact Or.inl (by simpa [positive] using ha)
  · have hb : 0 < b i := by omega
    exact Or.inr (by simpa [positive] using hb)

theorem negative_add_subset (a b : I → ℤ) :
    negative (fun i => a i + b i) ⊆ negative a ∪ negative b := by
  intro i hi
  have h : a i + b i < 0 := by simpa [negative] using hi
  apply Finset.mem_union.mpr
  by_cases ha : a i < 0
  · exact Or.inl (by simpa [negative] using ha)
  · have hb : b i < 0 := by omega
    exact Or.inr (by simpa [negative] using hb)

def positiveWeight (a : I →₀ ℤ) : ℕ := (positive a).card

def negativeWeight (a : I →₀ ℤ) : ℕ := (negative a).card

theorem negativeWeight_add (a b : I →₀ ℤ) :
    negativeWeight (a + b) ≤ negativeWeight a + negativeWeight b := by
  calc
    negativeWeight (a + b) ≤ (negative a ∪ negative b).card :=
      Finset.card_le_card (negative_add_subset a b)
    _ ≤ (negative a).card + (negative b).card := Finset.card_union_le _ _

theorem positiveWeight_add (a b : I →₀ ℤ) :
    positiveWeight (a + b) ≤ positiveWeight a + positiveWeight b := by
  calc
    positiveWeight (a + b) ≤ (positive a ∪ positive b).card :=
      Finset.card_le_card (positive_add_subset a b)
    _ ≤ (positive a).card + (positive b).card := Finset.card_union_le _ _

/-- A Laurent polynomial's greatest positive-support size. -/
def positiveDegree (f : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) : ℕ :=
  f.coeff.support.sup positiveWeight

theorem positiveDegree_mul (f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
    positiveDegree (f * g) ≤ positiveDegree f + positiveDegree g :=
  AddMonoidAlgebra.sup_support_coeff_mul_le positiveWeight_add f g

theorem positiveDegree_add (f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
    positiveDegree (f + g) ≤ max (positiveDegree f) (positiveDegree g) := by
  classical
  apply Finset.sup_le
  intro e he
  have hh : e ∈ f.coeff.support ∪ g.coeff.support := Finsupp.support_add he
  rcases Finset.mem_union.mp hh with hf | hg
  · exact (Finset.le_sup hf).trans (le_max_left _ _)
  · exact (Finset.le_sup hg).trans (le_max_right _ _)

theorem positiveDegree_one : positiveDegree (1 : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro e he
  have he0 : e = 0 := by simpa using he
  subst e
  simp [positiveWeight, positive]

def negativeDegree (f : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) : ℕ :=
  f.coeff.support.sup negativeWeight

theorem negativeDegree_mul (f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
    negativeDegree (f * g) ≤ negativeDegree f + negativeDegree g :=
  AddMonoidAlgebra.sup_support_coeff_mul_le negativeWeight_add f g

theorem negativeDegree_add (f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
    negativeDegree (f + g) ≤ max (negativeDegree f) (negativeDegree g) := by
  classical
  apply Finset.sup_le
  intro e he
  have hh : e ∈ f.coeff.support ∪ g.coeff.support := Finsupp.support_add he
  rcases Finset.mem_union.mp hh with hf | hg
  · exact (Finset.le_sup hf).trans (le_max_left _ _)
  · exact (Finset.le_sup hg).trans (le_max_right _ _)

theorem negativeDegree_one : negativeDegree (1 : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro e he
  have he0 : e = 0 := by simpa using he
  subst e
  simp [negativeWeight, negative]

theorem negativeDegree_pow (f : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (n : ℕ) :
    negativeDegree (f ^ n) ≤ n * negativeDegree f := by
  induction n with
  | zero => simp [negativeDegree_one]
  | succ n ih =>
    calc
      negativeDegree (f ^ (n+1)) ≤ negativeDegree (f ^ n) + negativeDegree f := by
        rw [pow_succ]
        exact negativeDegree_mul _ _
      _ ≤ n * negativeDegree f + negativeDegree f := Nat.add_le_add_right ih _
      _ = (n+1) * negativeDegree f := by simp [Nat.add_mul]

theorem negativeDegree_prod {A : Type*} (s : Finset A)
    (f : A → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
    negativeDegree (∏ i ∈ s, f i) ≤ ∑ i ∈ s, negativeDegree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negativeDegree_one]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (negativeDegree_mul (f a) _).trans (Nat.add_le_add_left ih _)



theorem negativeDegree_constant (c : ZMod 2) :
    negativeDegree ((algebraMap (ZMod 2) (AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))) c) = 0 := by
  have hc : c = 0 ∨ c = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c
  rcases hc with rfl | rfl
  · simp [negativeDegree]
  · change negativeDegree (1 : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) = 0
    exact negativeDegree_one





/-- A common total-degree transfer for support measures bounded by max under
addition and by addition under multiplication. -/
theorem abstractDegree_aeval_le {V : Type}
    (D : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ) → ℕ)
    (hzero : D 0 = 0) (hone : D 1 = 0)
    (hadd : ∀ f g, D (f+g) ≤ max (D f) (D g))
    (hmul : ∀ f g, D (f*g) ≤ D f + D g)
    (images : V → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))
    (himages : ∀ v, D (images v) ≤ 1)
    (p : MvPolynomial V (ZMod 2)) :
    D (MvPolynomial.aeval images p) ≤ p.totalDegree := by
  classical
  have hpow (f : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (n : ℕ) :
      D (f^n) ≤ n * D f := by
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      calc
        D (f^(n+1)) ≤ D (f^n) + D f := by rw [pow_succ]; exact hmul _ _
        _ ≤ n*D f + D f := Nat.add_le_add_right ih _
        _ = (n+1)*D f := by simp [Nat.add_mul]
  have hprod {A : Type} (s : Finset A)
      (f : A → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) :
      D (∏ i ∈ s, f i) ≤ ∑ i ∈ s, D (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [hone]
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hmul _ _).trans (Nat.add_le_add_left ih _)
  have hsum {A : Type} (s : Finset A)
      (f : A → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (d : ℕ)
      (hf : ∀ i ∈ s, D (f i) ≤ d) : D (∑ i ∈ s, f i) ≤ d := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hadd _ _).trans
        (max_le (hf a (Finset.mem_insert_self _ _))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))
  have hc (c : ZMod 2) :
      D ((algebraMap (ZMod 2) (AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))) c) = 0 := by
    have h : c = 0 ∨ c = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c
    rcases h with rfl | rfl
    · simpa only [map_zero] using hzero
    · simpa only [map_one] using hone
  have hmon (e : V →₀ ℕ) (c : ZMod 2) :
      D (MvPolynomial.aeval images (MvPolynomial.monomial e c)) ≤
        e.sum (fun _ n => n) := by
    rw [MvPolynomial.aeval_monomial]
    refine (hmul _ _).trans ?_
    rw [hc, Nat.zero_add, Finsupp.prod, Finsupp.sum]
    refine (hprod e.support (fun v => images v ^ e v)).trans ?_
    apply Finset.sum_le_sum
    intro v _
    exact (hpow _ _).trans (by simpa using Nat.mul_le_mul_left (e v) (himages v))
  conv_lhs => rw [p.as_sum, map_sum]
  apply hsum
  intro e he
  exact (hmon e _).trans (MvPolynomial.le_totalDegree he)

/-- Positive-support size of every Laurent monomial after a degree-`d`
substitution is at most `d`, even when terms cancel. -/
theorem positiveDegree_aeval_le {V : Type}
    (images : V → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))
    (himages : ∀ v, positiveDegree (images v) ≤ 1)
    (p : MvPolynomial V (ZMod 2)) :
    positiveDegree (MvPolynomial.aeval images p) ≤ p.totalDegree := by
  apply abstractDegree_aeval_le positiveDegree
  · simp [positiveDegree]
  · exact positiveDegree_one
  · exact positiveDegree_add
  · exact positiveDegree_mul
  · exact himages

/-- Each nonzero Laurent coefficient in a product comes from a pair of
nonzero input coefficients. -/
theorem product_coefficient_has_factors
    (f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (e : I →₀ ℤ)
    (he : e ∈ (f * g).coeff.support) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support, a + b = e := by
  classical
  exact Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g he)

/-- This lower bound applies to every surviving monomial, even after
cancellation inside `g` and in the product. -/
theorem monomial_times_polynomial_support
    (a : I →₀ ℤ) (c : ZMod 2) (g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))
    (d m : ℕ) (hm : 1 ≤ m) (hpositive : 2*d+1 ≤ positiveWeight a)
    (hnegative : negativeDegree g ≤ d-m)
    (e : I →₀ ℤ) (he : e ∈ (AddMonoidAlgebra.single a c * g).coeff.support) :
    d ≤ positiveWeight e := by
  classical
  obtain ⟨a', ha', b, hb, hab⟩ :=
    product_coefficient_has_factors (AddMonoidAlgebra.single a c) g e he
  have ha : a' = a := by
    have ha' := Finsupp.support_single_subset ha'
    simpa [AddMonoidAlgebra.coeff_single] using ha'
  subst a'
  subst e
  have hneg : (negative b).card ≤ d-m := by
    have hle : negativeWeight b ≤ negativeDegree g := Finset.le_sup hb
    exact hle.trans hnegative
  have hs := X3CCountingAux.distinct_support_survives
    (positive a) (negative b) (2*d+1) d m hpositive hneg hm (by omega)
  exact hs.trans (Finset.card_le_card (positive_survives a b))

def AllHigh (d : ℕ) (p : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) : Prop :=
  ∀ e ∈ p.coeff.support, d ≤ positiveWeight e

theorem allHigh_add {d : ℕ} {f g : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)}
    (hf : AllHigh d f) (hg : AllHigh d g) : AllHigh d (f+g) := by
  intro e he
  have hh : e ∈ f.coeff.support ∪ g.coeff.support := Finsupp.support_add he
  rcases Finset.mem_union.mp hh with h | h
  · exact hf e h
  · exact hg e h

theorem allHigh_sum {A : Type*} (s : Finset A)
    (f : A → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (d : ℕ)
    (hf : ∀ i ∈ s, AllHigh d (f i)) : AllHigh d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AllHigh]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact allHigh_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem allHigh_eq_zero {d : ℕ} {p : AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)}
    (hh : AllHigh d p) (hlow : positiveDegree p < d) : p = 0 := by
  classical
  by_contra hn
  have hne : p.coeff.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    apply hn
    apply AddMonoidAlgebra.ext
    simpa using Finsupp.support_eq_empty.mp h
  obtain ⟨e, he⟩ := hne
  have hlo : positiveWeight e ≤ positiveDegree p := Finset.le_sup he
  have hhi : d ≤ positiveWeight e := hh e he
  omega

/-- An expression whose low-degree Laurent representation uses only
one-positive-coordinate local images cannot be a nonzero sum of terms each
with a repeatedly supported sink monomial. Cancellation does not bypass
the contradiction. This is conditional on the explicit decomposition. -/
theorem no_low_degree_cancellation {V : Type} {A : Type*} (s : Finset A)
    (images : V → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ))
    (himages : ∀ v, positiveDegree (images v) ≤ 1)
    (q : MvPolynomial V (ZMod 2)) (d : ℕ) (hq : q.totalDegree < d)
    (a : A → I →₀ ℤ) (c : A → ZMod 2)
    (g : A → AddMonoidAlgebra (ZMod 2) (I →₀ ℤ)) (m : A → ℕ)
    (hm : ∀ i ∈ s, 1 ≤ m i)
    (hpos : ∀ i ∈ s, 2*d+1 ≤ positiveWeight (a i))
    (hneg : ∀ i ∈ s, negativeDegree (g i) ≤ d - m i)
    (heq : (∑ i ∈ s, AddMonoidAlgebra.single (a i) (c i) * g i) =
      MvPolynomial.aeval images q) :
    MvPolynomial.aeval images q = 0 := by
  have hh : AllHigh d (∑ i ∈ s, AddMonoidAlgebra.single (a i) (c i) * g i) := by
    apply allHigh_sum
    intro i hi e he
    exact monomial_times_polynomial_support (a i) (c i) (g i) d (m i)
      (hm i hi) (hpos i hi) (hneg i hi) e he
  rw [heq] at hh
  apply allHigh_eq_zero hh
  exact lt_of_le_of_lt (positiveDegree_aeval_le images himages q) hq



end TwelveSeats.LaurentSupport



/-! Extract exactly the sink-containing monomials from the difference of
two substitutions. This is a formal polynomial identity, not an IPS lower
bound on its own. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSExtractSupport

open scoped BigOperators
open TwelveSeats.EvalDifferenceDegree

variable {V T R : Type*} [Fintype T] [CommSemiring R] [Algebra F R]

theorem monomial_zero_at_sink (ψ : V → R) (sink : T → V)
    (hzero : ∀ t, ψ (sink t) = 0) (e : V →₀ ℕ) (c : F)
    (h : ∃ t, e (sink t) ≠ 0) :
    MvPolynomial.aeval ψ (MvPolynomial.monomial e c) = 0 := by
  classical
  obtain ⟨t, ht⟩ := h
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hprod : (∏ x ∈ e.support, ψ x ^ e x) = 0 := by
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht)
    simp [hzero, ht]
  simp [hprod]

theorem monomial_same_without_sink (φ ψ : V → R) (sink : T → V)
    (hsame : ∀ x, (¬ ∃ t, sink t = x) → φ x = ψ x)
    (e : V →₀ ℕ) (c : F) (h : ¬ ∃ t, e (sink t) ≠ 0) :
    MvPolynomial.aeval φ (MvPolynomial.monomial e c) =
      MvPolynomial.aeval ψ (MvPolynomial.monomial e c) := by
  classical
  simp only [MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  apply Finset.prod_congr rfl
  intro x hx
  have hnot : ¬ ∃ t, sink t = x := by
    rintro ⟨t, rfl⟩
    exact h ⟨t, Finsupp.mem_support_iff.mp hx⟩
  rw [hsame x hnot]

/-- Under characteristic two, subtracting the sink-suppressed evaluation
retains exactly the monomials containing at least one sink placeholder. -/
theorem evaluation_difference_is_sink_sum [DecidableEq V]
    (φ ψ : V → R) (sink : T → V)
    (hzero : ∀ t, ψ (sink t) = 0)
    (hsame : ∀ x, (¬ ∃ t, sink t = x) → φ x = ψ x)
    (hchar : ∀ x : R, x+x=0) (p : P V) :
    MvPolynomial.aeval φ p + MvPolynomial.aeval ψ p =
      ∑ e ∈ p.support.filter (fun e => ∃ t, e (sink t) ≠ 0),
        MvPolynomial.aeval φ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
  classical
  have hφ : MvPolynomial.aeval φ p = ∑ e ∈ p.support,
      MvPolynomial.aeval φ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  have hψ : MvPolynomial.aeval ψ p = ∑ e ∈ p.support,
      MvPolynomial.aeval ψ (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hφ, hψ, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : ∃ t, e (sink t) ≠ 0
  · simp [h, monomial_zero_at_sink ψ sink hzero e (MvPolynomial.coeff e p) h]
  · have hh := monomial_same_without_sink φ ψ sink hsame e (MvPolynomial.coeff e p) h
    simp [h, hh, hchar]

/-- Strong IPS identities on the two switch slices identify the explicit
low-degree difference with precisely the sum of sink-containing monomials. -/
theorem difference_witness_is_sink_sum {X Y T R : Type*}
    [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    [CommSemiring R] [Algebra F R]
    (localImages : X ⊕ Y → R) (sinkImages : T → R)
    (hchar : ∀ x : R, x+x=0)
    (p : P ((X ⊕ Y) ⊕ Option (Option T)))
    (hzeroSlice : MvPolynomial.aeval
      (Sum.elim localImages (fun c => algebraMap F R ((zeroSwitchControl (T := T)) c))) p = 1)
    (honeSlice : MvPolynomial.aeval
      (Sum.elim localImages (fun c => match c with
        | none => 0
        | some none => 0
        | some (some t) => sinkImages t)) p = 1) :
    MvPolynomial.aeval localImages
        (MvPolynomial.aeval (images (zeroSwitchControl (T := T))) p +
          MvPolynomial.aeval (images (oneSwitchControl (T := T))) p) =
      ∑ e ∈ p.support.filter (fun e => ∃ t : T, e (.inr (some (some t))) ≠ 0),
        MvPolynomial.aeval
          (Sum.elim localImages (fun c => match c with
            | none => 0
            | some none => 0
            | some (some t) => sinkImages t))
          (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
  classical
  let φ : (X ⊕ Y) ⊕ Option (Option T) → R :=
    Sum.elim localImages (fun c => match c with
      | none => 0
      | some none => 0
      | some (some t) => sinkImages t)
  let ψ : (X ⊕ Y) ⊕ Option (Option T) → R :=
    Sum.elim localImages (fun c => algebraMap F R ((oneSwitchControl (T := T)) c))
  let sink : T → (X ⊕ Y) ⊕ Option (Option T) := fun t => .inr (some (some t))
  have hz : ∀ t, ψ (sink t) = 0 := by intro t; simp [ψ, sink, oneSwitchControl]
  have hs : ∀ x, (¬ ∃ t, sink t = x) → φ x = ψ x := by
    intro x hx
    rcases x with x | (ctl | (ctl | ctl))
    · rfl
    · simp [φ, ψ, oneSwitchControl]
    · simp [φ, ψ, oneSwitchControl]
    · exact (hx ⟨ctl, rfl⟩).elim
  have hsum := evaluation_difference_is_sink_sum φ ψ sink hz hs hchar p
  have hq : MvPolynomial.aeval localImages
        (MvPolynomial.aeval (images (zeroSwitchControl (T := T))) p +
          MvPolynomial.aeval (images (oneSwitchControl (T := T))) p) =
      MvPolynomial.aeval φ p + MvPolynomial.aeval ψ p := by
    simp only [map_add, eval_after_specialization]
    rw [hzeroSlice, show MvPolynomial.aeval φ p = 1 from honeSlice]
  exact hq.trans hsum

end TwelveSeats.IPSExtractSupport



/-! The actual full-prefix chain clauses telescope to the product of the
chain input variables. This is an algebraic component of the upper-bound
construction; the exact-cover product is handled separately. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSTransitiveChain

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate

noncomputable section

variable {X : Type*}





theorem clause_telescope (node : ℕ → P X) (i : ℕ) :
    clause node i = chainPrefix node (i+1) - chainPrefix node i := by
  rw [CharTwo.sub_eq_add, clause]
  simp only [chainPrefix, Finset.prod_range_succ]
  ring

theorem sum_clauses (node : ℕ → P X) (n : ℕ) :
    (∑ i ∈ Finset.range n, clause node i) = chainPrefix node n + 1 := by
  simp_rw [clause_telescope]
  rw [Finset.sum_range_sub, CharTwo.sub_eq_add]
  simp [chainPrefix]



theorem chain_value_strong {n : ℕ} {T : Type*} (node : ℕ → P X)
    (guard : P X) (sinks : T → P X) :
    MvPolynomial.aeval (chainSourceImages (n := n) node guard sinks)
      (chainValue : P (Slot (Fin n) T)) = chainPrefix node n := by
  simp only [chainValue, map_add, map_one, map_sum, MvPolynomial.aeval_X,
    chainSourceImages]
  rw [Fin.sum_univ_eq_sum_range, sum_clauses]
  have htwo : (1 : P X) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← add_assoc, add_comm (1 : P X), add_assoc, htwo, add_zero]

theorem initial_value_strong {n : ℕ} {T : Type*} (hn : 1 ≤ n)
    (node : ℕ → P X) (guard : P X) (sinks : T → P X) :
    MvPolynomial.aeval (chainSourceImages (n := n) node guard sinks)
      (initialValue (T := T) (⟨0, by omega⟩ : Fin n)) = node 0 := by
  simp [initialValue, chainSourceImages, clause, chainPrefix, ← add_assoc, CharTwo.add_self_eq_zero]

end
end TwelveSeats.IPSTransitiveChain



/-! This identifies the repeated-block strict-drop count with the positive
support of its signed exponent vector. It does not identify that vector
with a substituted CNF certificate. -/

namespace TwelveSeats.RepeatedDropSupport

open scoped BigOperators
open X3CCountingAux TwelveSeats.LaurentSupport

abbrev DropIndex (n r : ℕ) := (Fin r × Fin n) ⊕ (Fin (r-1) ⊕ (PUnit : Type))

def repeatedDifference {n : ℕ} (v : Fin (n+1) → ℕ) (r : ℕ) : DropIndex n r → ℤ
  | .inl (_,i) => (v i.castSucc : ℤ) - v i.succ
  | .inr (.inl _) => (v (Fin.last n) : ℤ) - v 0
  | .inr (.inr _) => v (Fin.last n)

theorem positive_count_eq_strict_drops {n : ℕ} (v : Fin (n+1) → ℕ) (r : ℕ) :
    (positive (repeatedDifference v r)).card = strictRepeatedDrops v r := by
  classical
  rw [positive, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [repeatedDifference, strictRepeatedDrops, strictLinearDrops,
    strictWrapDrop, strictTerminalDrop, Nat.add_assoc]

theorem nonconstant_repeated_positive_support {n : ℕ} (v : Fin (n+1) → ℕ)
    (r : ℕ) (hr : 1 ≤ r) (hnc : ∃ i, v i ≠ v 0) :
    r ≤ (positive (repeatedDifference v r)).card := by
  rw [positive_count_eq_strict_drops]
  exact repeated_nonconstant_distinct_drops v r hr hnc

section Coverage

variable {U T : Type*} [Fintype U] [Fintype T] [DecidableEq U]

/-- The marker rule is `none`; each triple rule is `some t`. -/
def ruleBlock (sets : T → Finset U)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (rule : Option T) (i : Fin (Fintype.card U + 1)) : ℕ :=
  match rule, index i with
  | none, none => 1
  | some t, some u => if u ∈ sets t then 1 else 0
  | _, _ => 0

def ruleMultiplicity (marker : ℕ) (count : T → ℕ) : Option T → ℕ
  | none => marker
  | some t => count t

theorem coverageBlock_as_weighted_rules (sets : T → Finset U)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (marker : ℕ) (count : T → ℕ) (i : Fin (Fintype.card U + 1)) :
    coverageBlock sets count marker index i =
      ∑ rule : Option T, ruleMultiplicity marker count rule * ruleBlock sets index rule i := by
  classical
  cases hi : index i with
  | none => simp [coverageBlock, ruleMultiplicity, ruleBlock, hi, Fintype.sum_option]
  | some u =>
    simp [coverageBlock, coverage, ruleMultiplicity, ruleBlock, hi, Fintype.sum_option]

theorem repeatedDifference_weighted_sum {A : Type*} [Fintype A]
    {n : ℕ} (v : A → Fin (n+1) → ℕ) (count : A → ℕ) (r : ℕ)
    (i : DropIndex n r) :
    repeatedDifference (fun j => ∑ a, count a * v a j) r i =
      ∑ a, (count a : ℤ) * repeatedDifference (v a) r i := by
  classical
  rcases i with ⟨_,j⟩ | (j | j) <;>
    simp [repeatedDifference, Nat.cast_sum, Nat.cast_mul, Finset.sum_sub_distrib, mul_sub]

/-- The signed exponent vector built from rule multiplicities is exactly
the repeated difference of their aggregate coverage vector. -/
theorem aggregate_rule_exponents (sets : T → Finset U)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (marker : ℕ) (count : T → ℕ) (r : ℕ) (i : DropIndex (Fintype.card U) r) :
    repeatedDifference (coverageBlock sets count marker index) r i =
      ∑ rule : Option T, (ruleMultiplicity marker count rule : ℤ) *
        repeatedDifference (ruleBlock sets index rule) r i := by
  have he : coverageBlock sets count marker index =
      fun j => ∑ rule : Option T,
        ruleMultiplicity marker count rule * ruleBlock sets index rule j := by
    funext j
    exact coverageBlock_as_weighted_rules sets index marker count j
  rw [he]
  exact repeatedDifference_weighted_sum _ _ _ _

end Coverage
end TwelveSeats.RepeatedDropSupport



/-! Explicit IPS source-only upper certificate for the full-prefix-chain CNF
with a family of negative sink clauses whose predecessor sets form a cover.
No claim is made here about the converse or about computational complexity. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSCoverUpper

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSTransitiveChain
open TwelveSeats.ExactCoverProducts

noncomputable section

variable {U T : Type*} [Fintype U] [DecidableEq U] [DecidableEq T]












theorem node_zero (order : Fin (N U) ≃ Option U) (hfirst : order 0 = none) :
    node order 0 = MvPolynomial.X (.inl none) := by
  simp [node, N, hfirst]

theorem prefix_all (order : Fin (N U) ≃ Option U) :
    chainPrefix (node order) (N U) =
      MvPolynomial.X (.inl none) * ∏ u : U, MvPolynomial.X (.inl (some u)) := by
  rw [chainPrefix, ← Fin.prod_univ_eq_prod_range]
  calc
    (∏ i : Fin (N U), node order i.val) =
        ∏ i : Fin (N U), (MvPolynomial.X (.inl (order i)) : P (V U)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [node, dif_pos i.isLt]
    _ = ∏ v : Option U, (MvPolynomial.X (.inl v) : P (V U)) :=
      order.prod_comp (fun v : Option U => (MvPolynomial.X (.inl v) : P (V U)))
    _ = _ := Fintype.prod_option _

theorem sinks_product (sets : T → Finset U) (chosen : Finset T)
    (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1) :
    (∏ t ∈ chosen, sink sets t) = (1 + guard) ^ chosen.card *
      ∏ u : U, MvPolynomial.X (.inl (some u)) := by
  simp only [sink, Finset.prod_mul_distrib, Finset.prod_const]
  rw [selected_product sets chosen hcover]

theorem exact_cover_has_formal_certificate (sets : T → Finset U) (chosen : Finset T)
    (hne : chosen.Nonempty)
    (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1)
    (order : Fin (N U) ≃ Option U) (hfirst : order 0 = none) :
    ∃ p : P (Slot (Fin (N U)) T),
      p.totalDegree ≤ chosen.card + 1 ∧
      MvPolynomial.aeval (fun _ : Slot (Fin (N U)) T => (0 : P (V U))) p = 0 ∧
      MvPolynomial.aeval (actualImages sets order) p = 1 := by
  let first : Fin (N U) := ⟨0, by simp [N]⟩
  refine ⟨certificate first chosen, certificate_degree first chosen,
    certificate_weak first chosen hne, ?_⟩
  apply certificate_strong first chosen (actualImages sets order)
  have hp := sinks_product sets chosen hcover
  have hchain := chain_value_strong (n := N U) (node order) guard (sink sets)
  have hfirstvalue := initial_value_strong (n := N U) (T := T) (by simp [N])
    (node order) guard (sink sets)
  change MvPolynomial.aeval (actualImages sets order)
    (chainValue : P (Slot (Fin (N U)) T)) = chainPrefix (node order) (N U) at hchain
  change MvPolynomial.aeval (actualImages sets order) (initialValue first) =
    node order 0 at hfirstvalue
  change (∏ t ∈ chosen, sink sets t) *
      MvPolynomial.aeval (actualImages sets order) (initialValue first) =
    (1 + guard) ^ chosen.card *
      MvPolynomial.aeval (actualImages sets order) (chainValue : P (Slot (Fin (N U)) T))
  rw [hp, hchain, hfirstvalue, prefix_all, node_zero order hfirst]
  ring

end
end TwelveSeats.IPSCoverUpper



/-! Factor each actual certificate monomial into its sink Laurent monomial
and the remaining local factors. This does not yet identify the local images
with a particular CNF. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSFactorization

open scoped BigOperators
open TwelveSeats.EvalDifferenceDegree TwelveSeats.LaurentSupport

noncomputable section

variable {X Y T I : Type*}
variable [Fintype X] [Fintype Y] [Fintype T] [Fintype I]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq T] [DecidableEq I]


abbrev W (X Y : Type*) := (X ⊕ Y) ⊕ Fin 2
abbrev E (I : Type*) := I →₀ ℤ
abbrev Q (I : Type*) := AddMonoidAlgebra F (E I)

def sinkVar (t : T) : V X Y T := .inr (some (some t))

def otherVar : W X Y → V X Y T
  | .inl l => .inl l
  | .inr i => if i = 0 then .inr none else .inr (some none)

def splitVariables : V X Y T ≃ T ⊕ W X Y where
  toFun
    | .inl l => .inr (.inl l)
    | .inr none => .inr (.inr 0)
    | .inr (some none) => .inr (.inr 1)
    | .inr (some (some t)) => .inl t
  invFun
    | .inl t => sinkVar t
    | .inr w => otherVar w
  left_inv v := by
    rcases v with l | (t | (t | t)) <;> simp [sinkVar, otherVar]
  right_inv v := by
    rcases v with t | (l | i)
    · rfl
    · rfl
    · fin_cases i <;> simp [otherVar]

def fullImages (localImages : X ⊕ Y → Q I) (sinkExps : T → E I) : V X Y T → Q I :=
  Sum.elim localImages (fun c => match c with
    | none => 0
    | some none => 0
    | some (some t) => AddMonoidAlgebra.single (sinkExps t) 1)

def sinkMass (e : V X Y T →₀ ℕ) : ℕ := ∑ t : T, e (sinkVar t)

def otherMass (e : V X Y T →₀ ℕ) : ℕ := ∑ w : W X Y, e (otherVar w)

def totalSinkExponent (e : V X Y T →₀ ℕ) (sinkExps : T → E I) : E I :=
  ∑ t : T, e (sinkVar t) • sinkExps t

def otherFactor (e : V X Y T →₀ ℕ) (c : F)
    (localImages : X ⊕ Y → Q I) (sinkExps : T → E I) : Q I :=
  algebraMap F (Q I) c * ∏ w : W X Y, (fullImages localImages sinkExps (otherVar w)) ^ e (otherVar w)

theorem exponent_mass_split (e : V X Y T →₀ ℕ) :
    e.sum (fun _ n => n) = sinkMass e + otherMass e := by
  classical
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  rw [Fintype.sum_equiv splitVariables
    (fun v => e v) (fun z => e (splitVariables.symm z)) (by intro; simp)]
  rw [Fintype.sum_sum_type]
  rfl

theorem product_single (s : Finset T) (exps : T → E I) (k : T → ℕ) :
    (∏ t ∈ s, (AddMonoidAlgebra.single (exps t) 1 : Q I)^k t) =
      AddMonoidAlgebra.single (∑ t ∈ s, k t • exps t) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← AddMonoidAlgebra.one_def]
  | @insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, ih,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    simp

theorem monomial_factorization (localImages : X ⊕ Y → Q I) (sinkExps : T → E I)
    (e : V X Y T →₀ ℕ) (c : F) :
    MvPolynomial.aeval (fullImages localImages sinkExps) (MvPolynomial.monomial e c) =
      AddMonoidAlgebra.single (totalSinkExponent e sinkExps) 1 *
        otherFactor e c localImages sinkExps := by
  classical
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro; simp)]
  rw [Fintype.prod_equiv splitVariables
    (fun v => fullImages localImages sinkExps v ^ e v)
    (fun z => fullImages localImages sinkExps (splitVariables.symm z) ^ e (splitVariables.symm z))
    (by intro; simp), Fintype.prod_sum_type]
  rw [show (∏ t : T, fullImages localImages sinkExps (splitVariables.symm (.inl t)) ^
        e (splitVariables.symm (.inl t))) =
      (∏ t : T, (AddMonoidAlgebra.single (sinkExps t) 1 : Q I)^e (sinkVar t)) by rfl]
  rw [product_single]
  have hother :
      (∏ w : W X Y, fullImages localImages sinkExps (splitVariables.symm (.inr w)) ^
        e (splitVariables.symm (.inr w))) =
      (∏ w : W X Y, fullImages localImages sinkExps (otherVar w) ^ e (otherVar w)) := rfl
  rw [hother]
  simp only [totalSinkExponent, otherFactor, mul_comm, mul_left_comm, mul_assoc]

theorem other_image_negative_degree (localImages : X ⊕ Y → Q I)
    (sinkExps : T → E I) (hlocal : ∀ l, negativeDegree (localImages l) ≤ 1)
    (w : W X Y) :
    negativeDegree (fullImages localImages sinkExps (otherVar w)) ≤ 1 := by
  rcases w with l | i
  · exact hlocal l
  · fin_cases i <;>
      simp [otherVar, fullImages, negativeDegree_one, negativeDegree, negativeWeight, negative]

theorem otherFactor_negative_degree (localImages : X ⊕ Y → Q I)
    (sinkExps : T → E I) (hlocal : ∀ l, negativeDegree (localImages l) ≤ 1)
    (e : V X Y T →₀ ℕ) (c : F) :
    negativeDegree (otherFactor e c localImages sinkExps) ≤ otherMass e := by
  classical
  unfold otherFactor otherMass
  refine (negativeDegree_mul _ _).trans ?_
  rw [negativeDegree_constant, Nat.zero_add]
  refine (negativeDegree_prod Finset.univ
    (fun w : W X Y => fullImages localImages sinkExps (otherVar w) ^ e (otherVar w))).trans ?_
  apply Finset.sum_le_sum
  intro w _
  have hm := Nat.mul_le_mul_left (e (otherVar w))
    (other_image_negative_degree localImages sinkExps hlocal w)
  exact (negativeDegree_pow _ _).trans (by simpa using hm)

theorem sinkMass_positive (e : V X Y T →₀ ℕ)
    (h : ∃ t : T, e (sinkVar t) ≠ 0) : 1 ≤ sinkMass e := by
  obtain ⟨t, ht⟩ := h
  have hh : e (sinkVar t) ≤ sinkMass e := by
    unfold sinkMass
    exact Finset.single_le_sum (f := fun t : T => e (sinkVar t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  omega

/-- For a source monomial of degree at most d, its nonsink factor can
cancel at most d minus the sink multiplicity many Laurent coordinates. -/
theorem otherFactor_budget (localImages : X ⊕ Y → Q I)
    (sinkExps : T → E I) (hlocal : ∀ l, negativeDegree (localImages l) ≤ 1)
    (e : V X Y T →₀ ℕ) (c : F) (d : ℕ)
    (hdegree : e.sum (fun _ n => n) ≤ d) :
    negativeDegree (otherFactor e c localImages sinkExps) ≤ d - sinkMass e := by
  have hh := otherFactor_negative_degree localImages sinkExps hlocal e c
  have hm := exponent_mass_split e
  omega

end
end TwelveSeats.IPSFactorization



/-! Conditional algebraic core of the reported full-model reduction. It
still requires the actual IPS certificate to be converted into the stated
nonzero low-degree Laurent witness and the displayed sum decomposition. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.RepeatedLaurentX3C

open scoped BigOperators
open X3CCountingAux TwelveSeats.LaurentSupport TwelveSeats.RepeatedDropSupport

variable {U T A : Type*} [Fintype U] [Fintype T] [DecidableEq U]

/-- A positive rule multiset of cardinality at most q+2, whose per-block
coverage is constant, determines an exact 3-cover. -/
theorem constant_block_gives_exact_cover (sets : T → Finset U) (q : ℕ)
    (hq : 1 ≤ q) (huniv : Fintype.card U = 3*q)
    (htriple : ∀ t, (sets t).card = 3)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (marker : ℕ) (count : T → ℕ)
    (hpositive : 1 ≤ marker + ∑ t, count t)
    (hbudget : marker + (∑ t, count t) ≤ q+2)
    (hconstant : ∀ i, coverageBlock sets count marker index i =
      coverageBlock sets count marker index 0) :
    HasExactCover sets := by
  classical
  let block := coverageBlock sets count marker index
  have hb : ∀ i, block i = marker := by
    intro i
    calc
      block i = block 0 := hconstant i
      _ = block (index.symm none) := (hconstant (index.symm none)).symm
      _ = marker := by simp [block, coverageBlock]
  have hcover : ∀ u, coverage sets count u = marker := by
    intro u
    have hh := hb (index.symm (some u))
    simpa [block, coverageBlock] using hh
  have hsum : (∑ t, count t) = q * marker :=
    weighted_triples_of_constant_cover sets count q marker huniv htriple hcover
  have hmarker : 1 ≤ marker := by
    by_contra hn
    have hz : marker = 0 := by omega
    have hsum0 : (∑ t, count t) = 0 := by simpa only [hz, Nat.mul_zero] using hsum
    have hp0 : 1 ≤ ∑ t, count t := by simpa only [hz, Nat.zero_add] using hpositive
    omega
  have hmarker1 : marker = 1 := by
    by_contra hn
    have htwo : 2 ≤ marker := by omega
    have hm := Nat.mul_le_mul_left (q+1) htwo
    have he : (q+1)*marker = marker + ∑ t, count t := by
      rw [hsum]
      ring
    rw [he] at hm
    omega
  refine ⟨Finset.univ.filter (fun t => count t = 1), ?_⟩
  have hc : ∀ u, coverage sets count u = 1 := by simpa [hmarker1] using hcover
  simpa only [Finset.filter_filter] using support_is_exact_cover sets count htriple hc

/-- If the nonzero Laurent witness has the described low-degree representation
and repeated-rule decomposition, one contributing multiset yields X3C. -/
theorem nonzero_laurent_witness_gives_exact_cover {V : Type}
    (sets : T → Finset U) (q : ℕ) (hq : 1 ≤ q)
    (huniv : Fintype.card U = 3*q) (htriple : ∀ t, (sets t).card = 3)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (d : ℕ) (hd : d ≤ q+2) (r : ℕ) (hr : 2*d+1 ≤ r)
    (s : Finset A)
    (images : V → AddMonoidAlgebra (ZMod 2) (DropIndex (Fintype.card U) r →₀ ℤ))
    (himages : ∀ v, positiveDegree (images v) ≤ 1)
    (p : MvPolynomial V (ZMod 2)) (hp : p.totalDegree < d)
    (hnonzero : MvPolynomial.aeval images p ≠ 0)
    (marker : A → ℕ) (count : A → T → ℕ)
    (a : A → DropIndex (Fintype.card U) r →₀ ℤ) (c : A → ZMod 2)
    (g : A → AddMonoidAlgebra (ZMod 2) (DropIndex (Fintype.card U) r →₀ ℤ))
    (hm : ∀ i ∈ s, 1 ≤ marker i + ∑ t, count i t)
    (hsize : ∀ i ∈ s, marker i + (∑ t, count i t) ≤ d)
    (ha : ∀ i ∈ s, ∀ j, a i j = repeatedDifference
      (coverageBlock sets (count i) (marker i) index) r j)
    (hneg : ∀ i ∈ s, negativeDegree (g i) ≤ d - (marker i + ∑ t, count i t))
    (heq : (∑ i ∈ s, AddMonoidAlgebra.single (a i) (c i) * g i) =
      MvPolynomial.aeval images p) : HasExactCover sets := by
  classical
  have hnonconstant_false : ¬ ∀ i ∈ s, ∃ j,
      coverageBlock sets (count i) (marker i) index j ≠
        coverageBlock sets (count i) (marker i) index 0 := by
    intro hnonconstant
    have hpos : ∀ i ∈ s, 2*d+1 ≤ positiveWeight (a i) := by
      intro i hi
      have hrpos := nonconstant_repeated_positive_support
        (coverageBlock sets (count i) (marker i) index) r (by omega) (hnonconstant i hi)
      have he : positive (a i) = positive
          (repeatedDifference (coverageBlock sets (count i) (marker i) index) r) := by
        congr 1
        funext j
        exact ha i hi j
      unfold positiveWeight
      rw [he]
      omega
    exact hnonzero (no_low_degree_cancellation s images himages p d hp a c g
      (fun i => marker i + ∑ t, count i t) hm hpos hneg heq)
  push_neg at hnonconstant_false
  obtain ⟨i, hi, hconstant⟩ := hnonconstant_false
  exact constant_block_gives_exact_cover sets q hq huniv htriple index
    (marker i) (count i) (hm i hi) (le_trans (hsize i hi) hd) hconstant

end TwelveSeats.RepeatedLaurentX3C



/-! Certificate-to-X3C reduction conditional on the explicit Laurent images
of the underlying CNF. The next obligation is to construct those images and
prove they satisfy the listed local and source identities. -/

set_option maxHeartbeats 1600000

namespace TwelveSeats.IPSRepeatedCover

open scoped BigOperators
open X3CCountingAux TwelveSeats.LaurentSupport TwelveSeats.RepeatedDropSupport
open TwelveSeats.RepeatedLaurentX3C TwelveSeats.EvalDifferenceDegree
open TwelveSeats.IPSExtractSupport TwelveSeats.IPSFactorization

noncomputable section

variable {X Y U T : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype T]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq T]

abbrev I (U : Type) [Fintype U] (r : ℕ) := DropIndex (Fintype.card U) r


/-- These hypotheses are the precise remaining bridge to the explicitly
encoded CNF: local images of its input variables and clause/Boolean sources,
all-one probe, and Laurent exponents of its positive sink rules. -/
theorem certificate_gives_exact_cover (sets : T → Finset U) (q : ℕ) (hq : 1 ≤ q)
    (huniv : Fintype.card U = 3*q) (htriple : ∀ t, (sets t).card = 3)
    (index : Fin (Fintype.card U+1) ≃ Option U) (d : ℕ) (hd : 1 ≤ d)
    (hbudget : d ≤ q+2) (r : ℕ) (hr : 2*d+1 ≤ r)
    (localImages : X ⊕ Y → Q (I U r))
    (sinkExps : Option T → E (I U r)) (probe : Q (I U r) →ₐ[F] F)
    (hchar : ∀ a : Q (I U r), a+a=0)
    (hpos : ∀ a, positiveDegree (localImages a) ≤ 1)
    (hneg : ∀ a, negativeDegree (localImages a) ≤ 1)
    (hsource : ∀ y : Y, probe (localImages (.inr y)) = 0)
    (hexps : ∀ rule j, sinkExps rule j = repeatedDifference (ruleBlock sets index rule) r j)
    (p : P (V X Y (Option T))) (hdegree : p.totalDegree ≤ d)
    (hweak : ∀ (x : X → F) (switch : F),
      MvPolynomial.eval (weakValuation (T := Option T) x switch) p = 0)
    (hzeroSlice : MvPolynomial.aeval
      (Sum.elim localImages (fun c => algebraMap F (Q (I U r))
        ((zeroSwitchControl (T := Option T)) c))) p = 1)
    (honeSlice : MvPolynomial.aeval (fullImages localImages sinkExps) p = 1) :
    HasExactCover sets := by
  classical
  let Qdiff := MvPolynomial.aeval (images (zeroSwitchControl (T := Option T))) p +
    MvPolynomial.aeval (images (oneSwitchControl (T := Option T))) p
  have hw := weak_strong_extract_difference localImages probe hsource p d hd hdegree hweak hzeroSlice
  change Qdiff.totalDegree < d ∧ MvPolynomial.aeval localImages Qdiff ≠ 0 at hw
  let s : Finset (V X Y (Option T) →₀ ℕ) := p.support.filter fun e =>
    ∃ rule : Option T, e (sinkVar rule) ≠ 0
  let marker := fun e : V X Y (Option T) →₀ ℕ => e (sinkVar none)
  let count := fun e : V X Y (Option T) →₀ ℕ => fun t : T => e (sinkVar (some t))
  let a := fun e : V X Y (Option T) →₀ ℕ => totalSinkExponent e sinkExps
  let g := fun e : V X Y (Option T) →₀ ℕ =>
    otherFactor e (MvPolynomial.coeff e p) localImages sinkExps
  have hm_eq (e : V X Y (Option T) →₀ ℕ) :
      marker e + ∑ t, count e t = sinkMass e := by
    simp [marker, count, sinkMass, Fintype.sum_option]
  have hmem (e : V X Y (Option T) →₀ ℕ) (he : e ∈ s) :
      e ∈ p.support ∧ ∃ rule : Option T, e (sinkVar rule) ≠ 0 := by
    simpa [s] using he
  have hmass (e : V X Y (Option T) →₀ ℕ) (he : e ∈ s) : sinkMass e ≤ d := by
    have hedeg := MvPolynomial.le_totalDegree (hmem e he).1
    have hs := exponent_mass_split e
    omega
  have ha (e : V X Y (Option T) →₀ ℕ) (he : e ∈ s) (j : I U r) :
      a e j = repeatedDifference (coverageBlock sets (count e) (marker e) index) r j := by
    rw [aggregate_rule_exponents sets index (marker e) (count e) r j]
    change (∑ rule : Option T, e (sinkVar rule) • sinkExps rule) j = _
    rw [Finsupp.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro rule _
    rw [Finsupp.nsmul_apply, Int.nsmul_eq_mul, hexps]
    cases rule <;> rfl
  have heq : (∑ e ∈ s, AddMonoidAlgebra.single (a e) (1 : F) * g e) =
      MvPolynomial.aeval localImages Qdiff := by
    have hs := difference_witness_is_sink_sum localImages
      (fun rule => AddMonoidAlgebra.single (sinkExps rule) 1) hchar p hzeroSlice honeSlice
    change MvPolynomial.aeval localImages Qdiff =
      ∑ e ∈ s, MvPolynomial.aeval (fullImages localImages sinkExps)
        (MvPolynomial.monomial e (MvPolynomial.coeff e p)) at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro e _
    exact (monomial_factorization localImages sinkExps e (MvPolynomial.coeff e p)).symm
  apply nonzero_laurent_witness_gives_exact_cover sets q hq huniv htriple index d hbudget r hr
    s localImages hpos Qdiff hw.1 hw.2 marker count a (fun _ => 1) g
  · intro e he
    rw [hm_eq]
    exact sinkMass_positive e (hmem e he).2
  · intro e he
    rw [hm_eq]
    exact hmass e he
  · exact ha
  · intro e he
    rw [hm_eq]
    exact otherFactor_budget localImages sinkExps hneg e (MvPolynomial.coeff e p) d
      ((MvPolynomial.le_totalDegree (hmem e he).1).trans hdegree)
  · exact heq

end
end TwelveSeats.IPSRepeatedCover



/-! The exact-cover side of the repeated-block CNF construction. This
constructs the actual source-polynomial certificate; it is not the converse. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSRepeatedUpper

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.ExactCoverProducts

noncomputable section

variable {U T : Type} [Fintype U] [DecidableEq U] [DecidableEq T]



def repeatedChosen (chosen : Finset T) : Finset (Option T) :=
  insert none (chosen.image some)

theorem repeated_cover (r : ℕ) (sets : T → Finset U) (chosen : Finset T)
    (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1) :
    ∀ p : Fin r × Option U,
      ((repeatedChosen chosen).filter fun t => p ∈ repeatedSets r sets t).card = 1 := by
  classical
  rintro ⟨b, u⟩
  cases u with
  | none =>
      apply Finset.card_eq_one_iff_existsUnique.mpr
      refine ⟨none, ?_, ?_⟩
      · change none ∈ (repeatedChosen chosen).filter
          (fun t => (b, none) ∈ repeatedSets r sets t)
        apply Finset.mem_filter.mpr
        constructor <;> simp [repeatedChosen, repeatedSets]
      · intro v hv
        change v ∈ (repeatedChosen chosen).filter
          (fun t => (b, none) ∈ repeatedSets r sets t) at hv
        have hm := (Finset.mem_filter.mp hv).2
        cases v with
        | none => rfl
        | some t => simp [repeatedSets] at hm
  | some u =>
      obtain ⟨t, ht, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp (hcover u)
      have ht' : t ∈ chosen ∧ u ∈ sets t := by simpa using ht
      apply Finset.card_eq_one_iff_existsUnique.mpr
      refine ⟨some t, ?_, ?_⟩
      · change some t ∈ (repeatedChosen chosen).filter
          (fun t => (b, some u) ∈ repeatedSets r sets t)
        apply Finset.mem_filter.mpr
        constructor
        · simp [repeatedChosen, ht'.1]
        · simp [repeatedSets, ht'.2]
      · intro v hv
        change v ∈ (repeatedChosen chosen).filter
          (fun t => (b, some u) ∈ repeatedSets r sets t) at hv
        obtain ⟨hc, hm⟩ := Finset.mem_filter.mp hv
        cases v with
        | none => simp [repeatedSets] at hm
        | some j =>
            have hj1 : j ∈ chosen := by simpa [repeatedChosen] using hc
            have hj2 : u ∈ sets j := by simpa [repeatedSets] using hm
            have he : j = t := hu j (by simp [hj1, hj2])
            simp [he]

theorem repeated_card (chosen : Finset T) :
    (repeatedChosen chosen).card = chosen.card + 1 := by
  classical
  simp [repeatedChosen, Finset.card_image_of_injective _ (Option.some_injective T)]





/-- The exact-cover certificate works for any prescribed chain order whose
first node is the initial node, not merely for an existentially chosen order. -/
theorem exact_cover_gives_fixed_order_certificate (r q : ℕ)
    (sets : T → Finset U)
    (huniv : Fintype.card U = 3*q) (htriple : ∀ t, (sets t).card = 3)
    (chosen : Finset T)
    (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1)
    (order : Fin (N (Fin r × Option U)) ≃ Option (Fin r × Option U))
    (hfirst : order 0 = none) :
    ∃ p : P (Slot (Fin (N (Fin r × Option U))) (Option T)),
      p.totalDegree ≤ q + 2 ∧
      MvPolynomial.aeval
        (fun _ : Slot (Fin (N (Fin r × Option U))) (Option T) =>
          (0 : P (V (Fin r × Option U)))) p = 0 ∧
      MvPolynomial.aeval (actualImages (repeatedSets r sets) order) p = 1 := by
  classical
  have hne : (repeatedChosen chosen).Nonempty := ⟨none, by simp [repeatedChosen]⟩
  obtain ⟨p, hd, hw, hs⟩ := exact_cover_has_formal_certificate
    (repeatedSets r sets) (repeatedChosen chosen) hne
    (repeated_cover r sets chosen hcover) order hfirst
  have hc : chosen.card = q := selected_card sets chosen hcover q huniv htriple
  refine ⟨p, ?_, hw, hs⟩
  simpa [repeated_card, hc, Nat.add_assoc] using hd

end
end TwelveSeats.IPSRepeatedUpper



/-! Explicit order of the repeated-block chain. This is an encoding lemma,
not the unresolved certificate lower bound. -/

namespace TwelveSeats.IPSCnfOrder

open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSRepeatedUpper

variable {U : Type} [Fintype U]







theorem markerFirstIndex_zero (n : ℕ) : markerFirstIndex n 0 = none := rfl

theorem markerFirstIndex_succ (n : ℕ) (i : Fin n) :
    markerFirstIndex n i.succ = some i := rfl





theorem encodeOrder_none (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    encodeOrder r index none = 0 := by
  apply Fin.ext
  rfl

theorem repeatedOrder_head (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    repeatedOrder r index 0 = none := by
  apply (encodeOrder r index).injective
  simp [repeatedOrder, encodeOrder_none]

theorem encodeOrder_position (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U)
    (b : Fin r) (i : Fin (Fintype.card U + 1)) :
    (encodeOrder r index (some (b, index i))).val =
      1 + b.val * (Fintype.card U + 1) + i.val := by
  simp [encodeOrder, optionAsSum, Equiv.trans_apply, Equiv.sumCongr,
    Equiv.prodCongr, finSumFinEquiv, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]



theorem variableNumbering_chain (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (N (Fin r × Option U))) :
    variableNumbering r index (.inl (repeatedOrder r index i)) = i.castSucc := by
  apply Fin.ext
  simp [variableNumbering, Equiv.trans_apply, Equiv.sumCongr, finSumFinEquiv]

theorem variableNumbering_sink (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    variableNumbering r index (.inr PUnit.unit) = Fin.last (N (Fin r × Option U)) := by
  apply Fin.ext
  simp [variableNumbering, Equiv.trans_apply, Equiv.sumCongr, finSumFinEquiv, unitAsFin]

theorem variableNumbering_position (r : ℕ)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (b : Fin r) (i : Fin (Fintype.card U + 1)) :
    (variableNumbering r index (.inl (some (b, index i)))).val =
      1 + b.val * (Fintype.card U + 1) + i.val := by
  simp [variableNumbering, repeatedOrder, Equiv.trans_apply, Equiv.sumCongr,
    finSumFinEquiv, encodeOrder_position]

/-- Exact covers give low-degree certificates for the explicit repeated
block order used by the lower-bound construction. -/
theorem exact_cover_certificate_in_repeated_order
    {T : Type} [DecidableEq U] [DecidableEq T] (r q : ℕ)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (sets : T → Finset U)
    (huniv : Fintype.card U = 3*q) (htriple : ∀ t, (sets t).card = 3)
    (chosen : Finset T)
    (hcover : ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1) :
    ∃ p : P (Slot (Fin (N (Fin r × Option U))) (Option T)),
      p.totalDegree ≤ q + 2 ∧
      MvPolynomial.aeval
        (fun _ : Slot (Fin (N (Fin r × Option U))) (Option T) =>
          (0 : P (V (Fin r × Option U)))) p = 0 ∧
      MvPolynomial.aeval (actualImages (repeatedSets r sets) (repeatedOrder r index)) p = 1 :=
  exact_cover_gives_fixed_order_certificate r q sets huniv htriple chosen hcover
    (repeatedOrder r index) (repeatedOrder_head r index)

end TwelveSeats.IPSCnfOrder



/-! Concrete repeated-block facts for the actual sink clauses.  This file
keeps the unresolved IPS-source substitution bridge explicit: these lemmas
identify the Laurent exponent of each real rule and of every rule multiset,
but do not assume those images for an arbitrary IPS certificate. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSActualLower

open scoped BigOperators
open X3CCountingAux TwelveSeats.RepeatedDropSupport TwelveSeats.LaurentSupport

variable {U T : Type} [Fintype U] [Fintype T] [DecidableEq U]

abbrev ActualDropIndex (r : ℕ) := DropIndex (Fintype.card U) r
/-- Split a finite linear block into its nonterminal positions and its last
position. The implementation follows `Fin.lastCases`, not a choice of
enumeration. -/
def finLastSplit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ (PUnit : Type) where
  toFun := Fin.lastCases (Sum.inr PUnit.unit) (fun i => Sum.inl i)
  invFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  left_inv := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.lastCases_last]
    · intro j
      simp [Fin.lastCases_castSucc]
  right_inv := by
    intro x
    cases x with
    | inl i => simp [Fin.lastCases_castSucc]
    | inr u => cases u; simp [Fin.lastCases_last]

def prodUnitEquiv (α : Type) : α × (PUnit : Type) ≃ α where
  toFun := Prod.fst
  invFun := fun a => (a, PUnit.unit)
  left_inv := by rintro ⟨a, u⟩; cases u; rfl
  right_inv := by intro a; rfl

/-- Split block indices into nonfinal blocks and the final block. -/
def finBlockLastSplit (r : ℕ) (hr : 1 ≤ r) :
    Fin r ≃ Fin (r - 1) ⊕ PUnit where
  toFun i := if h : i.val < r - 1 then Sum.inl ⟨i.val, h⟩ else Sum.inr PUnit.unit
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr _ => ⟨r - 1, by omega⟩
  left_inv := by
    intro i
    by_cases h : i.val < r - 1
    · simp [h]
    · have hv : i.val = r - 1 := by omega
      apply Fin.ext
      simpa [h] using hv.symm
  right_inv := by
    intro x
    cases x with
    | inl i => simp
    | inr u => cases u; simp

def finalBlockIndex (r : ℕ) (hr : 1 ≤ r) : Fin r :=
  ⟨r - 1, by omega⟩





/-- Explicit repeated-block coordinate bijection. Internal transitions are
indexed by `(block, position)`; each nonfinal block end is its wrap
coordinate; the final block end is the terminal coordinate. -/
def positionToDrop (n r : ℕ) (hr : 1 ≤ r) :
    (Fin r × Fin (n + 1)) ≃ DropIndex n r :=
  ((Equiv.prodCongr (Equiv.refl (Fin r)) (finLastSplit n)).trans
      (Equiv.prodSumDistrib (Fin r) (Fin n) (PUnit : Type))).trans
    (Equiv.sumCongr (Equiv.refl (Fin r × Fin n))
      ((prodUnitEquiv (Fin r)).trans (finBlockLastSplit r hr)))

/-- Position-to-coordinate is computed by the displayed repeated order. -/
theorem positionToDrop_internal (n r : ℕ) (hr : 1 ≤ r)
    (b : Fin r) (i : Fin n) :
    positionToDrop n r hr (b, i.castSucc) = .inl (b, i) := by
  simp [positionToDrop, finLastSplit, Equiv.prodCongr, Equiv.prodSumDistrib,
    Equiv.sumCongr, Equiv.trans_apply]

/-- The last position of each nonfinal block is the corresponding wrap
coordinate. -/
theorem positionToDrop_nonfinal_last (n r : ℕ) (hr : 1 ≤ r)
    (b : Fin r) (hb : b.val < r - 1) :
    positionToDrop n r hr (b, Fin.last n) = .inr (.inl ⟨b.val, hb⟩) := by
  simp [positionToDrop, Equiv.trans_apply, Equiv.prodCongr,
    Equiv.prodSumDistrib, Equiv.sumProdDistrib, Equiv.prodComm,
    Equiv.sumCongr, prodUnitEquiv, finLastSplit, finBlockLastSplit,
    Equiv.cast, Fin.val_cast, hb]


/-- The final block end is the unique terminal coordinate. -/
theorem positionToDrop_final_last (n r : ℕ) (hr : 1 ≤ r) :
    positionToDrop n r hr (finalBlockIndex r hr, Fin.last n) =
      .inr (.inr PUnit.unit) := by
  simp [positionToDrop, Equiv.trans_apply, Equiv.prodCongr,
    Equiv.prodSumDistrib, Equiv.sumProdDistrib, Equiv.prodComm,
    Equiv.sumCongr, prodUnitEquiv, finLastSplit, finBlockLastSplit,
    finalBlockIndex]

/-- The predecessor in the repeated linear order: within a block use the
previous position; at a block head use the preceding block's last position;
only the global head has no predecessor. -/
def previousPosition {n r : ℕ} (p : Fin r × Fin (n + 1)) :
    Option (Fin r × Fin (n + 1)) :=
  if hi : p.2.val = 0 then
    if hb : p.1.val = 0 then none
    else some (⟨p.1.val - 1, by omega⟩, Fin.last n)
  else
    some (p.1, ⟨p.2.val - 1, by omega⟩)

def firstPosition (n r : ℕ) (hr : 1 ≤ r) : Fin r × Fin (n + 1) :=
  (⟨0, by omega⟩, ⟨0, by omega⟩)

theorem previousPosition_global_head {n r : ℕ} (hr : 1 ≤ r) :
    previousPosition (firstPosition n r hr) = none := by
  simp [previousPosition, firstPosition]




/-- Successor in the same repeated linear order; the global final position
has no successor. -/
def successorPosition {n r : ℕ} (p : Fin r × Fin (n + 1)) :
    Option (Fin r × Fin (n + 1)) :=
  if hi : p.2.val < n then
    some (p.1, ⟨p.2.val + 1, by omega⟩)
  else if hb : p.1.val < r - 1 then
    some (⟨p.1.val + 1, by omega⟩, ⟨0, by omega⟩)
  else none

theorem previous_of_successor {n r : ℕ} {p q : Fin r × Fin (n + 1)}
    (h : successorPosition p = some q) : previousPosition q = some p := by
  rcases p with ⟨b, i⟩
  by_cases hi : i.val < n
  · simp [successorPosition, hi] at h
    subst q
    simp [previousPosition, Fin.val_mk, hi]
  · by_cases hb : b.val < r - 1
    · simp [successorPosition, hi, hb] at h
      subst q
      have hiLast : i = Fin.last n := by
        apply Fin.ext
        have hiVal : i.val = n := by omega
        simpa using hiVal
      subst i
      simp [previousPosition, Fin.val_mk, hb]
    · simp [successorPosition, hi, hb] at h
theorem successor_of_previous {n r : ℕ} {p q : Fin r × Fin (n + 1)}
    (h : previousPosition p = some q) : successorPosition q = some p := by
  rcases p with ⟨b, i⟩
  by_cases hi : i.val = 0
  · simp [previousPosition, hi] at h
    by_cases hb : b.val = 0
    · simp [previousPosition, hi, hb] at h
    · rcases h with ⟨_, rfl⟩
      have hblock : b.val - 1 < r - 1 := by omega
      simp [successorPosition, hblock]
      constructor
      · apply Fin.ext
        have hbpos : 0 < b.val := by omega
        exact Nat.sub_add_cancel hbpos
      · apply Fin.ext
        simpa using hi.symm
  · simp [previousPosition, hi] at h
    subst q
    have hq : (i.val - 1) < n := by omega
    simp [successorPosition, hq]
    apply Fin.ext
    have hipos : 0 < i.val := by omega
    exact Nat.sub_add_cancel hipos



/-- A consecutive-prefix ratio has at most one positive and one negative
coordinate, regardless of whether its predecessor lies in this block or
the previous block. -/
noncomputable def ratioExponent {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1)) : DropIndex n r →₀ ℤ :=
  Finsupp.single (positionToDrop n r hr current) 1 -
    Finsupp.single (positionToDrop n r hr previous) 1

theorem ratio_positive_weight_le_one {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1)) :
    positiveWeight (ratioExponent hr current previous) ≤ 1 := by
  classical
  unfold positiveWeight
  have hs : positive (ratioExponent hr current previous) ⊆
      {positionToDrop n r hr current} := by
    intro a ha
    simp only [positive, Finset.mem_filter] at ha
    simp only [Finset.mem_singleton]
    by_contra hne
    have hcoeff := ha.2
    simp [ratioExponent, Finsupp.sub_apply, Finsupp.single_apply, hne] at hcoeff
    by_cases hp : positionToDrop n r hr previous = a <;> simp [hp] at hcoeff
  calc
    (positive (ratioExponent hr current previous)).card ≤
        ({positionToDrop n r hr current} : Finset (DropIndex n r)).card :=
      Finset.card_le_card hs
    _ = 1 := Finset.card_singleton _

theorem ratio_negative_weight_le_one {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1)) :
    negativeWeight (ratioExponent hr current previous) ≤ 1 := by
  classical
  unfold negativeWeight
  have hs : negative (ratioExponent hr current previous) ⊆
      {positionToDrop n r hr previous} := by
    intro a ha
    simp only [negative, Finset.mem_filter] at ha
    simp only [Finset.mem_singleton]
    by_contra hne
    have hcoeff := ha.2
    simp [ratioExponent, Finsupp.sub_apply, Finsupp.single_apply, hne] at hcoeff
    by_cases hp : positionToDrop n r hr current = a <;> simp [hp] at hcoeff
  calc
    (negative (ratioExponent hr current previous)).card ≤
        ({positionToDrop n r hr previous} : Finset (DropIndex n r)).card :=
      Finset.card_le_card hs
    _ = 1 := Finset.card_singleton _


theorem positiveWeight_single_one {I : Type} [Fintype I] [DecidableEq I]
    (i : I) : positiveWeight (Finsupp.single i (1 : ℤ)) ≤ 1 := by
  classical
  unfold positiveWeight
  have hs : positive (Finsupp.single i (1 : ℤ)) ⊆ {i} := by
    intro j hj
    simp only [positive, Finset.mem_filter] at hj
    simp only [Finset.mem_singleton]
    by_contra hne
    have hcoeff := hj.2
    simp [Finsupp.single_apply, hne] at hcoeff
  calc
    (positive (Finsupp.single i (1 : ℤ))).card ≤ ({i} : Finset I).card :=
      Finset.card_le_card hs
    _ = 1 := Finset.card_singleton _

theorem negativeWeight_single_one {I : Type} [Fintype I] [DecidableEq I]
    (i : I) : negativeWeight (Finsupp.single i (1 : ℤ)) = 0 := by
  classical
  have hs : negative (Finsupp.single i (1 : ℤ)) = ∅ := by
    ext j
    by_cases h : i = j
    · subst j
      simp [negative, Finsupp.single_apply]
    · simp [negative, Finsupp.single_apply, h]
  simp [negativeWeight, hs]

/-- Exponent of the true input-variable image at one chain position:
`p_current / p_previous`, with the global head equal to `p_current`. -/
noncomputable def nodeRatioExponent {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) : DropIndex n r →₀ ℤ :=
  match previousPosition p with
  | none => Finsupp.single (positionToDrop n r hr p) 1
  | some previous => ratioExponent hr p previous
theorem nodeRatioExponent_apply {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) (j : DropIndex n r) :
    nodeRatioExponent hr p j =
      (if positionToDrop n r hr p = j then (1 : ℤ) else 0) -
        (match previousPosition p with
        | none => 0
        | some previous =>
            if positionToDrop n r hr previous = j then 1 else 0) := by
  cases h : previousPosition p <;>
    simp [nodeRatioExponent, h, ratioExponent, Finsupp.single_apply]
/-- Scalar coordinate form of the selected-node exponent sum before the
three coordinate cases are identified with `repeatedDifference`. -/
theorem selectedNodeExponent_apply {n r : ℕ} (hr : 1 ≤ r)
    (v : Fin (n + 1) → ℕ) (j : DropIndex n r) :
    (∑ p : Fin r × Fin (n + 1),
      (v p.2 : ℤ) * nodeRatioExponent hr p j) =
      (v ((positionToDrop n r hr).symm j).2 : ℤ) -
        (match successorPosition ((positionToDrop n r hr).symm j) with
        | none => 0
        | some q => (v q.2 : ℤ)) := by
  classical
  let p₀ := (positionToDrop n r hr).symm j
  let currentTerm (p : Fin r × Fin (n + 1)) :=
    if positionToDrop n r hr p = j then (v p.2 : ℤ) else 0
  let previousTerm (p : Fin r × Fin (n + 1)) :=
    match previousPosition p with
    | none => 0
    | some prev =>
        if positionToDrop n r hr prev = j then (v p.2 : ℤ) else 0
  have hpos : (∑ p : Fin r × Fin (n + 1), currentTerm p) =
      (v p₀.2 : ℤ) := by
    calc
      (∑ p : Fin r × Fin (n + 1), currentTerm p) =
          ∑ k : DropIndex n r,
            if k = j then (v ((positionToDrop n r hr).symm k).2 : ℤ) else 0 := by
        apply Fintype.sum_equiv (positionToDrop n r hr)
        intro p
        simp [currentTerm]
      _ = (v p₀.2 : ℤ) := by
        rw [Fintype.sum_ite_eq']
  have hneg (q : Fin r × Fin (n + 1))
      (hq : successorPosition p₀ = some q) :
      (∑ p : Fin r × Fin (n + 1), previousTerm p) =
        (v q.2 : ℤ) := by
    have hp₀ : previousPosition q = some p₀ :=
      previous_of_successor hq
    calc
      (∑ p : Fin r × Fin (n + 1), previousTerm p) = previousTerm q :=
        Fintype.sum_eq_single q (by
          intro p hpq
          cases hprev : previousPosition p with
          | none => simp [previousTerm, hprev]
          | some prev =>
              by_cases heq : positionToDrop n r hr prev = j
              · have hprevEq : prev = p₀ := by
                  apply (positionToDrop n r hr).injective
                  simpa [p₀] using heq
                have hs := successor_of_previous (by simpa [hprevEq] using hprev)
                have hpEq : q = p := Option.some.inj (hq.symm.trans hs)
                exact (hpq hpEq.symm).elim
              · simp [previousTerm, hprev, heq])
      _ = (v q.2 : ℤ) := by simp [previousTerm, hp₀, p₀]
  have hnegNone : successorPosition p₀ = none →
      (∑ p : Fin r × Fin (n + 1), previousTerm p) = 0 := by
    intro hnone
    apply Fintype.sum_eq_zero
    intro p
    cases hprev : previousPosition p with
    | none => simp [previousTerm, hprev]
    | some prev =>
        by_cases heq : positionToDrop n r hr prev = j
        · have hprevEq : prev = p₀ := by
            apply (positionToDrop n r hr).injective
            simpa [p₀] using heq
          have hs := successor_of_previous (by simpa [hprevEq] using hprev)
          rw [hnone] at hs
          cases hs
        · simp [previousTerm, hprev, heq]
  have hsum :
      (∑ p : Fin r × Fin (n + 1),
        (v p.2 : ℤ) * nodeRatioExponent hr p j) =
      (∑ p : Fin r × Fin (n + 1), currentTerm p) -
        (∑ p : Fin r × Fin (n + 1), previousTerm p) := by
    calc
      (∑ p : Fin r × Fin (n + 1),
          (v p.2 : ℤ) * nodeRatioExponent hr p j) =
        ∑ p : Fin r × Fin (n + 1), (currentTerm p - previousTerm p) := by
          apply Fintype.sum_congr
          intro p
          rw [nodeRatioExponent_apply]
          cases hprev : previousPosition p with
          | none =>
              simp [currentTerm, previousTerm, hprev, mul_sub]
          | some prev =>
              by_cases hc : positionToDrop n r hr p = j <;>
                by_cases hp : positionToDrop n r hr prev = j <;>
                simp [currentTerm, previousTerm, hprev, hc, hp, mul_sub]
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hsum, hpos]
  cases hs : successorPosition p₀ with
  | none => rw [hnegNone hs]
  | some q => rw [hneg q hs]

/-- Each actual sink coordinate is precisely the repeated-block difference
at the corresponding repeated position. -/
theorem selectedNodeExponent_eq_repeatedDifference {n r : ℕ}
    (hr : 1 ≤ r) (v : Fin (n + 1) → ℕ) (j : DropIndex n r) :
    (∑ p : Fin r × Fin (n + 1),
      (v p.2 : ℤ) * nodeRatioExponent hr p j) =
      repeatedDifference v r j := by
  classical
  cases j with
  | inl x =>
      rcases x with ⟨b, i⟩
      let p₀ := (positionToDrop n r hr).symm (.inl (b, i))
      have hp₀ : p₀ = (b, i.castSucc) := by
        apply (positionToDrop n r hr).injective
        simpa [p₀] using (positionToDrop_internal n r hr b i).symm
      have hsucc : successorPosition p₀ = some (b, i.succ) := by
        rw [hp₀]
        simp [successorPosition, i.isLt, Fin.succ]
      have hp₀' :
          (positionToDrop n r hr).symm (.inl (b, i)) = (b, i.castSucc) := by
        simpa [p₀] using hp₀
      have hsucc' :
          successorPosition ((positionToDrop n r hr).symm (.inl (b, i))) =
            some (b, i.succ) := by
        simpa [p₀] using hsucc
      have hsucc₂ : successorPosition (b, i.castSucc) = some (b, i.succ) := by
        simpa [p₀, hp₀] using hsucc
      rw [selectedNodeExponent_apply]
      simp [hp₀', hsucc₂, repeatedDifference]
  | inr x =>
      cases x with
      | inl b =>
          let b' : Fin r := ⟨b.val, by omega⟩
          let p₀ := (positionToDrop n r hr).symm (.inr (.inl b))
          have hb' : b'.val < r - 1 := b.isLt
          have hp₀ : p₀ = (b', Fin.last n) := by
            apply (positionToDrop n r hr).injective
            simpa [p₀, b'] using
              (positionToDrop_nonfinal_last n r hr b' hb').symm
          let q : Fin r × Fin (n + 1) :=
            (⟨b.val + 1, by omega⟩, ⟨0, by omega⟩)
          have hsucc : successorPosition p₀ = some q := by
            rw [hp₀]
            simp [successorPosition, q, b', hb']
          have hp₀' :
              (positionToDrop n r hr).symm (.inr (.inl b)) = (b', Fin.last n) := by
            simpa [p₀] using hp₀
          have hsucc' :
              successorPosition ((positionToDrop n r hr).symm (.inr (.inl b))) =
                some q := by
            simpa [p₀] using hsucc
          have hsucc₂ : successorPosition (b', Fin.last n) = some q := by
            simpa [p₀, hp₀] using hsucc
          rw [selectedNodeExponent_apply]
          simp [hp₀', hsucc₂, repeatedDifference, b', q]
      | inr u =>
          cases u
          let p₀ := (positionToDrop n r hr).symm (.inr (.inr PUnit.unit))
          have hp₀ : p₀ = (finalBlockIndex r hr, Fin.last n) := by
            apply (positionToDrop n r hr).injective
            simpa [p₀] using (positionToDrop_final_last n r hr).symm
          have hsucc : successorPosition p₀ = none := by
            rw [hp₀]
            simp [successorPosition, finalBlockIndex]
          have hp₀' :
              (positionToDrop n r hr).symm (.inr (.inr PUnit.unit)) =
                (finalBlockIndex r hr, Fin.last n) := by
            simpa [p₀] using hp₀
          have hsucc' :
              successorPosition
                ((positionToDrop n r hr).symm (.inr (.inr PUnit.unit))) = none := by
            simpa [p₀] using hsucc
          have hsucc₂ :
              successorPosition (finalBlockIndex r hr, Fin.last n) = none := by
            simpa [p₀, hp₀] using hsucc
          rw [selectedNodeExponent_apply]
          simp [hp₀', successorPosition, repeatedDifference, finalBlockIndex]

theorem nodeRatio_positive_weight_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    positiveWeight (nodeRatioExponent hr p) ≤ 1 := by
  cases h : previousPosition p with
  | none =>
      simpa [nodeRatioExponent, h] using
        (positiveWeight_single_one (positionToDrop n r hr p))
  | some previous =>
      simpa [nodeRatioExponent, h] using
        (ratio_positive_weight_le_one hr p previous)

theorem nodeRatio_negative_weight_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    negativeWeight (nodeRatioExponent hr p) ≤ 1 := by
  cases h : previousPosition p with
  | none =>
      simp [nodeRatioExponent, h, negativeWeight_single_one]
  | some previous =>
      simpa [nodeRatioExponent, h] using
        (ratio_negative_weight_le_one hr p previous)
abbrev ActualLaurent (n r : ℕ) :=
  AddMonoidAlgebra (ZMod 2) (DropIndex n r →₀ ℤ)

/-- Actual input-variable Laurent monomial given by the adjacent prefix
ratio, with the first chain variable mapped to its prefix monomial. -/
noncomputable def actualNodeImage {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) : ActualLaurent n r :=
  AddMonoidAlgebra.single (nodeRatioExponent hr p) 1
/-- Multiplicative augmentation sending every Laurent monomial to one. -/
def actualAllOneCharacter {n r : ℕ} :
    Multiplicative (DropIndex n r →₀ ℤ) →* ZMod 2 where
  toFun := fun _ => 1
  map_one' := rfl
  map_mul' := by intros; simp

noncomputable def actualAllOneProbe {n r : ℕ} :
    ActualLaurent n r →ₐ[ZMod 2] ZMod 2 :=
  AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) (DropIndex n r →₀ ℤ)
    (actualAllOneCharacter (n := n) (r := r))
/-- The distinguished first full-prefix variable is specialized to one. -/
theorem actualLaurent_one_add_one {n r : ℕ} :
    (1 : ActualLaurent n r) + 1 = 0 := by
  classical
  ext e
  by_cases h : e = 0
  · subst e
    simp [AddMonoidAlgebra.one_def, CharTwo.add_self_eq_zero]
  · simp [AddMonoidAlgebra.one_def, h]

noncomputable def actualInitialNodeImage {n r : ℕ} : ActualLaurent n r := 1


theorem actualInitialNodeImage_allOne {n r : ℕ} :
    actualAllOneProbe (actualInitialNodeImage (n := n) (r := r)) = 1 := by
  simpa [actualInitialNodeImage] using (map_one actualAllOneProbe)








theorem actualAllOneProbe_single {n r : ℕ} (e : DropIndex n r →₀ ℤ) :
    actualAllOneProbe (AddMonoidAlgebra.single e 1) = 1 := by
  simp [actualAllOneProbe, AddMonoidAlgebra.lift_single, actualAllOneCharacter]

/-- A full-prefix chain clause after its already-telescoped prefix monomial:
the prefix is the predecessor variable and the current input is its ratio. -/
noncomputable def actualAdjacentChainSource {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1)) : ActualLaurent n r :=
  (AddMonoidAlgebra.single
    (Finsupp.single (positionToDrop n r hr previous) (1 : ℤ)) (1 : ZMod 2) :
    ActualLaurent n r) * (1 + actualNodeImage hr current)

theorem actualAdjacentNode_product {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1))
    (hprev : previousPosition current = some previous) :
    (AddMonoidAlgebra.single
      (Finsupp.single (positionToDrop n r hr previous) (1 : ℤ)) (1 : ZMod 2) :
      ActualLaurent n r) * actualNodeImage hr current =
      (AddMonoidAlgebra.single
        (Finsupp.single (positionToDrop n r hr current) (1 : ℤ)) (1 : ZMod 2) :
        ActualLaurent n r) := by
  simp only [actualNodeImage, nodeRatioExponent, hprev, ratioExponent]
  rw [AddMonoidAlgebra.single_mul_single]
  congr 1
  ext j
  simp [Finsupp.single_apply]
theorem actualNodeImage_at_head {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) (hhead : previousPosition p = none) :
    actualNodeImage hr p =
      (AddMonoidAlgebra.single
        (Finsupp.single (positionToDrop n r hr p) (1 : ℤ)) (1 : ZMod 2) :
        ActualLaurent n r) := by
  simp [actualNodeImage, nodeRatioExponent, hhead]

/-- For each finite prefix, it is enough to require predecessor relations
only at the positions used by that prefix. -/
theorem actualFullPrefix_product_telescope {n r : ℕ} (hr : 1 ≤ r)
    (nodes : ℕ → ActualLaurent n r)
    (positions : ℕ → Fin r × Fin (n + 1))
    (hzero : nodes 0 = 1)
    (hhead : previousPosition (positions 0) = none) :
    ∀ i, 2 ≤ i →
      (∀ j, j + 1 < i →
        nodes (j + 1) = actualNodeImage hr (positions j)) →
      (∀ j, j + 2 < i →
        previousPosition (positions (j + 1)) = some (positions j)) →
      (∏ j ∈ Finset.range i, nodes j) =
        (AddMonoidAlgebra.single
          (Finsupp.single (positionToDrop n r hr (positions (i - 2))) (1 : ℤ))
          (1 : ZMod 2) : ActualLaurent n r) := by
  intro i
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
      intro hi hnode hstep
      by_cases hbase : i = 1
      · subst i
        simp only [Finset.prod_range_succ]
        rw [hzero]
        have hfirst := hnode 0 (by omega)
        rw [hfirst, actualNodeImage_at_head hr (positions 0) hhead]
        simp
      · have hi' : 2 ≤ i := by omega
        have hp := ih hi'
          (fun j hj => hnode j (by omega))
          (fun j hj => hstep j (by omega))
        have hni : nodes i = actualNodeImage hr (positions (i - 1)) := by
          have hh := hnode (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at hh
          exact hh
        have hpi : previousPosition (positions (i - 1)) =
            some (positions (i - 2)) := by
          have hh := hstep (i - 2) (by omega)
          have heq : i - 2 + 1 = i - 1 := by omega
          rw [heq] at hh
          exact hh
        calc
          (∏ j ∈ Finset.range (i + 1), nodes j) =
              (AddMonoidAlgebra.single
                (Finsupp.single
                  (positionToDrop n r hr (positions (i - 2))) (1 : ℤ))
                (1 : ZMod 2) : ActualLaurent n r) *
                actualNodeImage hr (positions (i - 1)) := by
            rw [Finset.prod_range_succ, hp, hni]
          _ = (AddMonoidAlgebra.single
                (Finsupp.single
                  (positionToDrop n r hr (positions (i - 1))) (1 : ℤ))
                (1 : ZMod 2) : ActualLaurent n r) :=
            actualAdjacentNode_product hr (positions (i - 1))
              (positions (i - 2)) hpi
          _ = (AddMonoidAlgebra.single
                (Finsupp.single
                  (positionToDrop n r hr (positions ((i + 1) - 2))) (1 : ℤ))
                (1 : ZMod 2) : ActualLaurent n r) := by
            congr 3 <;> congr 2 <;> omega


theorem actualChainClause_from_prefix {n r : ℕ} (hr : 1 ≤ r)
    (nodes : ℕ → ActualLaurent n r) (i : ℕ)
    (current previous : Fin r × Fin (n + 1))
    (hprefix :
      MvPolynomial.aeval nodes
        (TwelveSeats.IPSTransitiveChain.chainPrefix
          (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i) =
        (AddMonoidAlgebra.single
          (Finsupp.single (positionToDrop n r hr previous) (1 : ℤ))
          (1 : ZMod 2) : ActualLaurent n r))
    (hnode : nodes i = actualNodeImage hr current) :
    MvPolynomial.aeval nodes
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i) =
      actualAdjacentChainSource hr current previous := by
  unfold actualAdjacentChainSource
  simp only [TwelveSeats.IPSTransitiveChain.clause, map_mul, map_add, map_one,
    MvPolynomial.aeval_X]
  rw [hprefix, hnode]

theorem actualAdjacentChainSource_eq {n r : ℕ} (hr : 1 ≤ r)
    (current previous : Fin r × Fin (n + 1))
    (hprev : previousPosition current = some previous) :
      actualAdjacentChainSource hr current previous =
      AddMonoidAlgebra.single
          (Finsupp.single (positionToDrop n r hr previous) (1 : ℤ)) (1 : ZMod 2) +
        AddMonoidAlgebra.single
          (Finsupp.single (positionToDrop n r hr current) (1 : ℤ)) (1 : ZMod 2) := by
  unfold actualAdjacentChainSource
  rw [mul_add, mul_one, actualAdjacentNode_product hr current previous hprev]

theorem actualSingle_positiveDegree_le_one {n r : ℕ}
    (j : DropIndex n r) :
      positiveDegree
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ZMod 2)) ≤ 1 := by
  simpa [positiveDegree] using
    (positiveWeight_single_one j)

theorem actualSingle_negativeDegree_le_one {n r : ℕ}
    (j : DropIndex n r) :
    negativeDegree
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ZMod 2)) ≤ 1 := by
  simpa [negativeDegree] using
    (show negativeWeight (Finsupp.single j (1 : ℤ)) ≤ 1 by
      rw [negativeWeight_single_one]
      omega)

theorem actualAdjacentChainSource_positiveDegree_le_one {n r : ℕ}
    (hr : 1 ≤ r) (current previous : Fin r × Fin (n + 1))
    (hprev : previousPosition current = some previous) :
    positiveDegree (actualAdjacentChainSource hr current previous) ≤ 1 := by
  rw [actualAdjacentChainSource_eq hr current previous hprev]
  exact (positiveDegree_add _ _).trans
    (max_le (actualSingle_positiveDegree_le_one _)
      (actualSingle_positiveDegree_le_one _))

theorem actualAdjacentChainSource_negativeDegree_le_one {n r : ℕ}
    (hr : 1 ≤ r) (current previous : Fin r × Fin (n + 1))
    (hprev : previousPosition current = some previous) :
    negativeDegree (actualAdjacentChainSource hr current previous) ≤ 1 := by
  rw [actualAdjacentChainSource_eq hr current previous hprev]
  exact (negativeDegree_add _ _).trans
    (max_le (actualSingle_negativeDegree_le_one _)
      (actualSingle_negativeDegree_le_one _))



theorem actualAllOneProbe_node {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    actualAllOneProbe (actualNodeImage hr p) = 1 := by
  simp [actualNodeImage, actualAllOneProbe_single]



/-- Every full-prefix chain source vanishes after all-one augmentation as soon
as each node variable has its real node-image. -/
theorem actualChainClause_allOne {n r : ℕ} (nodes : ℕ → ActualLaurent n r)
    (hnodes : ∀ i, actualAllOneProbe (nodes i) = 1) (i : ℕ) :
    actualAllOneProbe (MvPolynomial.aeval nodes
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i)) = 0 := by
  classical
  simp [TwelveSeats.IPSTransitiveChain.clause,
    TwelveSeats.IPSTransitiveChain.chainPrefix, map_mul, map_add,
    MvPolynomial.aeval_prod, MvPolynomial.aeval_X, hnodes,
    CharTwo.add_self_eq_zero]


theorem actualRepeatedOrder_position {U : Type} [Fintype U]
    (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U)
    (b : Fin r) (i : Fin (Fintype.card U + 1)) :
    TwelveSeats.IPSCnfOrder.repeatedOrder r index
      ⟨1 + b.val * (Fintype.card U + 1) + i.val, by
        have hm : 0 < Fintype.card U + 1 := by omega
        have hbr : b.val + 1 ≤ r := by omega
        have hle := Nat.mul_le_mul_right (Fintype.card U + 1) hbr
        have hsum :
            (b.val + 1) * (Fintype.card U + 1) =
              b.val * (Fintype.card U + 1) + (Fintype.card U + 1) := by
          simp [Nat.add_mul]
        have hi := i.isLt
        have hstrict :
            b.val * (Fintype.card U + 1) + i.val <
              (b.val + 1) * (Fintype.card U + 1) := by
          rw [hsum]
          omega
        simp [TwelveSeats.IPSCoverUpper.N]
        omega⟩ =
      some (b, index i) := by
  apply (TwelveSeats.IPSCnfOrder.encodeOrder r index).injective
  apply Fin.ext
  simp [TwelveSeats.IPSCnfOrder.repeatedOrder,
    TwelveSeats.IPSCnfOrder.encodeOrder_position]

noncomputable def actualRepeatedNodeImage {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    ActualLaurent (Fintype.card U) r :=
  match TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none => actualInitialNodeImage
  | some (b, u) => actualNodeImage hr (b, index.symm u)

theorem actualRepeatedNodeImage_allOne {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    actualAllOneProbe (actualRepeatedNodeImage r hr index i) = 1 := by
  unfold actualRepeatedNodeImage
  cases TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none => exact actualInitialNodeImage_allOne
  | some p =>
      rcases p with ⟨b, u⟩
      exact actualAllOneProbe_node hr (b, index.symm u)
noncomputable def actualRepeatedNodeSequence {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U) (i : ℕ) :
    ActualLaurent (Fintype.card U) r :=
  if hi : i < TwelveSeats.IPSCoverUpper.N (Fin r × Option U) then
    actualRepeatedNodeImage r hr index ⟨i, hi⟩
  else 1

theorem actualRepeatedNodeSequence_allOne {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U) (i : ℕ) :
    actualAllOneProbe (actualRepeatedNodeSequence r hr index i) = 1 := by
  unfold actualRepeatedNodeSequence
  split
  · exact actualRepeatedNodeImage_allOne r hr index _
  · exact map_one actualAllOneProbe

theorem actualRepeatedChainClause_allOne {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U) (i : ℕ) :
    actualAllOneProbe (MvPolynomial.aeval
      (actualRepeatedNodeSequence r hr index)
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i)) = 0 :=
  actualChainClause_allOne (actualRepeatedNodeSequence r hr index)
    (actualRepeatedNodeSequence_allOne r hr index) i

theorem actualNodeImage_positiveDegree_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    positiveDegree (actualNodeImage hr p) ≤ 1 := by
  simpa [actualNodeImage, positiveDegree, positiveWeight] using
    nodeRatio_positive_weight_le_one hr p

theorem actualNodeImage_negativeDegree_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    negativeDegree (actualNodeImage hr p) ≤ 1 := by
  simpa [actualNodeImage, negativeDegree, negativeWeight] using
    nodeRatio_negative_weight_le_one hr p

theorem positiveWeight_add_self {n r : ℕ} (e : DropIndex n r →₀ ℤ) :
    positiveWeight (e + e) = positiveWeight e := by
  classical
  unfold positiveWeight
  congr 1
  ext j
  simp [positive, Finsupp.add_apply]

theorem negativeWeight_add_self {n r : ℕ} (e : DropIndex n r →₀ ℤ) :
    negativeWeight (e + e) = negativeWeight e := by
  classical
  unfold negativeWeight
  congr 1
  ext j
  simp [negative, Finsupp.add_apply]

theorem actualBooleanSource_positiveDegree_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    positiveDegree (actualNodeImage hr p * actualNodeImage hr p +
      actualNodeImage hr p) ≤ 1 := by
  have hm : actualNodeImage hr p * actualNodeImage hr p =
      AddMonoidAlgebra.single
        (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2) := by
    simp [actualNodeImage, AddMonoidAlgebra.single_mul_single]
  rw [hm]
  calc
    positiveDegree
        (AddMonoidAlgebra.single
          (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2) +
          actualNodeImage hr p) ≤
        max
          (positiveDegree (AddMonoidAlgebra.single
            (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2)))
          (positiveDegree (actualNodeImage hr p)) :=
      positiveDegree_add _ _
    _ ≤ 1 := by
      apply max_le
      · simpa [positiveDegree, positiveWeight] using
          (calc
            positiveWeight (nodeRatioExponent hr p + nodeRatioExponent hr p) =
                positiveWeight (nodeRatioExponent hr p) :=
              positiveWeight_add_self _
            _ ≤ 1 := nodeRatio_positive_weight_le_one hr p)
      · exact actualNodeImage_positiveDegree_le_one hr p

theorem actualBooleanSource_negativeDegree_le_one {n r : ℕ} (hr : 1 ≤ r)
    (p : Fin r × Fin (n + 1)) :
    negativeDegree (actualNodeImage hr p * actualNodeImage hr p +
      actualNodeImage hr p) ≤ 1 := by
  have hm : actualNodeImage hr p * actualNodeImage hr p =
      AddMonoidAlgebra.single
        (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2) := by
    simp [actualNodeImage, AddMonoidAlgebra.single_mul_single]
  rw [hm]
  calc
    negativeDegree
        (AddMonoidAlgebra.single
          (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2) +
          actualNodeImage hr p) ≤
        max
          (negativeDegree (AddMonoidAlgebra.single
            (nodeRatioExponent hr p + nodeRatioExponent hr p) (1 : ZMod 2)))
          (negativeDegree (actualNodeImage hr p)) :=
      negativeDegree_add _ _
    _ ≤ 1 := by
      apply max_le
      · simpa [negativeDegree, negativeWeight] using
          (calc
            negativeWeight (nodeRatioExponent hr p + nodeRatioExponent hr p) =
                negativeWeight (nodeRatioExponent hr p) :=
              negativeWeight_add_self _
            _ ≤ 1 := nodeRatio_negative_weight_le_one hr p)
      · exact actualNodeImage_negativeDegree_le_one hr p

theorem actualRepeatedNodeImage_positiveDegree_le_one {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    positiveDegree (actualRepeatedNodeImage r hr index i) ≤ 1 := by
  unfold actualRepeatedNodeImage
  cases TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none =>
      simp [actualInitialNodeImage, positiveDegree_one]
  | some p =>
      rcases p with ⟨b, u⟩
      exact actualNodeImage_positiveDegree_le_one hr (b, index.symm u)

theorem actualRepeatedNodeImage_negativeDegree_le_one {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    negativeDegree (actualRepeatedNodeImage r hr index i) ≤ 1 := by
  unfold actualRepeatedNodeImage
  cases TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none =>
      simp [actualInitialNodeImage, negativeDegree_one]
  | some p =>
      rcases p with ⟨b, u⟩
      exact actualNodeImage_negativeDegree_le_one hr (b, index.symm u)

theorem actualRepeatedBooleanSource_positiveDegree_le_one {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    positiveDegree
      (actualRepeatedNodeImage r hr index i * actualRepeatedNodeImage r hr index i +
        actualRepeatedNodeImage r hr index i) ≤ 1 := by
  unfold actualRepeatedNodeImage
  cases TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none =>
      simp [actualInitialNodeImage, actualLaurent_one_add_one, positiveDegree]
  | some p =>
      rcases p with ⟨b, u⟩
      exact actualBooleanSource_positiveDegree_le_one hr (b, index.symm u)

theorem actualRepeatedBooleanSource_negativeDegree_le_one {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U + 1) ≃ Option U)
    (i : Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) :
    negativeDegree
      (actualRepeatedNodeImage r hr index i * actualRepeatedNodeImage r hr index i +
        actualRepeatedNodeImage r hr index i) ≤ 1 := by
  unfold actualRepeatedNodeImage
  cases TwelveSeats.IPSCnfOrder.repeatedOrder r index i with
  | none =>
      simp [actualInitialNodeImage, actualLaurent_one_add_one, negativeDegree]
  | some p =>
      rcases p with ⟨b, u⟩
      exact actualBooleanSource_negativeDegree_le_one hr (b, index.symm u)



/-- The actual Laurent exponent assigned to the repeated sink clause for a
single rule.  Its block is the real clause support: marker positions for
`none`, and precisely the three selected elements for `some t`. -/
def actualSinkExponent (sets : T → Finset U)
    (index : Fin (Fintype.card U + 1) ≃ Option U) (r : ℕ)
    (rule : Option T) : ActualDropIndex (U := U) r → ℤ :=
  repeatedDifference (ruleBlock sets index rule) r
/-- The Laurent exponent of each real sink coordinate is exactly the
weighted sum of its actual node-ratio variables. -/
theorem actualSinkExponent_from_nodeRatios (sets : T → Finset U)
    (index : Fin (Fintype.card U + 1) ≃ Option U) (r : ℕ)
    (hr : 1 ≤ r) (rule : Option T) (j : ActualDropIndex (U := U) r) :
    (∑ p : Fin r × Fin (Fintype.card U + 1),
      (ruleBlock sets index rule p.2 : ℤ) * nodeRatioExponent hr p j) =
      actualSinkExponent sets index r rule j := by
  rw [selectedNodeExponent_eq_repeatedDifference]
  rfl






end TwelveSeats.IPSActualLower





/-! Checked links from the explicit literal-list encoding to the polynomial
sources of the actual repeated-chain certificate model. This is not a
completeness claim for the lower-bound reduction. -/

namespace TwelveSeats.IPSCnfBridge

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper TwelveSeats.IPSCnfOrder
open TwelveSeats.IPSCnfEncoding






def successorSlot (n : ℕ) (i : Fin n) : Fin (Fintype.card (Fin n) + 1) :=
  ⟨i.val + 1, by simpa using i.succ.isLt⟩

theorem finiteMarkerIndex_zero (n : ℕ) : finiteMarkerIndex n 0 = none := by
  have hc : (finCongr (by simp) :
      Fin (Fintype.card (Fin n) + 1) ≃ Fin (n + 1)) 0 = 0 := by
    apply Fin.ext
    rfl
  simp only [finiteMarkerIndex, Equiv.trans_apply]
  rw [hc, markerFirstIndex_zero]

theorem finiteMarkerIndex_succ (n : ℕ) (i : Fin n) :
    finiteMarkerIndex n (successorSlot n i) = some i := by
  have hc : (finCongr (by simp) :
      Fin (Fintype.card (Fin n) + 1) ≃ Fin (n + 1)) (successorSlot n i) = i.succ := by
    apply Fin.ext
    rfl
  simp only [finiteMarkerIndex, Equiv.trans_apply]
  rw [hc, markerFirstIndex_succ]

theorem marker_variable_number (q : ℕ) (b : Fin (repeats q)) :
    (variableNumbering (repeats q) (finiteMarkerIndex (3*q))
      (.inl (some (b, none)))).val =
      IPSCnfEncoding.node q b.val 0 := by
  have h := variableNumbering_position (repeats q)
    (finiteMarkerIndex (3*q)) b 0
  simpa [finiteMarkerIndex_zero, IPSCnfEncoding.node, blockWidth] using h

theorem element_variable_number (q : ℕ) (b : Fin (repeats q)) (u : Fin (3*q)) :
    (variableNumbering (repeats q) (finiteMarkerIndex (3*q))
      (.inl (some (b, some u)))).val =
      IPSCnfEncoding.node q b.val u.val.succ := by
  have h := variableNumbering_position (repeats q)
    (finiteMarkerIndex (3*q)) b (successorSlot (3*q) u)
  rw [finiteMarkerIndex_succ] at h
  simpa [IPSCnfEncoding.node, blockWidth, successorSlot] using h



theorem chain_length_eq (q : ℕ) : N (W q) = chainLength q := by
  simp [N, W, U, chainLength, blockWidth, Nat.add_comm]

theorem guard_source_matches_clause (q : ℕ) :
    renameVariables q (guard : P (V (W q))) = clauseViolation (guardClause q) := by
  rw [guard_clause_violation]
  change renameVariables q (MvPolynomial.X (.inr PUnit.unit)) = _
  simp [renameVariables, variableNumbering_sink, chain_length_eq]

theorem boolean_source_matches (q : ℕ) (v : V (W q)) :
    renameVariables q (MvPolynomial.X v ^ 2 + MvPolynomial.X v) =
      MvPolynomial.X ((variableNumbering (repeats q) (finiteMarkerIndex (3*q)) v).val) ^ 2 +
        MvPolynomial.X ((variableNumbering (repeats q) (finiteMarkerIndex (3*q)) v).val) := by
  simp [renameVariables]

theorem list_range_product (f : ℕ → MvPolynomial ℕ (ZMod 2)) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.prod_range_succ]

theorem product_marker_positions (q : ℕ)
    (f : W q → MvPolynomial ℕ (ZMod 2)) :
    (∏ p ∈ (Finset.univ.filter fun p : W q => p.2 = none), f p) =
      ∏ b : Fin (repeats q), f (b, none) := by
  classical
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp

theorem list_triple_product (l : List ℕ)
    (g : ℕ → Fin 3 → MvPolynomial ℕ (ZMod 2)) :
    (l.flatMap fun b => (List.finRange 3).map (g b)).prod =
      (l.map fun b => ∏ i : Fin 3, g b i).prod := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      have h3 : ((List.finRange 3).map (g b)).prod = ∏ i : Fin 3, g b i := by
        simp [List.finRange_succ, Fin.prod_univ_succ]
      simp [h3, ih]

theorem product_triple_positions (q : ℕ) (u : Fin 3 → U q)
    (hu : Function.Injective u) (f : W q → MvPolynomial ℕ (ZMod 2)) :
    (∏ p ∈ (Finset.univ.filter fun p : W q =>
      ∃ x ∈ Finset.univ.image u, p.2 = some x), f p) =
      ∏ b : Fin (repeats q), ∏ i : Fin 3, f (b, some (u i)) := by
  classical
  symm
  calc
    (∏ b : Fin (repeats q), ∏ i : Fin 3, f (b, some (u i))) =
        ∏ bi : Fin (repeats q) × Fin 3, f (bi.1, some (u bi.2)) :=
      (Fintype.prod_prod_type (fun bi : Fin (repeats q) × Fin 3 =>
        f (bi.1, some (u bi.2)))).symm
    _ = ∏ p ∈ (Finset.univ.filter fun p : W q =>
          ∃ x ∈ Finset.univ.image u, p.2 = some x), f p := by
      refine Finset.prod_bij
        (fun bi : Fin (repeats q) × Fin 3 => fun _ => (bi.1, some (u bi.2)))
        ?_ ?_ ?_ ?_
      · intro bi hbi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u bi.2, Finset.mem_image.mpr ⟨bi.2, Finset.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨b, i⟩ _ ⟨b', i'⟩ _ heq
        simp only [Prod.mk.injEq, Option.some.injEq] at heq
        rcases heq with ⟨rfl, heq⟩
        exact congrArg (fun j => (b, j)) (hu heq)
      · rintro ⟨b, x⟩ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨(b, i), Finset.mem_univ _, rfl⟩
      · intro bi hbi
        rfl

theorem renamed_chain_node (q j : ℕ) (hj : j < N (W q)) :
    renameVariables q (node (repeatedOrder (repeats q) (finiteMarkerIndex (3*q))) j) =
      MvPolynomial.X j := by
  simp [IPSCoverUpper.node, hj, renameVariables, variableNumbering_chain]

theorem chain_source_matches_clause (q : ℕ) (i : Fin (N (W q))) :
    renameVariables q
      (clause (node (repeatedOrder (repeats q) (finiteMarkerIndex (3*q)))) i.val) =
      clauseViolation (chainClause i.val) := by
  rw [chain_clause_violation, list_range_product]
  simp only [clause, chainPrefix, map_mul, map_add, map_one, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    exact renamed_chain_node q j (lt_trans (Finset.mem_range.mp hj) i.isLt)
  · rw [renamed_chain_node q i.val i.isLt]

theorem marker_source_matches_clause {T : Type} [DecidableEq T]
    (q : ℕ) (sets : T → Finset (U q)) :
    renameVariables q (sink (repeatedSets (repeats q) sets) none) =
      clauseViolation (markerClause q) := by
  classical
  rw [marker_clause_violation, list_range_product]
  simp only [sink, map_mul, map_add, map_one, map_prod]
  rw [show renameVariables q (guard : P (V (W q))) =
      MvPolynomial.X (chainLength q) by
    simpa [guard_clause_violation] using guard_source_matches_clause q]
  congr 1
  change (∏ p ∈ (Finset.univ.filter fun p : W q => p.2 = none),
      renameVariables q (MvPolynomial.X (.inl (some p)))) = _
  rw [product_marker_positions]
  simp only [renameVariables, MvPolynomial.rename_X, marker_variable_number]
  exact Fin.prod_univ_eq_prod_range
    (fun b => MvPolynomial.X (IPSCnfEncoding.node q b 0)) (repeats q)

theorem triple_source_matches_clause {T : Type} [DecidableEq T]
    (q : ℕ) (sets : T → Finset (U q)) (t : T) (u : Fin 3 → U q)
    (hu : Function.Injective u) (hset : sets t = Finset.univ.image u) :
    renameVariables q (sink (repeatedSets (repeats q) sets) (some t)) =
      clauseViolation (tripleClause q u) := by
  rw [triple_clause_violation, list_triple_product, list_range_product]
  simp only [sink, map_mul, map_add, map_one, map_prod]
  rw [show renameVariables q (guard : P (V (W q))) =
      MvPolynomial.X (chainLength q) by
    simpa [guard_clause_violation] using guard_source_matches_clause q]
  congr 1
  have hf : repeatedSets (repeats q) sets (some t) =
      (Finset.univ.filter fun p : W q => ∃ x ∈ Finset.univ.image u, p.2 = some x) := by
    ext p
    simp [repeatedSets, hset]
  rw [hf]
  calc
    _ = ∏ b : Fin (repeats q), ∏ i : Fin 3,
          renameVariables q (MvPolynomial.X (.inl (some (b, some (u i))))) := by
      simpa only using product_triple_positions q u hu
        (fun p => renameVariables q (MvPolynomial.X (.inl (some p))))
    _ = ∏ i ∈ Finset.range (repeats q), ∏ j : Fin 3,
          MvPolynomial.X (IPSCnfEncoding.node q i (u j).val.succ) := by
      simp only [renameVariables, MvPolynomial.rename_X, element_variable_number]
      exact Fin.prod_univ_eq_prod_range
        (fun b => ∏ j : Fin 3, MvPolynomial.X (IPSCnfEncoding.node q b (u j).val.succ))
          (repeats q)

end TwelveSeats.IPSCnfBridge



/-! The generated CNF is unsatisfiable independently of the X3C instance.
This is the promise required for a reduction to certificates of unsatisfiable
formulas; it does not by itself prove the reduction or NP-hardness. -/

namespace TwelveSeats.IPSCnfUnsat

open scoped BigOperators
open TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge

noncomputable section

def SatisfiesCNF (a : ℕ → F) (cnf : CNF) : Prop :=
  ∀ c ∈ cnf, MvPolynomial.eval a (clauseViolation c) = 0



theorem literal_violation_zero_iff (a : ℕ → F) (l : Literal) :
    MvPolynomial.eval a (literalViolation l) = 0 ↔ LiteralHolds a l := by
  rcases l with ⟨v, sign⟩
  cases sign with
  | false => simp [literalViolation, LiteralHolds]
  | true =>
      simp only [literalViolation, LiteralHolds, Prod.snd, Prod.fst, Bool.true_eq,
        ↓reduceIte, map_add, map_one, MvPolynomial.eval_X]
      constructor
      · intro h
        have hx := congrArg (fun z : F => 1 + z) h
        have htwo : (1 : F) + 1 = 0 := by decide
        simpa only [← add_assoc, htwo, zero_add, add_zero] using hx
      · intro h
        rw [h]
        decide

theorem clause_violation_zero_iff (a : ℕ → F) (c : Clause) :
    MvPolynomial.eval a (clauseViolation c) = 0 ↔
      ∃ l ∈ c, LiteralHolds a l := by
  simp only [clauseViolation, map_list_prod, List.map_map, List.prod_eq_zero_iff,
    List.mem_map]
  constructor
  · rintro ⟨l, hl, hz⟩
    exact ⟨l, hl, (literal_violation_zero_iff a l).mp hz⟩
  · rintro ⟨l, hl, hholds⟩
    exact ⟨l, hl, (literal_violation_zero_iff a l).mpr hholds⟩

theorem encoded_unsatisfiable (q m : ℕ) (triples : Fin m → Fin 3 → Fin (3*q)) :
    ¬ ∃ a : ℕ → F, SatisfiesCNF a (encode q m triples) := by
  intro hsat
  obtain ⟨a, ha⟩ := hsat
  have hchain : ∀ i, i < chainLength q → a i = 1 := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
        have hmem : chainClause i ∈ (List.range (chainLength q)).map chainClause :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
        have hc : MvPolynomial.eval a (clauseViolation (chainClause i)) = 0 :=
          ha _ (by simp [encode, hmem])
        rw [chain_clause_violation, list_range_product] at hc
        simp only [map_mul, map_add, map_one, map_prod, MvPolynomial.eval_X] at hc
        have hp : (∏ j ∈ Finset.range i, a j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          exact ih j (Finset.mem_range.mp hj)
            (Nat.lt_trans (Finset.mem_range.mp hj) hi)
        rw [hp, one_mul] at hc
        have hx := congrArg (fun z : F => 1 + z) hc
        have htwo : (1 : F) + 1 = 0 := by decide
        simpa only [← add_assoc, htwo, zero_add, add_zero] using hx
  have hg : a (chainLength q) = 0 := by
    have hc : MvPolynomial.eval a (clauseViolation (guardClause q)) = 0 :=
      ha _ (by simp [encode])
    simpa [guard_clause_violation] using hc
  have hm : MvPolynomial.eval a (clauseViolation (markerClause q)) = 0 :=
    ha _ (by simp [encode])
  rw [marker_clause_violation, list_range_product] at hm
  simp only [map_mul, map_add, map_one, map_prod, MvPolynomial.eval_X] at hm
  have hp : (∏ b ∈ Finset.range (repeats q), a (node q b 0)) = 1 := by
    apply Finset.prod_eq_one
    intro b hb
    apply hchain
    exact node_lt_chainLength q b 0 (Finset.mem_range.mp hb) (by simp [blockWidth])
  rw [hg, hp] at hm
  norm_num at hm

theorem encoded_boolean_unsatisfiable (q m : ℕ)
    (triples : Fin m → Fin 3 → Fin (3*q)) :
    ¬ ∃ a : ℕ → F, ∀ c ∈ encode q m triples, ∃ l ∈ c, LiteralHolds a l := by
  rintro ⟨a, ha⟩
  apply encoded_unsatisfiable q m triples
  refine ⟨a, ?_⟩
  intro c hc
  exact (clause_violation_zero_iff a c).mpr (ha c hc)

end
end TwelveSeats.IPSCnfUnsat



/-! An exact cover yields an actual bounded-degree certificate for the
explicit repeated-chain CNF literal lists. The converse and complexity
classification are separate obligations. -/

namespace TwelveSeats.IPSCnfUpper

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge

noncomputable section



def clauseSource {q m : ℕ} (triples : Fin m → Fin 3 → U q) :
    Slot (Fin (N (W q))) (Option (Fin m)) → MvPolynomial ℕ (ZMod 2)
  | .inl i => clauseViolation (chainClause i.val)
  | .inr none => clauseViolation (guardClause q)
  | .inr (some none) => clauseViolation (markerClause q)
  | .inr (some (some t)) => clauseViolation (tripleClause q (triples t))









theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.finRange_succ_last, List.range_succ, List.map_map,
        Function.comp_def, ih]

theorem sources_are_encoded_clauses {q m : ℕ} (triples : Fin m → Fin 3 → U q) :
    (allSlots q m).map (slotClause triples) = encode q m triples := by
  have hchain : (List.finRange (N (W q))).map (fun i => chainClause i.val) =
      (List.range (chainLength q)).map chainClause := by
    rw [← chain_length_eq q, ← finRange_values (N (W q)), List.map_map]
    rfl
  simp [allSlots, slotClause, encode, List.map_append, List.map_map,
    Function.comp_def, hchain]

theorem slotClause_violation {q m : ℕ} (triples : Fin m → Fin 3 → U q)
    (s : Slot (Fin (N (W q))) (Option (Fin m))) :
    clauseViolation (slotClause triples s) = clauseSource triples s := by
  cases s with
  | inl i => rfl
  | inr s =>
      cases s with
      | none => rfl
      | some s =>
          cases s <;> rfl

theorem tripleSets_card {q m : ℕ} (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t)) (t : Fin m) :
    (tripleSets triples t).card = 3 := by
  classical
  simp [tripleSets, Finset.card_image_of_injective _ (hinj t)]

theorem actual_source_eq_clause_source {q m : ℕ}
    (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t))
    (s : Slot (Fin (N (W q))) (Option (Fin m))) :
    renameVariables q
      (actualImages (repeatedSets (repeats q) (tripleSets triples))
        (repeatedOrder (repeats q) (finiteMarkerIndex (3*q))) s) =
      clauseSource triples s := by
  cases s with
  | inl i =>
      exact chain_source_matches_clause q i
  | inr s =>
      cases s with
      | none => exact guard_source_matches_clause q
      | some s =>
          cases s with
          | none => exact marker_source_matches_clause q (tripleSets triples)
          | some t =>
              exact triple_source_matches_clause q (tripleSets triples) t
                (triples t) (hinj t) rfl







end
end TwelveSeats.IPSCnfUpper



open scoped BigOperators

namespace TwelveSeats.IPSActualLower

open TwelveSeats.LaurentSupport

def finitePosition (n r : ℕ) (hr : 1 ≤ r) (j : ℕ) : Fin r × Fin (n+1) :=
  if hj : j < r*(n+1) then
    (⟨j/(n+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩,
      ⟨j%(n+1), Nat.mod_lt _ (by omega)⟩)
  else firstPosition n r hr

theorem finitePosition_head (n r : ℕ) (hr : 1 ≤ r) :
    finitePosition n r hr 0 = firstPosition n r hr := by
  have h : 0 < r*(n+1) := Nat.mul_pos (by omega) (by omega)
  simp [finitePosition, h, firstPosition]

theorem finitePosition_successor (n r : ℕ) (hr : 1 ≤ r) (j : ℕ)
    (hnext : j+1 < r*(n+1)) :
    successorPosition (finitePosition n r hr j) =
      some (finitePosition n r hr (j+1)) := by
  have hj : j < r*(n+1) := by omega
  simp only [finitePosition, dif_pos hj, dif_pos hnext]
  by_cases hmod : j % (n+1) < n
  · have hn : 0 < n := by omega
    have hdiv : (j+1)/(n+1) = j/(n+1) := by
      rw [Nat.add_div (by omega : 0 < n+1)]
      have h1 : 1/(n+1) = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : 1%(n+1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [h1, h2, show ¬ n+1 ≤ j%(n+1)+1 by omega]
    have hrem : (j+1)%(n+1) = j%(n+1)+1 := by
      rw [Nat.add_mod]
      have h2 : 1%(n+1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [h2, Nat.mod_eq_of_lt (show j%(n+1)+1 < n+1 by omega)]
    simp [successorPosition, hmod, hdiv, hrem]
  · have hmodn : j%(n+1) = n := by
      have hb := Nat.mod_lt j (by omega : 0 < n+1)
      omega
    have hdecomp := Nat.div_add_mod j (n+1)
    have hj1 : j+1 = (n+1)*(j/(n+1)+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv : (j+1)/(n+1) = j/(n+1)+1 := by
      rw [hj1]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hrem : (j+1)%(n+1) = 0 := by
      rw [hj1]
      simp
    have hq : (j+1)/(n+1) < r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hnext
    have hblock : j/(n+1) < r-1 := by omega
    simp [successorPosition, hmod, hblock, hdiv, hrem]

theorem finitePosition_predecessor (n r : ℕ) (hr : 1 ≤ r) (j : ℕ)
    (hnext : j+1 < r*(n+1)) :
    previousPosition (finitePosition n r hr (j+1)) =
      some (finitePosition n r hr j) :=
  previous_of_successor (finitePosition_successor n r hr j hnext)

theorem finitePosition_decode {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (j : ℕ)
    (hj : j < r*(Fintype.card U+1)) :
    TwelveSeats.IPSCnfOrder.repeatedOrder r index
      ⟨j+1, by simp [TwelveSeats.IPSCoverUpper.N]; omega⟩ =
      some ((finitePosition (Fintype.card U) r hr j).1,
        index ((finitePosition (Fintype.card U) r hr j).2)) := by
  have hnum : j/(Fintype.card U+1) * (Fintype.card U+1) +
      j%(Fintype.card U+1) = j := by
    simpa [Nat.mul_comm] using Nat.div_add_mod j (Fintype.card U+1)
  have hh := actualRepeatedOrder_position r index
    (finitePosition (Fintype.card U) r hr j).1
    (finitePosition (Fintype.card U) r hr j).2
  have hindex : (⟨j+1, by simp [TwelveSeats.IPSCoverUpper.N]; omega⟩ :
      Fin (TwelveSeats.IPSCoverUpper.N (Fin r × Option U))) =
      ⟨1 + (finitePosition (Fintype.card U) r hr j).1.val *
          (Fintype.card U+1) + (finitePosition (Fintype.card U) r hr j).2.val,
        by
          have := (actualRepeatedOrder_position r index
            (finitePosition (Fintype.card U) r hr j).1
            (finitePosition (Fintype.card U) r hr j).2)
          simp [TwelveSeats.IPSCoverUpper.N]
          have hd : (finitePosition (Fintype.card U) r hr j).1.val < r :=
            (finitePosition (Fintype.card U) r hr j).1.isLt
          have hi : (finitePosition (Fintype.card U) r hr j).2.val < Fintype.card U+1 :=
            (finitePosition (Fintype.card U) r hr j).2.isLt
          have hm := Nat.mul_le_mul_right (Fintype.card U+1) (show
            (finitePosition (Fintype.card U) r hr j).1.val+1 ≤ r by omega)
          simp [Nat.add_mul] at hm
          omega⟩ := by
    apply Fin.ext
    simp [finitePosition, hj]
    omega
  rw [hindex]
  exact hh

theorem finitePosition_node {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (j : ℕ)
    (hj : j < r*(Fintype.card U+1)) :
    actualRepeatedNodeSequence r hr index (j+1) =
      actualNodeImage hr (finitePosition (Fintype.card U) r hr j) := by
  unfold actualRepeatedNodeSequence
  rw [dif_pos (by simp [TwelveSeats.IPSCoverUpper.N]; omega)]
  unfold actualRepeatedNodeImage
  rw [finitePosition_decode r hr index j hj]
  simp

theorem finitePosition_sequence_head {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) :
    actualRepeatedNodeSequence r hr index 0 = 1 := by
  simp [actualRepeatedNodeSequence, TwelveSeats.IPSCoverUpper.N,
    actualRepeatedNodeImage, TwelveSeats.IPSCnfOrder.repeatedOrder_head,
    actualInitialNodeImage]

theorem finitePosition_prefix_telescope {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (i : ℕ)
    (hi : 2 ≤ i) (hbound : i < TwelveSeats.IPSCoverUpper.N (Fin r × Option U)) :
    MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
      (TwelveSeats.IPSTransitiveChain.chainPrefix
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i) =
      (AddMonoidAlgebra.single
        (Finsupp.single
          (positionToDrop (Fintype.card U) r hr
            (finitePosition (Fintype.card U) r hr (i-2))) (1 : ℤ))
        (1 : ZMod 2) : ActualLaurent (Fintype.card U) r) := by
  have hsize : i ≤ r*(Fintype.card U+1) := by
    simpa [TwelveSeats.IPSCoverUpper.N] using hbound
  have hh := actualFullPrefix_product_telescope hr
    (actualRepeatedNodeSequence r hr index)
    (finitePosition (Fintype.card U) r hr)
    (finitePosition_sequence_head r hr index)
    (by rw [finitePosition_head]; exact previousPosition_global_head hr)
    i hi
    (by
      intro j hj
      exact finitePosition_node r hr index j (by omega))
    (by
      intro j hj
      exact finitePosition_predecessor (Fintype.card U) r hr j (by omega))
  simpa [TwelveSeats.IPSTransitiveChain.chainPrefix, MvPolynomial.aeval_prod] using hh

theorem finitePosition_chain_source_degrees {U : Type} [Fintype U]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (i : ℕ)
    (hbound : i < TwelveSeats.IPSCoverUpper.N (Fin r × Option U)) :
    positiveDegree (MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i)) ≤ 1 ∧
    negativeDegree (MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i)) ≤ 1 := by
  have hsize : i ≤ r*(Fintype.card U+1) := by
    simpa [TwelveSeats.IPSCoverUpper.N] using hbound
  by_cases hi0 : i = 0
  · subst i
    have hh : MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
        (TwelveSeats.IPSTransitiveChain.clause
          (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) 0) = 0 := by
      simp [TwelveSeats.IPSTransitiveChain.clause,
        TwelveSeats.IPSTransitiveChain.chainPrefix, finitePosition_sequence_head,
        actualLaurent_one_add_one]
    rw [hh]
    simp [positiveDegree, negativeDegree]
  · by_cases hi1 : i = 1
    · subst i
      have hp : 0 < r*(Fintype.card U+1) :=
        Nat.mul_pos (by omega) (by omega)
      have hn := finitePosition_node r hr index 0 hp
      have hh : MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
          (TwelveSeats.IPSTransitiveChain.clause
            (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) 1) =
          1 + actualNodeImage hr (firstPosition (Fintype.card U) r hr) := by
        simpa [TwelveSeats.IPSTransitiveChain.clause,
          TwelveSeats.IPSTransitiveChain.chainPrefix, finitePosition_sequence_head,
          finitePosition_head] using hn
      rw [hh]
      constructor
      · exact (positiveDegree_add _ _).trans
          (max_le (by rw [positiveDegree_one]; omega)
            (actualNodeImage_positiveDegree_le_one hr _))
      · exact (negativeDegree_add _ _).trans
          (max_le (by rw [negativeDegree_one]; omega)
            (actualNodeImage_negativeDegree_le_one hr _))
    · have hi : 2 ≤ i := by omega
      have hnode := finitePosition_node r hr index (i-1) (by omega)
      have hpred := finitePosition_predecessor (Fintype.card U) r hr (i-2) (by omega)
      have heq1 : i-1+1=i := by omega
      have heq2 : i-2+1=i-1 := by omega
      rw [heq1] at hnode
      rw [heq2] at hpred
      have hh := actualChainClause_from_prefix hr
        (actualRepeatedNodeSequence r hr index) i
        (finitePosition (Fintype.card U) r hr (i-1))
        (finitePosition (Fintype.card U) r hr (i-2))
        (finitePosition_prefix_telescope r hr index i hi hbound) hnode
      rw [hh]
      exact ⟨actualAdjacentChainSource_positiveDegree_le_one hr _ _ hpred,
        actualAdjacentChainSource_negativeDegree_le_one hr _ _ hpred⟩

end TwelveSeats.IPSActualLower



/-! Full IPS syntax for the explicit family: original variables, every chain
and sink clause, the guard clause, and one Boolean axiom per variable. The
certificate is an arbitrary polynomial, not required to be source-linear.
This file proves only the exact-cover upper direction and identities needed by
the separate converse. -/

namespace TwelveSeats.IPSFullCertificate

open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfUpper
open TwelveSeats.IPSCnfBridge TwelveSeats.EvalDifferenceDegree

noncomputable section















def HasFullCertificate {q m : ℕ} (triples : Fin m → Fin 3 → U q) : Prop :=
  ∃ p : P (FullVar q m), p.totalDegree ≤ q + 2 ∧
    MvPolynomial.aeval weakFullImages p = 0 ∧
    MvPolynomial.aeval (actualFullImages triples) p = 1

theorem full_weak_identity_gives_weak_valuation {q m : ℕ} (p : P (FullVar q m))
    (hweak : MvPolynomial.aeval weakFullImages p = 0)
    (x : InputVar q → F) (switch : F) :
    MvPolynomial.eval (weakValuation (T := Rule m) x switch) p = 0 := by
  let inputs : BaseVar q → F := Sum.elim x (fun _ => switch)
  have hh : (MvPolynomial.aeval inputs).comp (MvPolynomial.aeval weakFullImages) =
      MvPolynomial.aeval (weakValuation (T := Rule m) x switch) := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with ((u | s) | (control | (control | rule)))
    · simp [weakFullImages, weakValuation, inputs]
    · simp [weakFullImages, weakValuation, inputs]
    · simp [weakFullImages, weakValuation, inputs]
    · simp [weakFullImages, weakValuation, inputs]
    · simp [weakFullImages, weakValuation, inputs]
  have h := congrArg (MvPolynomial.aeval inputs) hweak
  rw [← AlgHom.comp_apply, hh] at h
  simpa using h

theorem strong_identity_gives_specialization {q m : ℕ} {R : Type*}
    [CommSemiring R] [Algebra F R]
    (triples : Fin m → Fin 3 → U q)
    (p : P (FullVar q m))
    (hstrong : MvPolynomial.aeval (actualFullImages triples) p = 1)
    (σ : BaseVar q → R) :
    MvPolynomial.aeval
      (fun v => MvPolynomial.aeval σ (actualFullImages triples v)) p = 1 := by
  have hh : (MvPolynomial.aeval σ).comp (MvPolynomial.aeval (actualFullImages triples)) =
      MvPolynomial.aeval (fun v => MvPolynomial.aeval σ (actualFullImages triples v)) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp
  rw [← hh, AlgHom.comp_apply, hstrong, map_one]

theorem exact_cover_implies_full_certificate {q m : ℕ}
    (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t))
    (hcover : X3CCountingAux.HasExactCover (tripleSets triples)) :
    HasFullCertificate triples := by
  classical
  obtain ⟨chosen, hchosen⟩ := hcover
  obtain ⟨p, hp, hw, hs⟩ := exact_cover_certificate_in_repeated_order
    (repeats q) q (finiteMarkerIndex (3*q)) (tripleSets triples)
    (by simp) (tripleSets_card triples hinj) chosen hchosen
  refine ⟨MvPolynomial.rename sourceEmbedding p,
    (MvPolynomial.totalDegree_rename_le sourceEmbedding p).trans hp, ?_, ?_⟩
  · rw [MvPolynomial.aeval_rename]
    convert hw using 1
    apply congrArg (fun f => MvPolynomial.aeval f p)
    funext s
    cases s with
    | inl i => rfl
    | inr t => cases t <;> rfl
  · rw [MvPolynomial.aeval_rename]
    convert hs using 1
    apply congrArg (fun f => MvPolynomial.aeval f p)
    funext s
    cases s with
    | inl i => rfl
    | inr t => cases t <;> rfl

end
end TwelveSeats.IPSFullCertificate



/-! Laurent images of every input, chain clause and Boolean source of the
actual repeated-chain encoding. The selector coordinates are handled by
separate strong-slice identities. -/

set_option maxHeartbeats 800000

namespace TwelveSeats.IPSActualInstantiation

open scoped BigOperators
open TwelveSeats.IPSCoverUpper TwelveSeats.IPSCnfOrder TwelveSeats.IPSActualLower
open TwelveSeats.LaurentSupport TwelveSeats.RepeatedDropSupport
open TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge TwelveSeats.IPSCnfUpper
open TwelveSeats.IPSFullCertificate TwelveSeats.IPSRepeatedUpper TwelveSeats.EvalDifferenceDegree
open TwelveSeats.IPSFactorization

noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

abbrev LocalVar (U : Type) [Fintype U] (r : ℕ) :=
  Option (Fin r × Option U) ⊕
    (Fin (N (Fin r × Option U)) ⊕ V (Fin r × Option U))

def localInput (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (x : Option (Fin r × Option U)) : ActualLaurent (Fintype.card U) r :=
  actualRepeatedNodeImage r hr index ((repeatedOrder r index).symm x)

def localImages (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) :
    LocalVar U r → ActualLaurent (Fintype.card U) r
  | .inl x => localInput r hr index x
  | .inr (.inl i) => MvPolynomial.aeval (actualRepeatedNodeSequence r hr index)
      (TwelveSeats.IPSTransitiveChain.clause
        (fun j => (MvPolynomial.X j : MvPolynomial ℕ (ZMod 2))) i.val)
  | .inr (.inr (.inl x)) => localInput r hr index x ^ 2 + localInput r hr index x
  | .inr (.inr (.inr _)) => 0

theorem localInput_probe (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (x : Option (Fin r × Option U)) :
    actualAllOneProbe (localInput r hr index x) = 1 :=
  actualRepeatedNodeImage_allOne r hr index _

theorem localImages_positive (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (a : LocalVar U r) :
    positiveDegree (localImages r hr index a) ≤ 1 := by
  rcases a with x | (i | (x | u))
  · exact actualRepeatedNodeImage_positiveDegree_le_one r hr index _
  · exact (finitePosition_chain_source_degrees r hr index i.val i.isLt).1
  · simpa [localImages, localInput, pow_two] using
      actualRepeatedBooleanSource_positiveDegree_le_one r hr index
        ((repeatedOrder r index).symm x)
  · simp [localImages, positiveDegree]

theorem localImages_negative (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (a : LocalVar U r) :
    negativeDegree (localImages r hr index a) ≤ 1 := by
  rcases a with x | (i | (x | u))
  · exact actualRepeatedNodeImage_negativeDegree_le_one r hr index _
  · exact (finitePosition_chain_source_degrees r hr index i.val i.isLt).2
  · simpa [localImages, localInput, pow_two] using
      actualRepeatedBooleanSource_negativeDegree_le_one r hr index
        ((repeatedOrder r index).symm x)
  · simp [localImages, negativeDegree]

theorem localImages_source_probe (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (y : Fin (N (Fin r × Option U)) ⊕ V (Fin r × Option U)) :
    actualAllOneProbe (localImages r hr index (.inr y)) = 0 := by
  rcases y with i | (x | u)
  · exact actualRepeatedChainClause_allOne r hr index i.val
  · simp [localImages, map_add, map_pow, localInput_probe, CharTwo.add_self_eq_zero]
  · simp [localImages]

def variableImages (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (switch : ActualLaurent (Fintype.card U) r) :
    V (Fin r × Option U) → ActualLaurent (Fintype.card U) r :=
  Sum.elim (localInput r hr index) (fun _ => switch)

theorem eval_actual_node (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (switch : ActualLaurent (Fintype.card U) r) (i : ℕ) :
    MvPolynomial.aeval (variableImages r hr index switch)
      (TwelveSeats.IPSCoverUpper.node (repeatedOrder r index) i) =
      actualRepeatedNodeSequence r hr index i := by
  unfold TwelveSeats.IPSCoverUpper.node actualRepeatedNodeSequence
  split_ifs with h
  · simp [variableImages, localInput]
  · simp

theorem eval_actual_chain_source {T : Type} [DecidableEq T]
    (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U) (sets : T → Finset (Fin r × Option U))
    (switch : ActualLaurent (Fintype.card U) r)
    (i : Fin (N (Fin r × Option U))) :
    MvPolynomial.aeval (variableImages r hr index switch)
      (actualImages sets (repeatedOrder r index) (.inl i)) =
      localImages r hr index (.inr (.inl i)) := by
  simp [actualImages, TwelveSeats.IPSTransitiveChain.chainSourceImages,
    TwelveSeats.IPSTransitiveChain.clause, TwelveSeats.IPSTransitiveChain.chainPrefix,
    localImages, eval_actual_node]

theorem eval_actual_boolean_source (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (switch : ActualLaurent (Fintype.card U) r) (hswitch : switch^2 + switch = 0)
    (x : V (Fin r × Option U)) :
    MvPolynomial.aeval (variableImages r hr index switch)
      ((MvPolynomial.X x : MvPolynomial (V (Fin r × Option U)) (ZMod 2)) ^ 2 +
        MvPolynomial.X x) =
      localImages r hr index (.inr (.inr x)) := by
  cases x with
  | inl x => simp [variableImages, localImages]
  | inr u => simp [variableImages, localImages, hswitch]

theorem actual_full_image_zero_gate {q m : ℕ}
    (triples : Fin m → Fin 3 → TwelveSeats.IPSCnfBridge.U q)
    (hr : 1 ≤ repeats q) (v : FullVar q m) :
    MvPolynomial.aeval
      (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 1)
      (actualFullImages triples v) =
      Sum.elim
        (localImages (repeats q) hr (finiteMarkerIndex (3*q)))
        (fun c => algebraMap (ZMod 2)
          (ActualLaurent (Fintype.card (Fin (3*q))) (repeats q))
          ((zeroSwitchControl (T := Option (Fin m))) c)) v := by
  rcases v with ((x | (i | x)) | (c | (c | t)))
  · simp [actualFullImages, variableImages, localImages]
  · exact eval_actual_chain_source.{0,0} (repeats q) hr (finiteMarkerIndex (3*q))
      (repeatedSets (repeats q) (tripleSets triples)) 1 i
  · exact eval_actual_boolean_source (repeats q) hr (finiteMarkerIndex (3*q))
      1 (by simp [actualLaurent_one_add_one]) x
  · simp [actualFullImages, variableImages, zeroSwitchControl, AddMonoidAlgebra.one_def]
  · simp [actualFullImages, actualImages,
      TwelveSeats.IPSTransitiveChain.chainSourceImages,
      TwelveSeats.IPSCoverUpper.guard, variableImages,
      zeroSwitchControl, AddMonoidAlgebra.one_def]
  · simp [actualFullImages, actualImages,
      TwelveSeats.IPSTransitiveChain.chainSourceImages, sink,
      TwelveSeats.IPSCoverUpper.guard, variableImages,
      zeroSwitchControl, actualLaurent_one_add_one]

theorem localInput_some (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (p : Fin r × Option U) :
    localInput r hr index (some p) = actualNodeImage hr (p.1, index.symm p.2) := by
  simp [localInput, actualRepeatedNodeImage]

theorem localInput_product (r : ℕ) (hr : 1 ≤ r)
    (index : Fin (Fintype.card U+1) ≃ Option U)
    (s : Finset (Fin r × Option U)) :
    (∏ p ∈ s, localInput r hr index (some p)) =
      AddMonoidAlgebra.single
        (∑ p ∈ s, nodeRatioExponent hr (p.1, index.symm p.2)) (1 : ZMod 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert p s hp ih =>
      simp [hp, ih, localInput_some, actualNodeImage, AddMonoidAlgebra.single_mul_single]

theorem repeatedSet_mem_iff {T : Type} [DecidableEq T]
    (sets : T → Finset U) (index : Fin (Fintype.card U+1) ≃ Option U)
    (r : ℕ) (rule : Option T) (p : Fin r × Fin (Fintype.card U+1)) :
    (p.1, index p.2) ∈ repeatedSets r sets rule ↔
      ruleBlock sets index rule p.2 = 1 := by
  cases rule with
  | none =>
      cases hi : index p.2 <;> simp [repeatedSets, ruleBlock, hi]
  | some t =>
      cases hi : index p.2 <;> simp [repeatedSets, ruleBlock, hi]

theorem repeatedSet_exponent {T : Type} [Fintype T] [DecidableEq T]
    (sets : T → Finset U) (index : Fin (Fintype.card U+1) ≃ Option U)
    (r : ℕ) (hr : 1 ≤ r) (rule : Option T)
    (j : DropIndex (Fintype.card U) r) :
    (∑ p ∈ repeatedSets r sets rule,
      nodeRatioExponent hr (p.1, index.symm p.2) j) =
      repeatedDifference (ruleBlock sets index rule) r j := by
  classical
  let e : (Fin r × Fin (Fintype.card U+1)) ≃ (Fin r × Option U) :=
    Equiv.prodCongr (Equiv.refl _) index
  change _ = actualSinkExponent sets index r rule j
  rw [← actualSinkExponent_from_nodeRatios sets index r hr rule j]
  calc
    (∑ p ∈ repeatedSets r sets rule,
        nodeRatioExponent hr (p.1, index.symm p.2) j) =
      ∑ p : Fin r × Option U,
        if p ∈ repeatedSets r sets rule then
          nodeRatioExponent hr (p.1, index.symm p.2) j else 0 := by
            simp
    _ = ∑ p : Fin r × Fin (Fintype.card U+1),
        if (p.1, index p.2) ∈ repeatedSets r sets rule then
          nodeRatioExponent hr p j else 0 := by
            simpa [e, Prod.map] using
              (Equiv.sum_comp e (fun p =>
                if p ∈ repeatedSets r sets rule then
                  nodeRatioExponent hr (p.1, index.symm p.2) j else 0)).symm
    _ = ∑ p : Fin r × Fin (Fintype.card U+1),
        (ruleBlock sets index rule p.2 : ℤ) * nodeRatioExponent hr p j := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases h : ruleBlock sets index rule p.2 = 1
          · simp [repeatedSet_mem_iff, h]
          · have hz : ruleBlock sets index rule p.2 = 0 := by
              cases rule with
              | none => cases hi : index p.2 <;> simp_all [ruleBlock]
              | some t => cases hi : index p.2 <;> simp_all [ruleBlock]
            simp [repeatedSet_mem_iff, h, hz]

def sinkExponent {T : Type} [Fintype T] [DecidableEq T]
    (sets : T → Finset U) (index : Fin (Fintype.card U+1) ≃ Option U)
    (r : ℕ) (hr : 1 ≤ r) (rule : Option T) :
    DropIndex (Fintype.card U) r →₀ ℤ :=
  ∑ p ∈ repeatedSets r sets rule, nodeRatioExponent hr (p.1, index.symm p.2)

theorem sinkExponent_eq_difference {T : Type} [Fintype T] [DecidableEq T]
    (sets : T → Finset U) (index : Fin (Fintype.card U+1) ≃ Option U)
    (r : ℕ) (hr : 1 ≤ r) (rule : Option T)
    (j : DropIndex (Fintype.card U) r) :
    sinkExponent sets index r hr rule j =
      repeatedDifference (ruleBlock sets index rule) r j := by
  simpa [sinkExponent, Finsupp.finsetSum_apply] using
    repeatedSet_exponent sets index r hr rule j

theorem actual_full_image_one_gate {q m : ℕ}
    (triples : Fin m → Fin 3 → TwelveSeats.IPSCnfBridge.U q)
    (hr : 1 ≤ repeats q) (v : FullVar q m) :
    MvPolynomial.aeval
      (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 0)
      (actualFullImages triples v) =
      fullImages
        (localImages (repeats q) hr (finiteMarkerIndex (3*q)))
        (sinkExponent (tripleSets triples) (finiteMarkerIndex (3*q))
          (repeats q) hr) v := by
  rcases v with ((x | (i | x)) | (c | (c | t)))
  · simp [actualFullImages, variableImages, localImages, fullImages]
  · exact eval_actual_chain_source.{0,0} (repeats q) hr (finiteMarkerIndex (3*q))
      (repeatedSets (repeats q) (tripleSets triples)) 0 i
  · exact eval_actual_boolean_source (repeats q) hr (finiteMarkerIndex (3*q))
      0 (by simp) x
  · simp [actualFullImages, variableImages, fullImages]
  · simp [actualFullImages, actualImages,
      TwelveSeats.IPSTransitiveChain.chainSourceImages,
      TwelveSeats.IPSCoverUpper.guard, variableImages, fullImages]
  · simp [actualFullImages, actualImages,
      TwelveSeats.IPSTransitiveChain.chainSourceImages, sink,
      TwelveSeats.IPSCoverUpper.guard, variableImages, fullImages,
      localInput_product, sinkExponent]

end
end TwelveSeats.IPSActualInstantiation



/-! Exact equivalence between abstract finite variables and the literal-indexed
CNF polynomial system. This includes original input variables, clause sources,
and Boolean sources. It is not the missing lower bound. -/

namespace TwelveSeats.IPSNumberedCertificate

open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge
open TwelveSeats.IPSCnfUpper TwelveSeats.IPSFullCertificate

noncomputable section






def unnumber (q : ℕ) (n : ℕ) : BaseVar q :=
  if h : n < N (W q) + 1 then
    (variableNumbering (repeats q) (finiteMarkerIndex (3*q))).symm ⟨n, h⟩
  else .inl none

theorem unnumber_number (q : ℕ) (x : BaseVar q) : unnumber q (number q x) = x := by
  unfold number unnumber
  rw [dif_pos (variableNumbering (repeats q) (finiteMarkerIndex (3*q)) x).isLt]
  exact (variableNumbering (repeats q) (finiteMarkerIndex (3*q))).symm_apply_apply x

def unrename (q : ℕ) : P ℕ →ₐ[F] P (BaseVar q) := MvPolynomial.rename (unnumber q)

theorem unrename_rename (q : ℕ) (p : P (BaseVar q)) :
    unrename q (renameVariables q p) = p := by
  have hh : (unrename q).comp (renameVariables q) = AlgHom.id F (P (BaseVar q)) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [unrename, renameVariables, AlgHom.comp_apply,
      MvPolynomial.rename_X, AlgHom.id_apply]
    congr 1
    exact unnumber_number q x
  exact DFunLike.congr_fun hh p

theorem renameVariables_injective (q : ℕ) : Function.Injective (renameVariables q) := by
  intro p r h
  have hh := congrArg (unrename q) h
  simpa only [unrename_rename] using hh





theorem eval_numbered {q m : ℕ} (images : FullVar q m → P (BaseVar q))
    (p : P (FullVar q m)) :
    MvPolynomial.aeval (fun v => renameVariables q (images v)) p =
      renameVariables q (MvPolynomial.aeval images p) := by
  have hh : (renameVariables q).comp (MvPolynomial.aeval images) =
      MvPolynomial.aeval (fun v => renameVariables q (images v)) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp
  exact (DFunLike.congr_fun hh p).symm



theorem numbered_iff_full {q m : ℕ} (triples : Fin m → Fin 3 → U q) :
    HasNumberedCertificate triples ↔ HasFullCertificate triples := by
  constructor
  · rintro ⟨p, hdeg, hw, hs⟩
    change MvPolynomial.aeval
      (fun v : FullVar q m => renameVariables q (weakFullImages v)) p = 0 at hw
    change MvPolynomial.aeval
      (fun v : FullVar q m => renameVariables q (actualFullImages triples v)) p = 1 at hs
    rw [eval_numbered] at hw hs
    refine ⟨p, hdeg, ?_, ?_⟩
    · apply renameVariables_injective q
      simpa using hw
    · apply renameVariables_injective q
      simpa using hs
  · rintro ⟨p, hdeg, hw, hs⟩
    refine ⟨p, hdeg, ?_, ?_⟩
    · change MvPolynomial.aeval
        (fun v : FullVar q m => renameVariables q (weakFullImages v)) p = 0
      rw [eval_numbered, hw, map_zero]
    · change MvPolynomial.aeval
        (fun v : FullVar q m => renameVariables q (actualFullImages triples v)) p = 1
      rw [eval_numbered, hs, map_one]

theorem numbered_clause_source {q m : ℕ} (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t))
    (s : Slot (Fin (N (W q))) (Rule m)) :
    numberedFullImages triples (sourceEmbedding s) =
      clauseViolation (slotClause triples s) := by
  rw [slotClause_violation]
  cases s with
  | inl i => exact actual_source_eq_clause_source triples hinj (.inl i)
  | inr t =>
      cases t with
      | none => exact actual_source_eq_clause_source triples hinj (.inr none)
      | some t => exact actual_source_eq_clause_source triples hinj (.inr (some t))

theorem numbered_boolean_source {q m : ℕ} (triples : Fin m → Fin 3 → U q)
    (v : BaseVar q) :
    numberedFullImages triples (.inl (.inr (.inr v))) =
      MvPolynomial.X (number q v) ^ 2 + MvPolynomial.X (number q v) := by
  simpa [numberedFullImages, actualFullImages, number] using boolean_source_matches q v

end
end TwelveSeats.IPSNumberedCertificate



/-! The converse for the actual repeated-chain CNF, including arbitrary
nonlinear IPS certificates and all Boolean axiom sources. -/

set_option maxHeartbeats 1600000

namespace TwelveSeats.IPSActualConverse

open X3CCountingAux
open TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge TwelveSeats.IPSCnfUpper
open TwelveSeats.IPSFullCertificate TwelveSeats.IPSActualLower
open TwelveSeats.IPSActualInstantiation TwelveSeats.IPSRepeatedCover
open TwelveSeats.EvalDifferenceDegree

noncomputable section

theorem actual_full_certificate_implies_exact_cover {q m : ℕ}
    (hq : 1 ≤ q) (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t))
    (hcert : HasFullCertificate triples) :
    HasExactCover (tripleSets triples) := by
  classical
  obtain ⟨p, hdegree, hweak, hstrong⟩ := hcert
  have hr : 1 ≤ repeats q := by simp [repeats]
  have hzero := strong_identity_gives_specialization triples p hstrong
    (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 1)
  have hzeroFun :
      (fun v => MvPolynomial.aeval
        (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 1)
        (actualFullImages triples v)) =
      Sum.elim
        (localImages (repeats q) hr (finiteMarkerIndex (3*q)))
        (fun c => algebraMap (ZMod 2)
          (ActualLaurent (Fintype.card (Fin (3*q))) (repeats q))
          ((zeroSwitchControl (T := Option (Fin m))) c)) := by
    funext v
    exact actual_full_image_zero_gate triples hr v
  rw [hzeroFun] at hzero
  have hone := strong_identity_gives_specialization triples p hstrong
    (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 0)
  have honeFun :
      (fun v => MvPolynomial.aeval
        (variableImages (repeats q) hr (finiteMarkerIndex (3*q)) 0)
        (actualFullImages triples v)) =
      TwelveSeats.IPSFactorization.fullImages
        (localImages (repeats q) hr (finiteMarkerIndex (3*q)))
        (sinkExponent (tripleSets triples) (finiteMarkerIndex (3*q))
          (repeats q) hr) := by
    funext v
    exact actual_full_image_one_gate triples hr v
  rw [honeFun] at hone
  apply certificate_gives_exact_cover (X := InputVar q) (Y := LocalSource q)
    (tripleSets triples) q hq (by simp) (tripleSets_card triples hinj)
    (finiteMarkerIndex (3*q)) (q+2) (by omega) (by omega)
    (repeats q) (by simp [repeats])
    (localImages (repeats q) hr (finiteMarkerIndex (3*q)))
    (sinkExponent (tripleSets triples) (finiteMarkerIndex (3*q)) (repeats q) hr)
    actualAllOneProbe
    (fun a => by ext j; simp [CharTwo.add_self_eq_zero])
    (localImages_positive (repeats q) hr (finiteMarkerIndex (3*q)))
    (localImages_negative (repeats q) hr (finiteMarkerIndex (3*q)))
    (localImages_source_probe (repeats q) hr (finiteMarkerIndex (3*q)))
    (sinkExponent_eq_difference (tripleSets triples) (finiteMarkerIndex (3*q))
      (repeats q) hr)
    p hdegree
  · exact full_weak_identity_gives_weak_valuation p hweak
  · exact hzero
  · exact hone

theorem actual_full_certificate_iff_exact_cover {q m : ℕ}
    (hq : 1 ≤ q) (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t)) :
    HasFullCertificate triples ↔ HasExactCover (tripleSets triples) :=
  ⟨actual_full_certificate_implies_exact_cover hq triples hinj,
    exact_cover_implies_full_certificate triples hinj⟩

theorem numbered_cnf_certificate_iff_exact_cover {q m : ℕ}
    (hq : 1 ≤ q) (triples : Fin m → Fin 3 → U q)
    (hinj : ∀ t, Function.Injective (triples t)) :
    TwelveSeats.IPSNumberedCertificate.HasNumberedCertificate triples ↔
      HasExactCover (tripleSets triples) :=
  (TwelveSeats.IPSNumberedCertificate.numbered_iff_full triples).trans
    (actual_full_certificate_iff_exact_cover hq triples hinj)









theorem encoded_cnf_is_unsatisfiable (q m : ℕ)
    (triples : Fin m → Fin 3 → U q) :
    ¬ ∃ a : ℕ → ZMod 2,
      ∀ c ∈ encode q m triples, ∃ l ∈ c, TwelveSeats.IPSCnfUnsat.LiteralHolds a l :=
  TwelveSeats.IPSCnfUnsat.encoded_boolean_unsatisfiable q m triples

end
end TwelveSeats.IPSActualConverse







/-- The explicit clause family is unsatisfiable, its displayed source
polynomials are the actual clause and Boolean sources, and its bounded-degree
full IPS certificates correspond exactly to three-set exact covers. This
statement does not assert an algorithmic time bound. -/
theorem solution {q m : ℕ} (hq : 1 ≤ q)
    (triples : Fin m → Fin 3 → TwelveSeats.IPSCnfBridge.U q)
    (hinj : ∀ t, Function.Injective (triples t)) :
    (TwelveSeats.IPSNumberedCertificate.HasNumberedCertificate triples ↔
      X3CCountingAux.HasExactCover (TwelveSeats.IPSCnfUpper.tripleSets triples)) ∧
    ((TwelveSeats.IPSCnfUpper.allSlots q m).map
      (TwelveSeats.IPSCnfUpper.slotClause triples) =
        TwelveSeats.IPSCnfEncoding.encode q m triples) ∧
    (∀ s : TwelveSeats.IPSGroupedCertificate.Slot
        (Fin (TwelveSeats.IPSCoverUpper.N (TwelveSeats.IPSCnfBridge.W q)))
        (TwelveSeats.IPSFullCertificate.Rule m),
      TwelveSeats.IPSNumberedCertificate.numberedFullImages triples
        (TwelveSeats.IPSFullCertificate.sourceEmbedding s) =
      TwelveSeats.IPSCnfEncoding.clauseViolation
        (TwelveSeats.IPSCnfUpper.slotClause triples s)) ∧
    (∀ v : TwelveSeats.IPSFullCertificate.BaseVar q,
      TwelveSeats.IPSNumberedCertificate.numberedFullImages triples
        (.inl (.inr (.inr v))) =
      MvPolynomial.X (TwelveSeats.IPSNumberedCertificate.number q v)^2 +
        MvPolynomial.X (TwelveSeats.IPSNumberedCertificate.number q v)) ∧
    ¬ ∃ a : ℕ → ZMod 2,
      ∀ cl ∈ TwelveSeats.IPSCnfEncoding.encode q m triples,
        ∃ l ∈ cl, TwelveSeats.IPSCnfUnsat.LiteralHolds a l := by
  exact ⟨TwelveSeats.IPSActualConverse.numbered_cnf_certificate_iff_exact_cover hq triples hinj,
    TwelveSeats.IPSCnfUpper.sources_are_encoded_clauses triples,
    TwelveSeats.IPSNumberedCertificate.numbered_clause_source triples hinj,
    TwelveSeats.IPSNumberedCertificate.numbered_boolean_source triples,
    TwelveSeats.IPSActualConverse.encoded_cnf_is_unsatisfiable q m triples⟩

