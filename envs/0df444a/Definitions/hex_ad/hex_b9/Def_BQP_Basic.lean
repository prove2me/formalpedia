-- Prove2me | Definitions.hex_ad.hex_b9.Def_BQP_Basic
-- name    : BQP_Basic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:36.107237+00:00
-- url     : https://prove2.me/theorems/adb9aa16-e92b-5f75-9da6-130af1920697
-- title:
--   Shared definitions for the QPTAS proof (values, DP mirror, reduction data)
-- statement:
--   Shared vocabulary for a machine-checked proof of Theorem 1.1 (QPTAS for Bernoulli jobs).
--
--   1. The recursive expected cost $\mathrm{rc}(t)$ of a policy tree: for a node starting job $j$ at time $s$ with zero/positive continuations $t_0,t_1$,
--   $$\mathrm{rc}=s+q_jp_j+(1-q_j)\,\mathrm{rc}(t_0)+q_j\,\mathrm{rc}(t_1).$$
--   2. Release vectors $r\in\mathbb R^m$, their minimum and the non-idling successor $r\oplus x$ (replace a minimum entry $\min r$ by $\min r+x$), and domination up to a permutation of machines.
--   3. The non-idling Bellman value $V(r,U)=\min_{j\in U}\bigl[\min r+q_jp_j+(1-q_j)V(r,U\setminus j)+q_jV(r\oplus p_j,U\setminus j)\bigr]$ and its class-ordered variant $V_{\mathrm{ord}}$ (minimum over jobs first in their size class, Section 2).
--   4. A pure (non-memoized) mirror $V_Q$ of the dynamic program of Section 4.3 as implemented by the platform program, its reachable state set, table invariants, and bit-length predicates.
--   5. The pure values computed by the size reduction of Section 3 / 4.5 (thresholds $T,\sigma,D$, large/small/medium jobs, rounded sizes, classes).
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_12.hex_3f.Def_BernoulliQPTAS_Scheduling_Program
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

def sz (I : Instance N m) (j : Fin N) : ℝ := (I.size j : ℝ)
def pr (I : Instance N m) (j : Fin N) : ℝ := (I.probability j : ℝ)
def mu (I : Instance N m) (j : Fin N) : ℝ := pr I j * sz I j
noncomputable def Pm (I : Instance N m) (U : Finset (Fin N)) : ℝ := ∑ j ∈ U, mu I j

noncomputable def rc (I : Instance N m) : PolicyTree N m → ℝ
  | .done => 0
  | .start a z p => (a.time : ℝ) + mu I a.job + (1 - pr I a.job) * rc I z + pr I a.job * rc I p

noncomputable def rarg [NeZero m] (r : Fin m → ℝ) : Fin m :=
  (Finset.univ.exists_min_image r Finset.univ_nonempty).choose
noncomputable def rmin [NeZero m] (r : Fin m → ℝ) : ℝ := r (rarg r)
noncomputable def rsucc [NeZero m] (r : Fin m → ℝ) (x : ℝ) : Fin m → ℝ :=
  Function.update r (rarg r) (rmin r + x)

noncomputable def qarg [NeZero m] (A : Fin m → ℚ) : Fin m :=
  (Finset.univ.exists_min_image A Finset.univ_nonempty).choose
noncomputable def qmin [NeZero m] (A : Fin m → ℚ) : ℚ := A (qarg A)

def PermLE (r' r : Fin m → ℝ) : Prop := ∃ σ : Equiv.Perm (Fin m), ∀ k, r' k ≤ r (σ k)

def relv (s : State N m) : Fin m → ℝ := fun i => max (s.free i : ℝ) (s.now : ℝ)

noncomputable def cf (I : Instance N m) (U : Finset (Fin N)) : Finset (Fin N) := by
  classical exact U.filter (fun j => ClassFirst I U j)

noncomputable def Vgen [NeZero m] (I : Instance N m) (S : Finset (Fin N) → Finset (Fin N)) :
    ℕ → (Fin m → ℝ) → Finset (Fin N) → ℝ
  | 0, _, _ => 0
  | n + 1, r, U =>
    if h : (S U).Nonempty then (S U).inf' h (fun j =>
      rmin r + mu I j + (1 - pr I j) * Vgen I S n r (U.erase j) +
        pr I j * Vgen I S n (rsucc r (sz I j)) (U.erase j)) else 0

noncomputable def V [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) : ℝ :=
  Vgen I (fun U => U) U.card r U

noncomputable def Vord [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) : ℝ :=
  Vgen I (cf I) U.card r U

def sortL (A : Fin m → ℚ) : List ℚ := sortedReleases ((List.finRange m).map A)

def candQ (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) : Option (Candidate N) :=
  match ν, cl.jobs[cl.jobs.length - ν]? with
  | ν' + 1, some j =>
      let q := prob j
      let ℓ₁ := rel.headD 0
      let counts' := counts.set c ν'
      let positive := (insertSorted (reuseRat cl.size K ℓ₁) rel.tail).val
      some ⟨j, cl.size, ℓ₁ + q * cl.size + (1 - q) * W rel counts' + q * W positive counts',
        .dp rel counts', .dp positive counts'⟩
  | _, _ => none

def bestQ (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) : ℕ → List (DPClass N × ℕ) → Option (Candidate N) → Option (Candidate N)
  | _, [], best => best
  | c, (cl, ν) :: rest, best =>
      match candQ prob K W rel counts c cl ν with
      | some cand => bestQ prob K W rel counts (c + 1) rest
          (match best with
            | none => some cand
            | some b => if cand.value < b.value then some cand else some b)
      | none => bestQ prob K W rel counts (c + 1) rest best

def VQ (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) :
    ℕ → List ℚ → List ℕ → ℚ
  | 0, _, _ => 0
  | fuel + 1, rel, counts =>
      if counts.all (· == 0) then 0 else
        match bestQ prob K (VQ prob K classes fuel) rel counts 0 (classes.zip counts) none with
        | none => 0
        | some c => c.value

def jobsOf (classes : List (DPClass N)) (counts : List ℕ) : Finset (Fin N) :=
  ((classes.zip counts).flatMap fun x => x.1.jobs.drop (x.1.jobs.length - x.2)).toFinset

def CountsOK (classes : List (DPClass N)) (counts : List ℕ) : Prop :=
  counts.length = classes.length ∧
    ∀ i (h₁ : i < counts.length) (h₂ : i < classes.length), counts[i] ≤ classes[i].jobs.length

structure ClassesOK (I : Instance N m) (classes : List (DPClass N)) : Prop where
  nodup : (classes.flatMap DPClass.jobs).Nodup
  size_eq : ∀ cl ∈ classes, ∀ j ∈ cl.jobs, I.size j = cl.size
  sizes_nodup : (classes.map DPClass.size).Nodup
  sorted : ∀ cl ∈ classes, cl.jobs.Pairwise (fun i j => I.probability i < I.probability j ∨
    (I.probability i = I.probability j ∧ i.val < j.val))
  nonempty : ∀ cl ∈ classes, cl.jobs ≠ []

def DPEntryOK (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (T : Table N) : Prop :=
  ∀ rel counts e, T (.dp rel counts) = some e →
    counts.all (· == 0) = false ∧
    ∃ c, bestQ prob K (VQ prob K classes (counts.sum - 1)) rel counts 0 (classes.zip counts) none
        = some c ∧ e = .reserved c.job c.size c.value c.onZero c.onPositive

def DPClosed (T : Table N) : Prop :=
  ∀ rel counts j p v z q, T (.dp rel counts) = some (.reserved j p v z q) →
    ∀ a ∈ [z, q], ∃ rel' counts', a = .dp rel' counts' ∧
      (counts'.all (· == 0) = true ∨ T a ≠ none)

def zsucc (rel : List ℚ) (counts : List ℕ) (c : ℕ) : List ℚ × List ℕ :=
  (rel, counts.set c (counts.getD c 0 - 1))

def psucc (K : ℕ) (classes : List (DPClass N)) (rel : List ℚ) (counts : List ℕ) (c : ℕ) :
    List ℚ × List ℕ :=
  ((insertSorted (reuseRat (classes.getD c ⟨0, []⟩).size K (rel.headD 0)) rel.tail).val,
    counts.set c (counts.getD c 0 - 1))

def reachQ (K : ℕ) (classes : List (DPClass N)) :
    ℕ → List ℚ → List ℕ → Finset (List ℚ × List ℕ)
  | 0, rel, counts => {(rel, counts)}
  | fuel + 1, rel, counts =>
      insert (rel, counts) (((Finset.range classes.length).filter
        (fun c => 0 < counts.getD c 0)).biUnion fun c =>
          reachQ K classes fuel (zsucc rel counts c).1 (zsucc rel counts c).2 ∪
          reachQ K classes fuel (psucc K classes rel counts c).1 (psucc K classes rel counts c).2)

section Reduction
variable (I : Instance N m) (k : ℕ)

def Pq : ℚ := ∑ j, I.probability j * I.size j
def epsQ : ℚ := 1 / ((5 * k : ℕ) : ℚ)
def TQ : ℚ := ((N : ℚ) * Pq I) / epsQ k
def sigmaQ : ℚ := (epsQ k * Pq I) / ((N : ℚ) * (N : ℚ))
def DQ : ℚ := (epsQ k * Pq I) / (N : ℚ)
def baseQ : ℚ := 1 + epsQ k
def roundFuel : ℕ := N ^ 3 * (5 * k) ^ 3 + 1

def largeL : List (Fin N) := (List.finRange N).filter fun j => decide (TQ I k ≤ I.size j)
def restL : List (Fin N) := (List.finRange N).filter fun j => !decide (TQ I k ≤ I.size j)
def smallL : List (Fin N) := (restL I k).filter fun j => decide (I.size j < sigmaQ I k)
def mediumL : List (Fin N) := (restL I k).filter fun j => !decide (I.size j < sigmaQ I k)

def rsz (j : Fin N) : ℚ := (roundUp (baseQ k) (I.size j) (roundFuel (N := N) k) (sigmaQ I k)).val

def sizedL : List (ℚ × Fin N) := (mediumL I k).map fun j => (rsz I k j, j)
def classesL : List (DPClass N) :=
  groupClasses (sortBy classLe ((sizedL I k).map fun x => (x.1, I.probability x.2, x.2))).val
def counts0 : List ℕ := (classesL I k).map fun c => c.jobs.length
def rel0 : List ℚ := List.replicate m 0
def dpRoot : Addr := .dp (rel0 (m := m)) (counts0 I k)
def afterLarge : Addr := if (smallL I k).isEmpty then .wait else .small 0
def rootR : Addr := if (largeL I k).isEmpty then afterLarge I k else .test 0
def listL : List (Fin N) := largeL I k ++ smallL I k ++ mediumL I k

def roundedInst : Instance N m where
  size j := if j ∈ mediumL I k then max (rsz I k j) (I.size j) else I.size j
  probability := I.probability
  size_pos j := by
    split_ifs
    · exact lt_of_lt_of_le (I.size_pos j) (le_max_right _ _)
    · exact I.size_pos j
  probability_pos := I.probability_pos
  probability_le_one := I.probability_le_one

def RS : Finset (List ℚ × List ℕ) :=
  reachQ (5 * k) (classesL I k) (counts0 I k).sum (rel0 (m := m)) (counts0 I k)

def septOrder : List (Fin N) :=
  (sortBy classLe ((List.finRange N).map fun j =>
    (I.probability j * I.size j, (0 : ℚ), j))).val.map fun x => x.2.2

end Reduction

structure RedTable (I : Instance N m) (k : ℕ) (T : Table N) : Prop where
  test : ∀ i (h : i < (largeL I k).length), T (.test i) = some (.actual (largeL I k)[i]
    (I.size (largeL I k)[i])
    (if i + 1 = (largeL I k).length then afterLarge I k else .test (i + 1)) (.list (i + 1)))
  list : ∀ i (h : i < (listL I k).length), T (.list i) = some (.actual (listL I k)[i]
    (I.size (listL I k)[i]) (.list (i + 1)) (.list (i + 1)))
  listEnd : T (.list (listL I k).length) = none
  small : ∀ i (h : i < (smallL I k).length), T (.small i) = some (.actual (smallL I k)[i]
    (I.size (smallL I k)[i])
    (if i + 1 = (smallL I k).length then .wait else .small (i + 1))
    (if i + 1 = (smallL I k).length then .wait else .small (i + 1)))
  wait : T .wait = some (.idleUntil (DQ I k) (dpRoot I k))
  dpok : DPEntryOK I.probability (5 * k) (classesL I k) T
  dpclosed : DPClosed T
  root : (counts0 I k).all (· == 0) = true ∨ T (dpRoot I k) ≠ none

def StateBits (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (B : ℕ)
    (s : List ℚ × List ℕ) : Prop :=
  (∀ x ∈ s.1, ratBits x ≤ B) ∧ s.1.length ≤ B ∧ (∀ c ∈ s.2, c ≤ B) ∧ s.2.length ≤ B ∧
    ratBits (VQ prob K classes s.2.sum s.1 s.2) ≤ B

def GlobalBits (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (B : ℕ) : Prop :=
  K ≤ B ∧ classes.length ≤ B ∧ ∀ cl ∈ classes, ratBits cl.size ≤ B ∧ cl.jobs.length ≤ B ∧
    ∀ j ∈ cl.jobs, ratBits (prob j) ≤ B ∧ j.val ≤ B

end QP
end BernoulliQPTAS.Scheduling

end


