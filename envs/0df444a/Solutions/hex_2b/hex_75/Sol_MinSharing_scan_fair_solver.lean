-- Prove2me | solution 1 for MinSharing.scan_fair_solver
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:28:15.720083+00:00
-- url     : https://prove2.me/submissions/74b97184-2267-4a74-b80e-a75aed44e317

import Mathlib
import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate
import Theorems.hex_da.hex_14.Thm_MinSharing_scan_linear_solver
set_option autoImplicit false
open MinSharing MinSharing.Scan MinSharing.Candidate CompetitiveChores.RichFamily Finset
noncomputable section
namespace FairLP
open scoped Classical
variable {n b : ℕ}
abbrev Var (n b : ℕ) := Fin b × Fin n
abbrev Row (n b : ℕ) := Var n b ⊕ Var n b ⊕ (Fin b × Bool) ⊕ (Fin n × Fin n)

def tag (d : Candidate n) (k : Fin b) (j : Fin d.m) : ℝ :=
  if 1 < d.degree j ∧ d.prior j.val = k.val then 1 else 0

def solo (d : Candidate n) (i : Fin n) (j : Fin d.m) : ℝ :=
  if 1 < d.degree j then 0 else d.edge i j

def used (d : Candidate n) (k : Fin b) := ∑ j, tag d k j
def cap (d : Candidate n) (k : Fin b) (i : Fin n) := ∑ j, tag d k j * d.edge i j
def initU (d : Candidate n) (i l : Fin n) := ∑ j, d.v i j * solo d l j
def gain (d : Candidate n) (i : Fin n) (k : Fin b) := ∑ j, d.v i j * tag d k j

def fill (d : Candidate n) (y : Var n b → ℝ) (i : Fin n) (j : Fin d.m) :=
  solo d i j + ∑ k, tag d k j * y (k,i)

def base (d : Candidate n) (F : Fairness) (i l : Fin n) :=
  initU d i i - match F with
    | .prop => (1 / (n : ℝ)) * ∑ j, d.v i j
    | .ef => initU d i l

def coord (d : Candidate n) (i l : Fin n) (x : Var n b) :=
  if l = x.2 then gain d i x.1 else 0

def mat (d : Candidate n) (F : Fairness) : Row n b → Var n b → ℝ
  | .inl e, x => if e = x then -1 else 0
  | .inr (.inl e), x => if e = x then 1 else 0
  | .inr (.inr (.inl (k,s))), x => if k = x.1 then (if s then 1 else -1) else 0
  | .inr (.inr (.inr (i,l))), x =>
    (match F with | .prop => 0 | .ef => coord d i l x) - coord d i i x

def rhs (d : Candidate n) (F : Fairness) : Row n b → ℝ
  | .inl _ => 0
  | .inr (.inl (k,i)) => cap d k i
  | .inr (.inr (.inl (k,s))) => if s then used d k else -used d k
  | .inr (.inr (.inr (i,l))) => base d F i l

def fits (d : Candidate n) (F : Fairness) (y : Var n b → ℝ) :=
  ∀ r, ∑ x, mat d F r x * y x ≤ rhs d F r

theorem profile (d : Candidate n) (i l : Fin n) (y : Var n b → ℝ) :
    bundleUtility d.v i (fill d y l) = initU d i l + ∑ x, coord d i l x * y x := by
  simp only [bundleUtility,fill,mul_add,sum_add_distrib,initU,mul_sum,add_right_inj]
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp [coord,ite_mul,gain,sum_mul,mul_assoc]

theorem fits_iff (d : Candidate n) (F : Fairness) (y : Var n b → ℝ) :
    fits d F y ↔ (∀ k i, 0 ≤ y (k,i)) ∧ (∀ k i, y (k,i) ≤ cap d k i) ∧
      (∀ k, ∑ i, y (k,i) = used d k) ∧ IsFair F d.v (fill d y) := by
  have h1 (e : Var n b) :
      (∑ x, mat d F (.inl e) x * y x) ≤ rhs d F (.inl e) ↔ 0 ≤ y e := by
    simp [mat,rhs,ite_mul]
  have h2 (e : Var n b) :
      (∑ x, mat d F (.inr (.inl e)) x * y x) ≤ rhs d F (.inr (.inl e)) ↔
        y e ≤ cap d e.1 e.2 := by
    cases e
    simp [mat,rhs,ite_mul]
  have h3 (k : Fin b) (s : Bool) :
      (∑ x, mat d F (.inr (.inr (.inl (k,s)))) x * y x) ≤
        rhs d F (.inr (.inr (.inl (k,s)))) ↔
        if s then (∑ i, y (k,i)) ≤ used d k else used d k ≤ ∑ i, y (k,i) := by
    rw [Fintype.sum_prod_type, sum_comm]
    cases s <;> simp [mat,rhs,ite_mul]
  have h4 : (∀ i l, (∑ x, mat d F (.inr (.inr (.inr (i,l)))) x * y x) ≤
        rhs (b:=b) d F (.inr (.inr (.inr (i,l))))) ↔ IsFair F d.v (fill d y) := by
    cases F
    · simp only [IsFair,IsProp,mat,rhs,base,utilityProfile,profile,neg_mul,
        zero_sub, sum_neg_distrib]
      constructor
      · intro h i
        linarith [h i i]
      · intro h i _
        linarith [h i]
    · simp only [IsFair,IsEF,mat,rhs,base,profile,sub_mul,sum_sub_distrib]
      constructor <;> intro h i l <;> linarith [h i l]
  constructor
  · intro h
    refine ⟨fun k i => (h1 (k,i)).mp (h _), fun k i => (h2 (k,i)).mp (h _),
      fun k => le_antisymm ((h3 k true).mp (h _)) ((h3 k false).mp (h _)),
      h4.mp (fun _ _ => h _)⟩
  · rintro ⟨a,c,u,f⟩ (⟨k,i⟩|⟨k,i⟩|⟨k,s⟩|⟨i,l⟩)
    · exact (h1 _).mpr (a k i)
    · exact (h2 _).mpr (c k i)
    · apply (h3 k s).mpr
      rw [u]; simp
    · exact h4.mpr f i l

theorem prior_strict (d : Candidate n) {j q : Fin d.m} (h : j < q) (hj : 1 < d.degree j) :
    d.prior j.val < d.prior q.val := by
  unfold prior
  apply card_lt_card
  constructor
  · intro o ho
    obtain ⟨hu,h1,h2⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨hu, h1.trans h,h2⟩
  · intro back
    have he := back (show j ∈ univ.filter (fun o => o.val < q.val ∧ 1 < d.degree o)
      from mem_filter.mpr ⟨mem_univ _, h, hj⟩)
    exact (lt_irrefl _) (mem_filter.mp he).2.1

theorem exists_slot (d : Candidate n) (h : d.valid b) (j : Fin d.m) (hj : 1 < d.degree j) :
    ∃ k : Fin b, d.prior j.val = k.val := by
  let s := univ.filter (fun o : Fin d.m => 1 < d.degree o)
  have lt : d.prior j.val < s.card := by
    unfold prior
    apply card_lt_card
    constructor
    · intro o ho
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ho).2.2⟩
    · intro back
      have he := back (mem_filter.mpr ⟨mem_univ j,hj⟩)
      exact (lt_irrefl _) (mem_filter.mp he).2.1
  have le : s.card ≤ d.shares := by
    unfold shares
    have e : s.card = ∑ o : Fin d.m, if 1 < d.degree o then 1 else (0 : ℕ) := by
      simp [s]
    rw [e]
    exact sum_le_sum fun o _ => by split <;> omega
  exact ⟨⟨_,lt.trans_le (le.trans h.2)⟩, rfl⟩

theorem only_slot (d : Candidate n) (k : Fin b) (j : Fin d.m)
    (hj : 1 < d.degree j) (hk : d.prior j.val = k.val) (f : Fin d.m → ℝ) :
    ∑ o, tag d k o * f o = f j := by
  rw [sum_eq_single j]
  · simp [tag,hj,hk]
  · intro o _ h
    by_cases he : 1 < d.degree o ∧ d.prior o.val = k.val
    · rcases h.lt_or_gt with lt|lt
      · exact False.elim ((prior_strict d lt he.1).ne (he.2.trans hk.symm))
      · exact False.elim ((prior_strict d lt hj).ne (hk.trans he.2.symm))
    · simp [tag,he]
  · simp

theorem shared_fill (d : Candidate n) (y : Var n b → ℝ) (k : Fin b) (j : Fin d.m)
    (hj : 1 < d.degree j) (hk : d.prior j.val = k.val) (i : Fin n) :
    fill d y i j = y (k,i) := by
  simp [fill,solo,tag,hj,hk,← Fin.ext_iff,ite_mul]

theorem edge_sum (d : Candidate n) (j : Fin d.m) : ∑ i, d.edge i j = (d.degree j : ℝ) := by
  simp [edge,degree]

theorem sound (d : Candidate n) (hv : d.valid b) (F : Fairness) (y : Var n b → ℝ)
    (h : fits d F y) : d.fair F (fill d y) := by
  obtain ⟨hn,hc,hm,hf⟩ := (fits_iff d F y).mp h
  have nonneg (i j) : 0 ≤ fill d y i j := by
    by_cases hj : 1 < d.degree j
    · obtain ⟨k,hk⟩ := exists_slot d hv j hj
      rw [shared_fill d y k j hj hk]
      exact hn k i
    · simp [fill,solo,tag,hj,edge]; split <;> norm_num
  refine ⟨⟨nonneg,?_⟩,hf,?_⟩
  · intro j
    by_cases hj : 1 < d.degree j
    · obtain ⟨k,hk⟩ := exists_slot d hv j hj
      simp only [shared_fill d y k j hj hk,hm]
      simpa [used] using only_slot d k j hj hk (fun _ => 1)
    · have he : d.degree j = 1 := by have := hv.1 j; omega
      simpa [fill,solo,tag,hj,he] using (edge_sum d j).trans (by simp [he])
  · intro i j hi
    by_contra he
    by_cases hj : 1 < d.degree j
    · obtain ⟨k,hk⟩ := exists_slot d hv j hj
      rw [shared_fill d y k j hj hk] at hi
      have e : cap d k i = d.edge i j := only_slot d k j hj hk (d.edge i)
      exact (hi.trans_le (hc k i)).ne (by simp [e,edge,he])
    · simp [fill,solo,tag,hj,edge,he] at hi

theorem complete (d : Candidate n) (hv : d.valid b) (F : Fairness)
    (z : Fin n → Fin d.m → ℝ) (hz : d.fair F z) : ∃ y : Var n b → ℝ, fits d F y := by
  let y : Var n b → ℝ := fun x => ∑ j, tag d x.1 j * z x.2 j
  have le (i j) : z i j ≤ d.edge i j := by
    unfold edge
    split
    · exact (single_le_sum (f := fun i => z i j) (fun i _ => hz.1.1 i j)
        (mem_univ i)).trans_eq (hz.1.2 j)
    · next he => exact le_of_not_gt (fun hi => he (hz.2.2 i j hi))
  have pos (k : Fin b) (j) : 0 ≤ tag d k j := by unfold tag; split <;> norm_num
  refine ⟨y,(fits_iff d F y).mpr ⟨?_,?_,?_,?_⟩⟩
  · exact fun k i => sum_nonneg fun j _ => mul_nonneg (pos k j) (hz.1.1 _ _)
  · exact fun k i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le _ _) (pos k j)
  · intro k
    unfold y
    rw [sum_comm]
    simp [← mul_sum,hz.1.2,used]
  · suffices h : fill d y = z by rw [h]; exact hz.2.1
    funext i j
    by_cases hj : 1 < d.degree j
    · obtain ⟨k,hk⟩ := exists_slot d hv j hj
      rw [shared_fill d y k j hj hk]
      exact only_slot d k j hj hk (z i)
    · have he : d.degree j = 1 := by have := hv.1 j; omega
      have eq : ∑ l, z l j = ∑ l, d.edge l j := by rw [edge_sum,he,hz.1.2]; simp
      have hle := (sum_eq_sum_iff_of_le (s:=univ) (fun l _ => le l j)).mp eq i (mem_univ i)
      simpa [fill,solo,tag,hj] using hle.symm

variable {I J X L : Type} {S : Source X L} {T : X → ℕ}
private theorem canIte {a b c d : X → ℝ}
    (ha : Can S T a) (hb : Can S T b) (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x ≤ b x then c x else d x) := by
  simpa only [sub_nonpos] using Can.branch (ha.sub hb) hc hd

private theorem canSum [Fintype J] (a : X → J → ℝ)
    (ha : ∀ j, Can S T (fun x => a x j)) : Can S T (fun x => ∑ j, a x j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Can.const (S:=S) (T:=T) 0)
  | @insert j s h ih => simpa [Finset.sum_insert h] using (ha j).add ih


theorem canIfLt {a b c d : X → ℝ}
    (ha : Can S T a) (hb : Can S T b) (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x < b x then c x else d x) := by
  simpa only [← not_le,ite_not] using canIte hb ha hd hc

theorem canIfEq {a b c d : X → ℝ}
    (ha : Can S T a) (hb : Can S T b) (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x = b x then c x else d x) := by
  have h := canIte ha hb (canIte hb ha hc hd) hd
  convert h using 1
  funext x
  split_ifs <;> grind

theorem sumCol {D : X → Candidate n} (h : Readable S T D)
    (g : ∀ d : Candidate n, Fin d.m → ℝ)
    (step : ∀ {Y K : Type} (Q : Source Y K) (U : Y → ℕ) (f : Y → X)
      (j : ∀ y, Fin (D (f y)).m),
      (∀ i, Can Q U (fun y => (D (f y)).v i (j y))) →
      (∀ i, Can Q U (fun y => (D (f y)).edge i (j y))) →
      Can Q U (fun y => ((D (f y)).prior (j y).val : ℝ)) →
      Can Q U (fun y => g (D (f y)) (j y))) :
    Can S T (fun x => ∑ j, g (D x) j) := by
  let s := fun (x : X) (t : ℕ) (_ : Unit) => ∑ j : Fin (D x).m,
    if j.val < t then g (D x) j else 0
  have next (x : X) (j : Fin (D x).m) :
      s x (j.val+1) () = s x j.val () + g (D x) j := by
    unfold s
    have e (k : Fin (D x).m) :
        (if k.val < j.val+1 then g (D x) k else 0) =
        (if k.val < j.val then g (D x) k else 0) +
        (if k = j then g (D x) k else 0) := by
      split_ifs <;> simp_all only [zero_add,add_zero] <;> omega
    simp only [e,sum_add_distrib]; simp
  have hs : Can S T (fun x => s x (D x).m ()) := by
    refine h.fold s (fun _ => ?_) ?_ ()
    · simpa [s] using (Can.const (S:=S) (T:=T) 0)
    · intro Y K Q U f j _ hprev hv he hp i
      cases i
      simp only [next]
      exact (hprev ()).add (step Q U f j hv he hp)
  simpa [s] using hs

theorem canDegree {D : X → Candidate n} {j : ∀ x, Fin (D x).m}
    (he : ∀ i, Can S T (fun x => (D x).edge i (j x))) :
    Can S T (fun x => ((D x).degree (j x) : ℝ)) := by
  simpa only [edge_sum] using canSum (fun x i => (D x).edge i (j x)) he

theorem canSolo {D : X → Candidate n} {j : ∀ x, Fin (D x).m}
    (he : ∀ i, Can S T (fun x => (D x).edge i (j x))) (i : Fin n) :
    Can S T (fun x => solo (D x) i (j x)) := by
  simpa [solo] using canIfLt (Can.const 1) (canDegree he) (Can.const 0) (he i)

theorem canTag {D : X → Candidate n} {j : ∀ x, Fin (D x).m}
    (he : ∀ i, Can S T (fun x => (D x).edge i (j x)))
    (hp : Can S T (fun x => ((D x).prior (j x).val : ℝ))) (k : Fin b) :
    Can S T (fun x => tag (D x) k (j x)) := by
  simpa [tag, ite_and] using canIfLt (Can.const 1) (canDegree he)
    (canIfEq hp (Can.const (k.val : ℝ)) (Can.const 1) (Can.const 0)) (Can.const 0)

theorem canCoord {D : X → Candidate n} (h : Readable S T D)
    (i l : Fin n) (e : Var n b) : Can S T (fun x => coord (D x) i l e) := by
  by_cases hi : l = e.2
  · simp only [coord,if_pos hi]
    exact sumCol h (fun d j => d.v i j * tag d e.1 j)
      (fun _ _ _ _ hv he hp => (hv i).mul (canTag he hp e.1))
  · simp only [coord,if_neg hi]
    exact Can.const _

theorem canMat {D : X → Candidate n} (h : Readable S T D)
    (F : Fairness) (r : Row n b) (e : Var n b) :
    Can S T (fun x => mat (D x) F r e) := by
  rcases r with i|i|⟨k,u⟩|⟨i,l⟩
  · exact Can.const _
  · exact Can.const _
  · exact Can.const _
  · cases F
    · exact (Can.const _).sub (canCoord h i i e)
    · exact (canCoord h i l e).sub (canCoord h i i e)

theorem canRhs {D : X → Candidate n} (h : Readable S T D)
    (F : Fairness) (r : Row n b) : Can S T (fun x => rhs (D x) F r) := by
  rcases r with i|⟨k,i⟩|⟨k,u⟩|⟨i,l⟩
  · exact Can.const _
  · exact sumCol h (fun d j => tag d k j * d.edge i j)
      (fun _ _ _ _ _ he hp => (canTag he hp k).mul (he i))
  · have e : Can S T (fun x => used (D x) k) :=
      sumCol h (fun d j => tag d k j) (fun _ _ _ _ _ he hp => canTag he hp k)
    cases u
    · simpa only [rhs, Bool.false_eq_true, if_false,zero_sub] using (Can.const 0).sub e
    · exact e
  · have e (r : Fin n) : Can S T (fun x => initU (D x) i r) :=
      sumCol h (fun d j => d.v i j * solo d r j)
        (fun _ _ _ _ hv he _ => (hv i).mul (canSolo he r))
    cases F
    · exact (e i).sub ((Can.const (1/(n:ℝ))).mul
        (sumCol h (fun d j => d.v i j) (fun _ _ _ _ hv _ _ => hv i)))
    · exact (e i).sub (e l)

theorem canAll [Fintype I] (f g : X → I → ℝ)
    (hf : ∀ i, Can S T (fun x => f x i)) (hg : ∀ i, Can S T (fun x => g x i)) :
    Can S T (fun x => if ∀ i, f x i ≤ g x i then 1 else 0) := by
  have H (s : Finset I) :
      Can S T (fun x => if ∀ i ∈ s, f x i ≤ g x i then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Can.const (S:=S) (T:=T) 1)
    | @insert i s hi ih =>
      simpa [Finset.forall_mem_insert,ite_and] using canIte (hf i) (hg i) ih (Can.const 0)
  simpa using H univ

theorem canFits {D : X → Candidate n} (h : Readable S T D)
    (F : Fairness) (y : X → Var n b → ℝ) (hy : ∀ x, Can S T (fun t => y t x)) :
    Can S T (fun x => if fits (D x) F (y x) then 1 else 0) := by
  let f := fun x (r : Row n b) => ∑ t, mat (D x) F r t * y x t
  have hf (r) : Can S T (fun x => f x r) :=
    canSum (fun x t => mat (D x) F r t * y x t)
      (fun t => (canMat h F r t).mul (hy t))
  convert canAll f (fun x => rhs (D x) F) hf (canRhs h F) using 1
  funext x
  unfold fits f
  split_ifs <;> rfl

end FairLP

open FairLP
theorem solution (n : ℕ) (_hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ (ok : Candidate n → ℝ) (z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ),
    (∀ d, d.valid b → (0 < ok d ↔ ∃ y, d.fair F y) ∧ (0 < ok d → d.fair F (z d))) ∧
    ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (D : X → Candidate n),
      Candidate.Readable S T D → Can S T (fun x => ok (D x)) ∧
      ∀ (i : Fin n) (j : ∀ x, Fin (D x).m), Can S T (fun x => ((j x).val : ℝ)) →
        Can S T (fun x => z (D x) i (j x)) := by

  classical
  obtain ⟨solve,spec,can⟩ := scan_linear_solver (Row n b) (Var n b)
  let y := fun d => solve (mat d F) (rhs d F)
  refine ⟨fun d => if fits d F (y d) then 1 else 0,fun d => fill d (y d),?_,?_⟩
  · intro d hv
    have ok : 0 < (if fits d F (y d) then (1:ℝ) else 0) ↔ fits d F (y d) := by
      split <;> simp_all only [zero_lt_one, lt_self_iff_false]
    refine ⟨⟨fun h => ⟨_,sound d hv F _ (ok.mp h)⟩,?_⟩, fun h => sound d hv F _ (ok.mp h)⟩
    rintro ⟨z,hz⟩
    exact ok.mpr (spec _ _ (complete d hv F z hz))
  · intro X L S T D h
    have hy := can S T (fun x => mat (D x) F) (fun x => rhs (D x) F)
      (canMat h F) (canRhs h F)
    refine ⟨canFits h F (fun x => y (D x)) hy, ?_⟩
    intro i j hj
    obtain ⟨he,hp⟩ := h.query j hj
    exact (canSolo he i).add (canSum (fun x k => tag (D x) k (j x) * y (D x) (k,i))
      (fun k => (canTag he hp k).mul (hy (k,i))))
