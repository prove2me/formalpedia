-- Prove2me | solution 1 for XYSort.sampled_comparisons
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:06:12.106419+00:00
-- url     : https://prove2.me/submissions/7b81645e-57d9-4f9f-aa2f-64198f8494cf

import Definitions.hex_20.hex_9f.Def_XYMatching
import Definitions.hex_77.hex_ad.Def_XYSample
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_99.hex_67.Thm_XYSort_inversion_weight
import Theorems.hex_ea.hex_52.Thm_XYSort_sample

/-!
Claim 3.2 of Sorting X+Y. The proof first counts possible surrogate orders
using the row and column sums of ranks. A large deletion distance gives a
matching of inverted pairs, which survives sampling except on a small event.
The dyadic comparisons detect such a matching via its inverse-distance weight.
The proof ends by projecting the conditional sampling experiment onto
uniform subsets and writing the order guarantee in terms of cells.
-/

/- Counting the possible orders of integer sums. -/
namespace XYSort
open Finset

variable {n : ℕ}
def IsSumRank (r : Cell n → ℕ) : Prop :=
  Function.Injective r ∧ (∀ p, r p < n^2) ∧
    ∃ A B : Fin n → ℤ, ∀ p q : Cell n, r p < r q ↔
      val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private noncomputable def rankPerm {r : Cell n → ℕ} (hr : IsSumRank r) :
    Cell n ≃ Fin (n^2) :=
  Equiv.ofBijective (fun p => ⟨r p, hr.2.1 p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hr.1 (congrArg Fin.val h), by simp [Cell, Fintype.card_prod, pow_two]⟩)

private theorem prec_card {r : Cell n → ℕ} (hr : IsSumRank r) (p : Cell n) :
    (univ.filter fun q => r q < r p).card = r p := by
  conv_rhs => rw [← card_range (r p)]
  refine card_bij (fun q _ => r q) (fun q h => mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ h => hr.1 h) ?_
  intro k hk
  obtain ⟨q,hq⟩ := (rankPerm hr).surjective ⟨k,(mem_range.mp hk).trans (hr.2.1 p)⟩
  have e : r q = k := congrArg Fin.val hq
  exact ⟨q, mem_filter.mpr ⟨mem_univ _, e.trans_lt (mem_range.mp hk)⟩, e⟩

private def moments (r : Cell n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => ∑ j, r (i,j), fun j => ∑ i, r (i,j))

private theorem dot_sum (r : Cell n → ℕ) (A B : Fin n → ℤ) :
    ∑ p, val A B p * (r p : ℤ) =
      (∑ i, A i * ((moments r).1 i : ℤ)) + ∑ j, B j * ((moments r).2 j : ℤ) := by
  simp only [moments, Fintype.sum_prod_type, val, add_mul, sum_add_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun i j => B j * (r (i,j) : ℤ))]

private theorem tied_inversion {r s : Cell n → ℕ} (hr : IsSumRank r) (hs : IsSumRank s)
    (heq : moments r = moments s) (p q : Cell n) (hp : r p < r q) (hq : s q < s p) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  obtain ⟨A,B,hord⟩ := hr.2.2
  let σ : Equiv.Perm (Cell n) := (rankPerm hs).trans (rankPerm hr).symm
  have hσ (x : Cell n) : r (σ x) = s x :=
    congrArg Fin.val ((rankPerm hr).apply_symm_apply (rankPerm hs x))
  have mono : Monovary (val A B) (fun x => (r x : ℤ)) := by
    intro i j h
    have h' : r i < r j := by dsimp at h; exact_mod_cast h
    rcases (hord i j).mp h' with hlt | ⟨he,_⟩
    · exact hlt.le
    · exact he.le
  have mono' := (mono.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)).mp (by
    simp only [hσ]
    rw [dot_sum, dot_sum, heq])
  have hba : val A B q ≤ val A B p := mono' (i := q) (j := p) (by
    simp only [Function.comp_apply,hσ]
    exact_mod_cast hq)
  exact ((hord p q).mp hp).resolve_left (not_lt.mpr hba) |>.2

private theorem moments_inj {r s : Cell n → ℕ} (hr : IsSumRank r) (hs : IsSumRank s)
    (heq : moments r = moments s) : r = s := by
  funext p
  rw [← prec_card hr p, ← prec_card hs p]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  have h₁ := tied_inversion hr hs heq q p
  have h₂ := tied_inversion hs hr heq.symm p q
  have h₃ := tied_inversion hr hs heq p q
  have h₄ := tied_inversion hs hr heq.symm q p
  by_cases h : p = q
  · simp [h]
  have hn : r p ≠ r q := hr.1.ne h
  have hn' : s p ≠ s q := hs.1.ne h
  omega

private theorem line_sum_lt {r : Cell n → ℕ} (hr : IsSumRank r) (f : Fin n → Cell n) :
    ∑ i, r (f i) < n^3 + 1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Fin n, n^2 := sum_le_sum fun i _ => (hr.2.1 _).le
    _ = n^3 := by simp; ring

theorem order_count (F : Finset (Cell n → ℕ)) (hF : ∀ r ∈ F, IsSumRank r) :
    F.card ≤ (n^3+1)^(2*n) := by
  let encode : F → (Fin n → Fin (n^3+1)) × (Fin n → Fin (n^3+1)) := fun r =>
    (fun i => ⟨(moments r.val).1 i, line_sum_lt (hF r.val r.property) (fun j => (i,j))⟩,
     fun j => ⟨(moments r.val).2 j, line_sum_lt (hF r.val r.property) (fun i => (i,j))⟩)
  have inj : Function.Injective encode := by
    intro r s e
    apply Subtype.ext
    apply moments_inj (hF r.val r.property) (hF s.val s.property)
    exact Prod.ext (funext fun i => congrArg Fin.val (congrFun (congrArg Prod.fst e) i))
      (funext fun j => congrArg Fin.val (congrFun (congrArg Prod.snd e) j))
  simpa [Fintype.card_prod,Fintype.card_fun,two_mul,pow_add] using
    Fintype.card_le_of_injective encode inj

end XYSort

namespace XYSort
open Finset

noncomputable def allRanks (n : ℕ) : Finset (Cell n → ℕ) := by
  classical
  exact (univ.image fun r : Cell n → Fin (n^2) => fun p => (r p).val).filter IsSumRank

variable {n : ℕ}

@[simp] theorem mem_allRanks {r : Cell n → ℕ} : r ∈ allRanks n ↔ IsSumRank r := by
  classical
  unfold allRanks
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨fun p => ⟨r p,h.2.1 p⟩,mem_univ _,rfl⟩,h⟩⟩

theorem allRanks_card (n : ℕ) : (allRanks n).card ≤ (n^3+1)^(2*n) :=
  order_count _ (fun _ h => mem_allRanks.mp h)

private def before (A B : Fin n → ℤ) (p q : Cell n) : Prop :=
  val A B p < val A B q ∨
    (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private noncomputable def predecessors (A B : Fin n → ℤ) (p : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun q => before A B q p)

private theorem mem_predecessors (A B : Fin n → ℤ) (p q : Cell n) :
    p ∈ predecessors A B q ↔ before A B p q := by
  classical
  simp [predecessors]

noncomputable def sumRank (A B : Fin n → ℤ) (p : Cell n) : ℕ :=
  (predecessors A B p).card

private theorem before_total (A B : Fin n → ℤ) (p q : Cell n) (h : p ≠ q) :
    before A B p q ∨ before A B q p := by
  have hh : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact h (Prod.ext he.1 he.2)
  unfold before
  omega

private theorem sumRank_lt (A B : Fin n → ℤ) (p q : Cell n) (h : before A B p q) :
    sumRank A B p < sumRank A B q := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [mem_predecessors] at hx ⊢
    unfold before at *
    omega
  · intro hsub
    have hself := (mem_predecessors A B p p).mp (hsub ((mem_predecessors A B p q).mpr h))
    unfold before at hself
    omega

theorem sumRank_lt_iff (A B : Fin n → ℤ) (p q : Cell n) :
    sumRank A B p < sumRank A B q ↔ val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  refine ⟨fun h => ?_,sumRank_lt A B p q⟩
  have hne : p ≠ q := ne_of_apply_ne (sumRank A B) h.ne
  exact (before_total A B p q hne).resolve_right fun h' => h.asymm (sumRank_lt A B q p h')

theorem sumRank_mem (A B : Fin n → ℤ) : sumRank A B ∈ allRanks n := by
  apply mem_allRanks.mpr
  refine ⟨?_,?_,A,B,sumRank_lt_iff A B⟩
  · intro p q he
    by_contra hne
    rcases before_total A B p q hne with h | h
    · exact (sumRank_lt A B p q h).ne he
    · exact (sumRank_lt A B q p h).ne he.symm
  · intro p
    have h : predecessors A B p ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have hself := (mem_predecessors A B p p).mp (hs (mem_univ p))
      unfold before at hself
      omega
    simpa [sumRank,Cell,Fintype.card_prod,pow_two] using card_lt_card h

end XYSort

/- Surviving inversions under fixed-size sampling. -/
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def CloseOrder (a r : V → ℕ) (h : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ h ∧ ∀ x ∉ D, ∀ y ∉ D, a x < a y → r x < r y

def InvSet (a r : V → ℕ) (M : Finset (V × V)) : Prop :=
  ∀ p ∈ M, a p.1 < a p.2 ∧ r p.2 < r p.1

theorem order_witness (a r : V → ℕ) (hr : Function.Injective r) (m : ℕ)
    (far : ¬ CloseOrder a r (2*m)) :
    ∃ M : Finset (V × V), IsMatching M ∧ M.card = m ∧ InvSet a r M := by
  classical
  let C := (univ : Finset (V × V)).powerset.filter fun M => IsMatching M ∧ InvSet a r M
  have hc : ∅ ∈ C := by simp [C, IsMatching, InvSet]
  obtain ⟨M,hM,hmax⟩ := C.exists_max_image Finset.card ⟨_,hc⟩
  obtain ⟨ham,hi⟩ := (mem_filter.mp hM).2
  have hm : m ≤ M.card := by
    by_contra! lt
    let D := M.image Prod.fst ∪ M.image Prod.snd
    apply far
    refine ⟨D,(card_union_le _ _).trans ?_,?_⟩
    · exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
    intro x hx y hy ha
    by_contra! h
    have xy : x ≠ y := fun e => (ne_of_lt ha) (congrArg a e)
    have ry : r y < r x := lt_of_le_of_ne h (fun e => xy (hr e.symm))
    have fresh (p : V × V) (hp : p ∈ M) :
        x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 := by
      have l : p.1 ∈ D := mem_union_left _ (mem_image_of_mem Prod.fst hp)
      have u : p.2 ∈ D := mem_union_right _ (mem_image_of_mem Prod.snd hp)
      exact ⟨fun e => hx (e.symm ▸ l),fun e => hx (e.symm ▸ u),
             fun e => hy (e.symm ▸ l),fun e => hy (e.symm ▸ u)⟩
    have more : insert (x,y) M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),⟨?_,?_⟩,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact xy
        · exact ham.1 p hp
      · intro p hp q hq hn
        rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
        · exact (hn rfl).elim
        · exact fresh q hq
        · obtain ⟨b,c,d,e⟩ := fresh p hp
          exact ⟨b.symm,d.symm,c.symm,e.symm⟩
        · exact ham.2 p hp q hq hn
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact ⟨ha,ry⟩
        · exact hi p hp
    have hn : (x,y) ∉ M := fun h => (fresh (x,y) h).1 rfl
    have := hmax _ more
    rw [card_insert_of_notMem hn] at this
    omega
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq hm
  exact ⟨S,⟨fun p hp => ham.1 p (sub hp),fun p hp q hq => ham.2 p (sub hp) q (sub hq)⟩,
    eq,fun p hp => hi p (sub hp)⟩

theorem sample_orders {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a : V → ℕ) (F : Finset (V → ℕ)) (hf : ∀ r ∈ F, Function.Injective r)
    (m k : ℕ) :
    let s := (Fintype.card V + 1) / d
    let Ω := univ.filter (fun x : V → Fin d => sampleSize x = s)
    0 < Ω.card ∧ ∃ B ⊆ Ω,
      (2*d^2)^m * B.card ≤ F.card * 2^k * (2*d^2 - 1)^m * (Fintype.card V+1) * Ω.card ∧
      ∀ x ∈ Ω, x ∉ B → ∀ r ∈ F, ¬ CloseOrder a r (2*m) →
        ∃ M, IsMatching M ∧ InvSet a r M ∧ k ≤ retained M x := by
  classical
  intro s Ω
  let G := F.filter fun r => ¬ CloseOrder a r (2*m)
  have wit (r : V → ℕ) (h : r ∈ G) := order_witness a r
    (hf r (mem_filter.mp h).1) m (mem_filter.mp h).2
  choose! pick hp using wit
  let C := G.image pick
  have hC : ∀ M ∈ C, IsMatching M ∧ M.card = m := by
    intro M hM
    obtain ⟨r,h,rfl⟩ := mem_image.mp hM
    exact ⟨(hp r h).1,(hp r h).2.1⟩
  obtain ⟨pos,bnd⟩ := sample hd m k C hC
  have c : C.card ≤ F.card := card_image_le.trans (filter_subset _ _ |> card_le_card)
  refine ⟨pos, failures d s k C, ?_,bnd.trans (by gcongr),?_⟩
  · exact fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  intro x hx hgood r hr hfar
  have hg : r ∈ G := mem_filter.mpr ⟨hr,hfar⟩
  refine ⟨pick r,(hp r hg).1,(hp r hg).2.2,?_⟩
  by_contra! h
  apply hgood
  simp only [failures, mem_filter, mem_univ, true_and]
  exact ⟨(mem_filter.mp hx).2, pick r, mem_image_of_mem pick hg,h⟩
end XYSort

/- The probability of selecting an inverted pair. -/
namespace XYSort
open Finset
abbrev Query (b : ℕ) := Fin (b+1) × Fin (2^b)
variable {s b : ℕ}
def destination (i : Fin s) (q : Query b) := i.val + q.2.val % (2^q.1.val) + 1
def violation (r : Fin s → ℕ) (i : Fin s) (q : Query b) : Bool :=
  if h : destination i q < s then decide (r ⟨destination i q, h⟩ < r i) else false

private def destIdx (i : Fin s) (q : Query b) : Fin s :=
  ⟨destination i q % s, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def hits (b : ℕ) (r : Fin s → ℕ) (i : Fin s) :=
  univ.filter (fun q : Query b => violation r i q)

private theorem count_dest (hs : s ≤ 2^b) (r : Fin s → ℕ) (i j : Fin s)
    (hij : i < j) (hr : r j < r i) :
    2^b ≤ 2 * (j.val - i.val) * ((hits b r i).filter (fun q => destIdx i q = j)).card := by
  let d := j.val - i.val
  let l := Nat.clog 2 d
  have hd : 0 < d := by unfold d; omega
  have hl : l ≤ b := Nat.clog_le_of_le_pow (by unfold d; omega)
  have lo : d ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hi : 2^l ≤ 2*d := by
    by_cases hz : l = 0
    · rw [hz, pow_zero]; omega
    have hl' : 2^(l-1) < d := Nat.pow_lt_of_lt_clog (by change l-1 < l; omega)
    calc
      _ = 2^(l-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega
  have hpow : 2^l * 2^(b-l) = 2^b := by rw [← pow_add]; congr 1; omega
  have hlt : d-1 < 2^l := by omega
  let f : Fin (2^(b-l)) → Query b := fun t =>
    (⟨l, by omega⟩, ⟨d-1 + 2^l * t.val, by
      have ht := Nat.mul_le_mul_left (2^l) t.isLt
      rw [Nat.mul_succ,hpow] at ht
      omega⟩)
  have hcard : 2^(b-l) ≤ ((hits b r i).filter (fun q => destIdx i q = j)).card := by
    rw [← Fintype.card_fin (2^(b-l)), ← card_univ]
    apply card_le_card_of_injOn f
    · intro t _
      have he : destination i (f t) = j.val := by
        simp only [destination,f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
        unfold d; omega
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        simp [violation,he,j.isLt,hr]
      · apply Fin.ext
        simp [destIdx,he,Nat.mod_eq_of_lt j.isLt]
    · intro t _ u _ h
      have eq := congrArg (fun q : Query b => q.2.val) h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^l) (Nat.add_left_cancel eq))
  exact hpow.ge.trans (Nat.mul_le_mul hi hcard)

theorem query_lower (hs : s ≤ 2^b) (r : Fin s → ℕ) (M : Finset (Fin s × Fin s))
    (hinv : ∀ p ∈ M, p.1 < p.2 ∧ r p.2 < r p.1)
    (hl : Set.InjOn Prod.fst (↑M : Set (Fin s × Fin s)))
    (hr : Set.InjOn Prod.snd (↑M : Set (Fin s × Fin s))) :
    (M.card : ℝ) / (4*((b:ℝ)+1)) ≤ ∑ i, ((Finset.univ.filter (fun q : Query b =>
      violation r i q)).card : ℝ) / (Fintype.card (Query b) : ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  apply (inversion_weight r M hinv hl hr).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  change _ ≤ ((hits b r i).card : ℝ) / _ * _
  have hcard := card_eq_sum_card_fiberwise (s := hits b r i) (t := univ) (f := destIdx i)
    (fun _ _ => mem_univ _)
  rw [hcard,Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_mul,mul_sum]
  apply sum_le_sum
  intro j _
  simp only [Query,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat]
  split
  · rename_i h
    have hd : (0:ℝ) < ((j.val-i.val : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h.1
    have hc : (2:ℝ)^b ≤ 2 * ((j.val-i.val : ℕ):ℝ) *
        (((hits b r i).filter (fun q => destIdx i q = j)).card : ℝ) := by
      exact_mod_cast count_dest hs r i j h.1 h.2
    field_simp
    linarith only [hc]
  · rw [mul_zero]; positivity
end XYSort

/- A lower-tail estimate for the independent comparisons. -/
namespace XYSort
open Finset

variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem divsum {α : Type} (s : Finset α) (f : α → ℝ) (y : ℝ) : (∑ a ∈ s, f a) / y = ∑ a ∈ s, f a / y := by simp_rw [div_eq_mul_inv, sum_mul]

private theorem single_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) / 2) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2 + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← divsum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ / 2)) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) / 2) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment (bad i)
      _ = Real.exp (-(∑ i, q i) / 2) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← divsum, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem comparison_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => comparison_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end XYSort

/- From sampled inversions to failed comparisons. -/
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d s b : ℕ} [NeZero d]

omit [Fintype V] in
theorem sample_transfer (x : V → Fin d) (a r : V → ℕ) (e : Fin s → V)
    (he : StrictMono (a ∘ e)) (hx : ∀ v, x v = 0 ↔ ∃ i, e i = v)
    (M : Finset (V × V)) (hm : IsMatching M) (hi : InvSet a r M) :
    ∃ P : Finset (Fin s × Fin s), retained M x ≤ P.card ∧
      (∀ p ∈ P, p.1 < p.2 ∧ (r ∘ e) p.2 < (r ∘ e) p.1) ∧
      Set.InjOn Prod.fst (↑P : Set (Fin s × Fin s)) ∧
      Set.InjOn Prod.snd (↑P : Set (Fin s × Fin s)) := by
  let f : Fin s × Fin s → V × V := fun p => (e p.1,e p.2)
  let P := univ.filter fun p => f p ∈ M
  have inj : Function.Injective e := Function.Injective.of_comp he.injective
  have fi : Function.Injective f := fun p q h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have mem (p) (h : p ∈ P) : f p ∈ M := (mem_filter.mp h).2
  refine ⟨P,?_,?_,?_,?_⟩
  · apply le_trans _ (card_image_le (f := f) (s := P))
    apply card_le_card
    intro p hp
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hp
    obtain ⟨i,ei⟩ := (hx _).mp h1
    obtain ⟨j,ej⟩ := (hx _).mp h2
    have eq : f (i,j) = p := Prod.ext ei ej
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hp⟩,eq⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := hi _ (mem p hp)
    exact ⟨he.lt_iff_lt.mp h1,h2⟩
  · intro p hp q hq h
    by_contra ne
    exact (hm.2 _ (mem p hp) _ (mem q hq) (fun h => ne (fi h))).1 (congrArg e h)
  · intro p hp q hq h
    by_contra ne
    exact (hm.2 _ (mem p hp) _ (mem q hq) (fun h => ne (fi h))).2.2.2 (congrArg e h)

def misses (r : V → ℕ) (e : Fin s → V) (y : Fin s → Query b) : ℕ :=
  (univ.filter (fun i => violation (r ∘ e) i (y i))).card

noncomputable def undetected (a : V → ℕ) (F : Finset (V → ℕ)) (m h b : ℕ)
    (e : Fin s → V) : Finset (Fin s → Query b) := by
  classical
  exact (F.filter fun r => ¬ CloseOrder a r (2*m)).biUnion fun r =>
    univ.filter fun y : Fin s → Query b => misses r e y ≤ h

omit [Fintype V] [DecidableEq V] in
theorem mem_undetected (a : V → ℕ) (F : Finset (V → ℕ)) (m h b : ℕ)
    (e : Fin s → V) (y : Fin s → Query b) :
    y ∈ undetected a F m h b e ↔
    ∃ r ∈ F, ¬ CloseOrder a r (2*m) ∧ misses r e y ≤ h := by
  classical
  simp [undetected,and_assoc]

omit [Fintype V] in
theorem undetected_bound (hs : s ≤ 2^b) (a : V → ℕ) (F : Finset (V → ℕ))
    (m k h : ℕ) (x : V → Fin d) (e : Fin s → V)
    (he : StrictMono (a ∘ e)) (hx : ∀ v, x v = 0 ↔ ∃ i, e i = v)
    (good : ∀ r ∈ F, ¬ CloseOrder a r (2*m) →
        ∃ M, IsMatching M ∧ InvSet a r M ∧ k ≤ retained M x) :
    ((undetected a F m h b e).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) *
        (Fintype.card (Fin s → Query b) : ℝ) := by
  classical
  let G := F.filter fun r => ¬ CloseOrder a r (2*m)
  let bad := fun (r : V → ℕ) (i : Fin s) (q : Query b) => violation (r ∘ e) i q = true
  have : NeZero (2^b : ℕ) := ⟨by positivity⟩
  have hb : ∀ r ∈ G, (k:ℝ)/(4*((b:ℝ)+1)) ≤
      ∑ i, ((univ.filter (bad r i)).card : ℝ) / Fintype.card (Query b) := by
    intro r hr
    obtain ⟨hr,hfar⟩ := mem_filter.mp hr
    obtain ⟨M,hm,hi,hk⟩ := good r hr hfar
    obtain ⟨P,hc,hp,hl,hu⟩ := sample_transfer x a r e he hx M hm hi
    apply le_trans _ (query_lower hs (r ∘ e) P hp hl hu)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hk.trans hc)) (by positivity)
  have hu := comparison_union G bad h ((k:ℝ)/(4*((b:ℝ)+1))) hb
  apply hu.trans
  have gc : G.card ≤ F.card := card_filter_le _ _
  gcongr
end XYSort

namespace XYSort
open Finset

theorem sample_enum {V : Type} [Fintype V] {d s : ℕ} [NeZero d] (a : V → ℕ)
    (ha : Function.Injective a) (x : V → Fin d) (hx : sampleSize x = s) :
    ∃ e : Fin s → V, StrictMono (a ∘ e) ∧ ∀ v, x v = 0 ↔ ∃ i, e i = v := by
  let S := univ.filter (fun v => x v = 0)
  let R := S.image a
  have hc : R.card = s := (card_image_of_injective S ha).trans hx
  have pre (i : Fin s) : ∃ v ∈ S, a v = R.orderEmbOfFin hc i :=
    mem_image.mp (R.orderEmbOfFin_mem hc i)
  choose e he heq using pre
  refine ⟨e, ?_, ?_⟩
  · intro i j hij
    simp only [Function.comp_apply, heq]
    exact (R.orderEmbOfFin hc).strictMono hij
  · intro v
    constructor
    · intro hv
      have hin : a v ∈ Set.range (R.orderEmbOfFin hc) := by
        rw [range_orderEmbOfFin]
        exact mem_image_of_mem a (mem_filter.mpr ⟨mem_univ v,hv⟩)
      obtain ⟨i, hi⟩ := hin
      exact ⟨i, ha ((heq i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact (mem_filter.mp (he i)).2
end XYSort

namespace XYSort
open Finset

noncomputable def samples (n d : ℕ) [NeZero d] :=
  univ.filter fun x : Cell n → Fin d => sampleSize x = (n^2+1)/d

noncomputable def failedQueries {n s : ℕ} (a : Cell n → ℕ) (m h b : ℕ)
    (e : Fin s → Cell n) :=
  undetected a (allRanks n) m h b e

theorem detects {n s b : ℕ} {a : Cell n → ℕ} {m h : ℕ}
    {e : Fin s → Cell n} {y : Fin s → Query b}
    (good : y ∉ failedQueries a m h b e) (A B : Fin n → ℤ)
    (few : misses (sumRank A B) e y ≤ h) :
    CloseOrder a (sumRank A B) (2*m) := by
  by_contra bad
  exact good ((mem_undetected _ _ _ _ _ _ _).mpr
    ⟨_,sumRank_mem A B,bad,few⟩)

theorem comparison_stage {n d b : ℕ} [NeZero d] (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hs : (n^2+1)/d ≤ 2^b) (a : Cell n → ℕ) (ha : Function.Injective a)
    (m k h : ℕ) :
    let Ω := samples n d
    let s := (n^2+1)/d
    let F := (n^3+1)^(2*n)
    Ω.Nonempty ∧ ∃ E : (Cell n → Fin d) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ B ⊆ Ω,
      (2*d^2)^m * B.card ≤ F * 2^k * (2*d^2 - 1)^m * (n^2+1) * Ω.card ∧
      ∀ x ∈ Ω, x ∉ B →
        ((failedQueries a m h b (E x)).card : ℝ) ≤
        (F:ℝ)*Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) *
          (Fintype.card (Fin s → Query b) : ℝ) := by
  classical
  intro Ω s F
  have hc : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
  have h0 := sample_orders hd a (allRanks n) (fun _ h => (mem_allRanks.mp h).1) m k
  rw [hc] at h0
  obtain ⟨pos,B,sub,prob,good⟩ := h0
  have : Nonempty (Cell n) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have enum (x : Cell n → Fin d) (hx : x ∈ Ω) :=
    sample_enum (s := s) a ha x (mem_filter.mp hx).2
  choose! E he using enum
  have H : (allRanks n).card ≤ F := allRanks_card n
  refine ⟨card_pos.mp pos,E,he,B,sub,prob.trans (by gcongr; exact fun _ h => h),?_⟩
  intro x hx hb
  apply (undetected_bound hs a (allRanks n) m k h x (E x)
    (he x hx).1 (he x hx).2 (good x hx hb)).trans
  gcongr
end XYSort

/- Combining the two probability bounds. -/
namespace XYSort
open Finset


theorem sample_exp_bound {d m F k N b u : ℕ} (hd : 2 ≤ d)
    (hsamp : (2*d^2)^m * b ≤ F * 2^k * (2*d^2 - 1)^m * (N+1) * u) :
    (b : ℝ) ≤ (F : ℝ) * (N+1) * Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) * u := by
  have hh : 1 ≤ 2*d^2 := by
    have : 0 < d := by omega
    exact Nat.succ_le_of_lt (by positivity)
  let a : ℝ := 2*(d:ℝ)^2
  have ha : 1 ≤ a := by unfold a; exact_mod_cast hh
  have hp : 0 < a := by linarith
  have hw : (a-1)^m ≤ Real.exp (-(m:ℝ) / a) * a^m := by
    rw [show -(m:ℝ) / a = (m:ℝ) * (-1/a) by ring, Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    calc
      _ = (-1/a + 1) * a := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le
  have cast := (Nat.cast_le (α := ℝ)).mpr hsamp
  push_cast [Nat.cast_sub hh] at cast
  change a^m * (b:ℝ) ≤ (F:ℝ) * 2^k * (a-1)^m * (N+1) * u at cast
  apply (mul_le_mul_iff_of_pos_left (pow_pos hp m)).mp
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), ← neg_div]
  calc
    _ ≤ _ := cast
    _ ≤ (F:ℝ) * 2^k * (Real.exp (-(m:ℝ) / a) * a^m) * (N+1) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)) (by positivity)
    _ = _ := by unfold a; ring

theorem joint {X Y : Type} [DecidableEq Y] [Fintype Y] [Nonempty Y]
    (Ω B : Finset X) (hΩ : Ω.Nonempty) (hB : B ⊆ Ω)
    (d m F k N : ℕ) (hd : 2 ≤ d)
    (hsamp : (2*d^2)^m * B.card ≤ F * 2^k * (2*d^2 - 1)^m * (N+1) * Ω.card)
    (Bad : X → Finset Y) (h μ : ℝ)
    (hbad : ∀ x ∈ Ω, x ∉ B → ((Bad x).card : ℝ) ≤ (F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) :
    (((Ω ×ˢ univ).filter (fun p : X × Y => p.2 ∈ Bad p.1)).card : ℝ) /
      ((Ω.card : ℝ) * Fintype.card Y) ≤
      (F:ℝ) * (N+1) * Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) +
      F * Real.exp (h-μ/2) := by
  classical
  have hx : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hΩ)
  have hy : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hx hy)).mpr
  have hev : Ω.filter (fun x => x ∈ B) = B := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB h,h⟩⟩
  have hf : ∀ x : X, univ.filter (fun y => y ∈ Bad x) = Bad x := by
    intro x; ext y; simp
  have hb := sample_exp_bound hd hsamp
  calc
    _ = ∑ x ∈ Ω, ((Bad x).card : ℝ) := by
      rw [← sum_boole, sum_product]
      simp_rw [sum_boole, hf]
    _ ≤ ∑ x ∈ Ω, ((if x ∈ B then (Fintype.card Y : ℝ) else 0) +
        (F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) := by
      apply sum_le_sum
      intro x hΩx
      split
      · exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
      · rename_i hn
        rw [zero_add]
        exact hbad x hΩx hn
    _ = (B.card : ℝ) * Fintype.card Y + Ω.card * ((F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) := by
      rw [sum_add_distrib, ← sum_filter, hev, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right hb hy.le
      linarith only [h']

end XYSort

namespace XYSort

theorem failure_bound {n d b m k h : ℕ} (hn : 2 ≤ n) (_hd : 2 ≤ d)
    (h1 : 24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2)
    (h2 : 24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h) :
    (((n^3+1)^(2*n) : ℕ):ℝ)*((n:ℝ)^2+1)*Real.exp ((k:ℝ)*Real.log 2 - (m:ℝ)/(2*(d:ℝ)^2)) +
    (((n^3+1)^(2*n) : ℕ):ℝ)*Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) ≤ 1/(n:ℝ)^9 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hpow : Real.exp (-(24*(n:ℝ)*Real.log n)) = ((n:ℝ)^(24*n))⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    rw [← Real.exp_log (pow_pos hp (24*n)),Real.log_pow]
    simp
  have ha : Real.exp ((k:ℝ)*Real.log 2 - (m:ℝ)/(2*(d:ℝ)^2)) ≤ ((n:ℝ)^(24*n))⁻¹ := by
    rw [← hpow,Real.exp_le_exp]; linarith
  have hb : Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) ≤ ((n:ℝ)^(24*n))⁻¹ := by
    rw [← hpow,Real.exp_le_exp,show ((k:ℝ)/(4*((b:ℝ)+1)))/2 = (k:ℝ)/(8*((b:ℝ)+1)) by field_simp; ring]
    linarith
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  push_cast
  have hsq : (2:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hcu : (n:ℝ)^2 + 2 ≤ (n:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n:ℝ))]
  have hfour : (n:ℝ)^3 + 1 ≤ (n:ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (pow_nonneg hp.le 3)]
  have hle : ((n:ℝ)^3 + 1)^(2*n) * ((n:ℝ)^2+2) * (n:ℝ)^9 ≤ (n:ℝ)^(24*n) := calc
    _ ≤ ((n:ℝ)^4)^(2*n) * (n:ℝ)^3 * (n:ℝ)^9 :=
       mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hfour _) hcu
         (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
  field_simp
  linarith only [hle]

end XYSort

namespace XYSort
open Finset

theorem order_guarantee {n d b m k h : ℕ} [NeZero d] (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hs : (n^2+1)/d ≤ 2^b) (a : Cell n → ℕ) (ha : Function.Injective a)
    (h1 : 24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2)
    (h2 : 24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h) :
    let Ω := samples n d
    let s := (n^2+1)/d
    Ω.Nonempty ∧ ∃ E : (Cell n → Fin d) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin d) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        misses (sumRank A B) (E x) y ≤ h → CloseOrder a (sumRank A B) (2*m) := by
  intro Ω s
  obtain ⟨pos,E,enum,B,sub,prob,hb⟩ := comparison_stage hn hd hs a ha m k h
  let Bad := fun x => failedQueries a m h b (E x)
  have : NeZero (2^b : ℕ) := ⟨by positivity⟩
  have lim := joint Ω B pos sub d m ((n^3+1)^(2*n)) k (n^2) hd prob Bad h
    ((k:ℝ)/(4*((b:ℝ)+1))) hb
  rw [Nat.cast_pow (α := ℝ) n 2] at lim
  refine ⟨pos,E,enum,_,lim.trans (failure_bound hn hd h1 h2),?_⟩
  intro x hx y hy A C
  apply detects
  intro hit
  exact hy (mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,hit⟩)
end XYSort

/- Polynomial slack and the choice of parameters. -/
namespace XYSort
open Filter

def ell (n : ℕ) := Nat.clog 2 (2*n)
def Lpar (n : ℕ) := (ell n)^2

theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

theorem room {n h b p : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    (he : 1 ≤ ell n) (hb : b ≤ 2*ell n)
    (large : (10000 * (ell n)^38)^p ≤ n)
    (few : h^p * n ≤ (n^2)^p) :
    2 * (4 * (8 * (b+1) * (24*n*ell n+h)) * (Lpar n ^ 4)^2) ≤ n^2 / (Lpar n)^10 := by
  have ep : 0 < ell n := he
  have np : 0 < n := by omega
  have H : 10000 * (ell n)^38 ≤ n :=
    (show 10000 * (ell n)^38 ≤ (10000 * (ell n)^38)^p by
      simpa using Nat.pow_le_pow_right (show 0 < 10000 * (ell n)^38 by positivity) hp).trans large
  have hh : h * (10000 * (ell n)^38) ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ large).trans few
  have hsmall : h * (10000 * (ell n)^37) ≤ n^2 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ep (by decide)))) hh
  have hn2 := Nat.mul_le_mul_left n H
  apply (Nat.le_div_iff_mul_le (by unfold Lpar; positivity)).mpr
  have h3 : b+1 ≤ 3*ell n := by omega
  unfold Lpar
  calc
    _ ≤ 2 * (4 * (8 * (3*ell n) * (24*n*ell n+h)) * (((ell n)^2) ^ 4)^2) * ((ell n)^2)^10 := by
      gcongr
    _ = 4608*n*(ell n)^38 + 192*h*(ell n)^37 := by ring
    _ ≤ _ := by nlinarith only [hn2,hsmall,Nat.zero_le (n*(ell n)^38),Nat.zero_le (h*(ell n)^37)]
end XYSort

namespace XYSort
open Finset Filter

def sampleDenom (n : ℕ) := Lpar n ^ 4
def sampleLength (n : ℕ) := (n^2+1)/sampleDenom n
def scales (n : ℕ) := Nat.clog 2 (sampleLength n)

theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

theorem enough_tests (n d b h : ℕ) (hd : 2 ≤ d) (hl : Real.log n ≤ (ell n : ℝ)) :
    let k := 8 * (b+1) * (24*n*ell n+h)
    let m : ℕ := 4*k*d^2
    24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2 ∧
    24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h := by
  intro k m
  have H := mul_le_mul_of_nonneg_left hl (show 0 ≤ 24*(n:ℝ) by positivity)
  have dp : 0 < d := by omega
  constructor
  · have hk : 24*n*ell n ≤ k := by
      exact le_trans (Nat.le_add_right _ h) (Nat.le_mul_of_pos_left _ (by positivity))
    have hr : 24*(n:ℝ)*ell n ≤ (k:ℝ) := by exact_mod_cast hk
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hm : (m:ℝ)/(2*(d:ℝ)^2) = 2*k := by unfold m; push_cast; field_simp; ring
    rw [hm]
    linarith only [H,hr,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) h2]
  · have hk : (k:ℝ)/(8*((b:ℝ)+1)) = 24*n*(ell n:ℝ) + h := by
      unfold k
      push_cast
      field_simp
    rw [hk]
    linarith

/-- Claim 3.2, with any fixed inverse-polynomial saving in the number of
violated comparisons. Taking p = 2000 covers the stated choice of δ. -/
theorem claim32 (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ (a : Cell n → ℕ), Function.Injective a →
      ∀ h : ℕ, h^p * n ≤ (n^2)^p →
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        misses (sumRank A B) (E x) y ≤ h →
          CloseOrder a (sumRank A B) (n^2 / (Lpar n)^10) := by
  filter_upwards [eventually_ge_atTop 2, eventually_polylog (10000^p) (38*p)
    (by positivity)] with n hn hlarge
  obtain ⟨he,hd,hb,hl⟩ := parameter_bounds hn
  have hnz : NeZero (sampleDenom n) := ⟨by omega⟩
  refine ⟨hnz,?_⟩
  intro Ω s b
  constructor
  · have hc : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
    have h0 := (sample (V := Cell n) hd 0 0 ∅ (by simp)).1
    rw [hc] at h0
    exact card_pos.mp h0
  intro a ha h few
  have large : (10000*(ell n)^38)^p ≤ n := by rw [mul_pow, ← pow_mul]; exact hlarge
  have hroom := room hp hn (show 1 ≤ ell n by omega) hb large few
  obtain ⟨h1,h2⟩ := enough_tests n (sampleDenom n) b h hd hl
  have hs : (n^2+1)/sampleDenom n ≤ 2^b := Nat.le_pow_clog (by decide) _
  obtain ⟨_,E,enum,bad,prob,good⟩ := order_guarantee hn hd hs a ha h1 h2
  refine ⟨E,enum,bad,prob,?_⟩
  intro x hx y hy A B hit
  obtain ⟨D,size,ok⟩ := good x hx y hy A B hit
  exact ⟨D,size.trans hroom,ok⟩
end XYSort

/- The true order, including ties. -/
namespace XYSort
open Finset Filter
variable {n : ℕ}

noncomputable def key (X Y : Fin n → ℝ) (p : Cell n) : ℝ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (X p.1 + Y p.2, toLex p)

noncomputable def trueRank (X Y : Fin n → ℝ) (p : Cell n) : ℕ :=
  (univ.filter (fun q => key X Y q < key X Y p)).card

theorem trueRank_order (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ key X Y p < key X Y q := by
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,lt_of_lt_of_le (mem_filter.mp hi).2 he⟩))
  · intro h
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i,lt_trans (mem_filter.mp hi).2 h⟩,?_⟩
    intro hsub
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ p,h⟩))).2

theorem trueRank_inj (X Y : Fin n → ℝ) : Function.Injective (trueRank X Y) := by
  intro p q eq
  have he : key X Y p = key X Y q := by
    rcases lt_trichotomy (key X Y p) (key X Y q) with h|h|h
    · exact ((trueRank_order X Y p q).mpr h).ne eq |>.elim
    · exact h
    · exact ((trueRank_order X Y q p).mpr h).ne eq.symm |>.elim
  exact toLex.injective (congrArg Prod.snd (toLex.injective he))

theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

/-- For p=2000 the miss condition is the note's N/sqrt(H) threshold.
All comparisons use the same tape for all choices of the integer lists. -/
theorem real_order_guarantee (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        (misses (sumRank A B) (E x) y)^p * n ≤ (n^2)^p →
          CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) := by
  filter_upwards [claim32 p hp, eventually_ge_atTop 2] with n H hn
  obtain ⟨inst,pos,guarantee⟩ := H
  refine ⟨inst,pos,?_⟩
  intro X Y
  let P := fun h : ℕ => h^p * n ≤ (n^2)^p
  let h := Nat.findGreatest P (n^2)
  have hspec : P h := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P,zero_pow hp.ne'])
  obtain ⟨E,enum,bad,prob,good⟩ := guarantee _ (trueRank_inj X Y) h hspec
  refine ⟨E,enum,bad,prob,?_⟩
  intro x hx y hy A B few
  apply good x hx y hy A B
  refine Nat.le_findGreatest (P := P) (m := misses (sumRank A B) (E x) y) ?_ few
  exact (Nat.pow_le_pow_iff_left hp.ne').mp
    ((Nat.le_mul_of_pos_right _ (show 0 < n by omega)).trans few)
end XYSort

namespace XYSort
open Finset

/-- Project a finite uniform experiment to outcomes with equal-size fibers.
An outcome is discarded only if all its representatives are exceptional. -/
private theorem project_event {U V : Type} [DecidableEq V]
    (Ω : Finset U) (T : Finset V) (pick : U → V) (bad : Finset U)
    (pos : Ω.Nonempty) (maps : ∀ u ∈ Ω, pick u ∈ T)
    (equal : ∀ v ∈ T, ∀ w ∈ T,
      (Ω.filter fun u => pick u = v).card = (Ω.filter fun u => pick u = w).card) :
    ∃ E ⊆ T, (E.card : ℝ) / T.card ≤ (bad.card : ℝ) / Ω.card ∧
      ∀ v ∈ T, v ∉ E → ∃ u ∈ Ω, pick u = v ∧ u ∉ bad := by
  classical
  obtain ⟨u,hu⟩ := pos
  have hv := maps u hu
  let m := (Ω.filter fun a => pick a = pick u).card
  let E := T.filter fun v => ∀ a ∈ Ω, pick a = v → a ∈ bad
  have sub : E ⊆ T := filter_subset _ _
  have cover : Ω.card = T.card * m := by
    rw [card_eq_sum_card_fiberwise (f := pick) (t := T) maps]
    exact (sum_congr rfl (fun v h => equal v h _ hv)).trans (by simp [m])
  have count : E.card * m ≤ bad.card := by
    have eq : (Ω.filter fun a => pick a ∈ E).card = E.card * m := by
      rw [← sum_card_fiberwise_eq_card_filter]
      exact (sum_congr rfl (fun v h => equal v (sub h) _ hv)).trans (by simp [m])
    rw [← eq]
    apply card_le_card
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact (mem_filter.mp h).2 _ ha rfl
  refine ⟨E,sub,?_,?_⟩
  · have h₁ : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hv⟩)
    have h₂ : (0:ℝ) < Ω.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hu⟩)
    rw [div_le_div_iff₀ h₁ h₂,cover]
    exact_mod_cast (show E.card * (T.card*m) ≤ bad.card*T.card from
      (mul_left_comm _ _ _).trans_le ((Nat.mul_le_mul_left _ count).trans_eq (mul_comm _ _)))
  · intro v hv h
    by_contra! h'
    exact h (mem_filter.mpr ⟨hv,h'⟩)

/-- A fixed-size subset is represented by the zero positions of a labeling.
The remaining label choices do not bias the subset or the independent draws. -/
private def zeroSet {V : Type} [Fintype V] {d : ℕ} [NeZero d] (x : V → Fin d) :=
  univ.filter fun v => x v = 0

private theorem project_sample {V Y : Type} [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {d : ℕ} [NeZero d] (s : ℕ)
    (bad : Finset ((V → Fin d) × Y))
    (pos : (univ.filter fun x : V → Fin d => sampleSize x = s).Nonempty) :
    let Ω := univ.filter fun x : V → Fin d => sampleSize x = s
    let T := (univ : Finset V).powersetCard s
    ∃ E ⊆ T ×ˢ (univ : Finset Y),
      (E.card : ℝ) / (T ×ˢ (univ : Finset Y)).card ≤
        (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card Y) ∧
      ∀ S ∈ T, ∀ y, (S,y) ∉ E → ∃ x ∈ Ω, zeroSet x = S ∧ (x,y) ∉ bad := by
  intro Ω T
  let pick := fun p : (V → Fin d) × Y => (zeroSet p.1,p.2)
  have maps (u) (hu : u ∈ Ω ×ˢ (univ : Finset Y)) : pick u ∈ T ×ˢ univ :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp (mem_product.mp hu).1).2⟩,
      mem_univ _⟩
  have fibers : ∀ v ∈ T ×ˢ univ, ∀ w ∈ T ×ˢ univ,
      ((Ω ×ˢ univ).filter fun u => pick u = v).card =
      ((Ω ×ˢ univ).filter fun u => pick u = w).card := by
    rintro ⟨S,y⟩ v ⟨R,z⟩ w
    have eq := ((mem_powersetCard.mp (mem_product.mp v).1).2).trans
      ((mem_powersetCard.mp (mem_product.mp w).1).2).symm
    obtain ⟨e,rfl⟩ := Equiv.Perm.exists_map_finset_eq S R eq
    apply card_equiv (Equiv.prodCongr (e.arrowCongr (Equiv.refl (Fin d))) (Equiv.swap y z))
    rintro ⟨x,u⟩
    have eq : zeroSet (x ∘ e.symm) = (zeroSet x).map e.toEmbedding := by
      ext i
      rw [mem_map_equiv]
      simp [zeroSet]
    have mem : (x ∘ e.symm) ∈ Ω ↔ x ∈ Ω := by
      simp only [Ω,mem_filter,mem_univ,true_and]
      change (zeroSet (x ∘ e.symm)).card = s ↔ (zeroSet x).card = s
      rw [eq,card_map]
    have same : Equiv.swap y z u = z ↔ u = y := by
      rw [← Equiv.eq_symm_apply]
      simp
    change (x,u) ∈ _ ↔ (x ∘ e.symm, Equiv.swap y z u) ∈ _
    simp only [mem_filter,mem_product,mem_univ,and_true,pick,Prod.mk.injEq,mem,eq,map_inj,same]
  obtain ⟨E,hE,prob,good⟩ := project_event (Ω ×ˢ univ) (T ×ˢ univ) pick bad
    (pos.product univ_nonempty) maps fibers
  rw [card_product (s := Ω),card_univ,Nat.cast_mul] at prob
  refine ⟨E,hE,prob,?_⟩
  intro S hS y h
  obtain ⟨⟨x,u⟩,hx,he,out⟩ := good _ (mem_product.mpr ⟨hS,mem_univ _⟩) h
  obtain ⟨eq,rfl⟩ := Prod.mk.inj he
  exact ⟨x,(mem_product.mp hx).1,eq,out⟩

private theorem count_wrong {n s b : ℕ} (r : Cell n → ℕ)
    (key : Cell n → ℤ ×ₗ (Fin n ×ₗ Fin n)) (h : ∀ u v, r u < r v ↔ key u < key v)
    (e : Fin s → Cell n) (draw : Fin s → Query b) :
    misses r e draw = (univ.filter fun i : Fin s =>
      let j := i.val + (draw i).2.val % (2^(draw i).1.val) + 1
      if hj : j < s then decide (key (e ⟨j,hj⟩) < key (e i)) else false).card := by
  unfold misses
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,violation,Function.comp_apply,destination]
  by_cases hi : i.val + (draw i).2.val % (2^(draw i).1.val) + 1 < s <;> simp [h,hi]

end XYSort

open XYSort Finset Filter

theorem solution (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      let L := (Nat.clog 2 (2*n))^2
      let s := (n^2+1)/L^4
      let b := Nat.clog 2 s
      let samples := (univ : Finset (Cell n)).powersetCard s
      let draws := (univ : Finset (Fin s → Fin (b+1) × Fin (2^b)))
      samples.Nonempty ∧ ∀ X Y : Fin n → ℝ,
        let realKey := fun u : Cell n => toLex (X u.1 + Y u.2, toLex u)
        ∃ E : Finset (Cell n) → Fin s → Cell n,
          (∀ S ∈ samples, StrictMono (realKey ∘ E S) ∧ ∀ v, v ∈ S ↔ ∃ i, E S i = v) ∧
          ∃ bad ⊆ samples ×ˢ draws,
            (bad.card : ℝ) / (samples ×ˢ draws).card ≤ 1/(n:ℝ)^9 ∧
            ∀ S ∈ samples, ∀ draw, (S,draw) ∉ bad → ∀ A B : Fin n → ℤ,
              let intKey := fun u : Cell n => toLex (A u.1 + B u.2, toLex u)
              let wrong := univ.filter fun i : Fin s =>
                let j := i.val + (draw i).2.val % (2^(draw i).1.val) + 1
                if hj : j < s then decide (intKey (E S ⟨j,hj⟩) < intKey (E S i)) else false
              wrong.card^p * n ≤ (n^2)^p →
                ∃ D : Finset (Cell n), D.card ≤ n^2/L^10 ∧
                  ∀ u ∉ D, ∀ v ∉ D, (realKey u < realKey v ↔ intKey u < intKey v) := by
  filter_upwards [real_order_guarantee p hp, eventually_ge_atTop 2] with n order hn
  obtain ⟨inst,pos,all⟩ := order
  intro L s b sets draws
  let label := fun (S : Finset (Cell n)) (u : Cell n) =>
    if u ∈ S then (0 : Fin (sampleDenom n)) else ⟨1,(parameter_bounds hn).2.1⟩
  have picked (S : Finset (Cell n)) (u : Cell n) : label S u = 0 ↔ u ∈ S := by
    by_cases h : u ∈ S
    · simp [label,h]
    · simp [label,h,Fin.ext_iff]
  have belongs (S : Finset (Cell n)) (hS : S ∈ sets) :
      label S ∈ samples n (sampleDenom n) := by
    have eq : zeroSet (label S) = S := by ext; simp [zeroSet,picked]
    apply mem_filter.mpr
    exact ⟨mem_univ _,(congrArg Finset.card eq).trans (mem_powersetCard.mp hS).2⟩
  constructor
  · obtain ⟨x,hx⟩ := pos
    exact ⟨zeroSet x,mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩⟩
  intro X Y realKey
  obtain ⟨enum,sorted,bad,prob,good⟩ := all X Y
  let E := fun S => enum (label S)
  have sortedSet (S : Finset (Cell n)) (hS : S ∈ sets) :
      StrictMono (trueRank X Y ∘ E S) ∧ ∀ v, v ∈ S ↔ ∃ i, E S i = v := by
    obtain ⟨mono,full⟩ := sorted _ (belongs S hS)
    exact ⟨mono,fun v => (picked S v).symm.trans (full v)⟩
  refine ⟨E,?_,?_⟩
  · intro S hS
    obtain ⟨mono,full⟩ := sortedSet S hS
    exact ⟨fun _ _ lt => (trueRank_order X Y _ _).mp (mono lt),full⟩
  obtain ⟨B,hB,bound,ok⟩ := project_sample s bad pos
  refine ⟨B,hB,bound.trans prob,?_⟩
  intro S hS draw out A C intKey wrong few
  obtain ⟨x,hx,hzero,clean⟩ := ok S hS draw out
  have same : enum x = E S := by
    obtain ⟨m₁,e₁⟩ := sorted x hx
    obtain ⟨m₂,e₂⟩ := sortedSet S hS
    have h : trueRank X Y ∘ enum x = trueRank X Y ∘ E S := by
      apply (m₁.range_inj m₂).mp
      rw [Set.range_comp,Set.range_comp]
      have eq : Set.range (enum x) = Set.range (E S) := by
        ext v
        change (∃ i, enum x i = v) ↔ ∃ i, E S i = v
        rw [← e₁,← e₂,← hzero]
        simp [zeroSet]
      rw [eq]
    exact funext fun i => trueRank_inj X Y (congrFun h i)
  have model (u v : Cell n) : sumRank A C u < sumRank A C v ↔ intKey u < intKey v := by
    simp only [intKey,Prod.Lex.toLex_lt_toLex,sumRank_lt_iff,XYSort.val]
  have count : misses (sumRank A C) (enum x) draw = wrong.card := by
    rw [same]
    exact count_wrong _ intKey model _ _
  have bound' : misses (sumRank A C) (enum x) draw ^ p * n ≤ (n^2)^p := by
    rw [count]
    exact few
  obtain ⟨D,size,agree⟩ := good x hx draw clean A C bound'
  refine ⟨D,size,?_⟩
  intro u hu v hv
  rw [← model]
  change key X Y u < key X Y v ↔ _
  rw [← trueRank_order]
  refine ⟨agree u hu v hv,fun h => ?_⟩
  rcases lt_trichotomy (trueRank X Y u) (trueRank X Y v) with lt|eq|gt
  · exact lt
  · exact (h.ne (congrArg (sumRank A C) (trueRank_inj X Y eq))).elim
  · exact (h.asymm (agree v hv u hu gt)).elim
