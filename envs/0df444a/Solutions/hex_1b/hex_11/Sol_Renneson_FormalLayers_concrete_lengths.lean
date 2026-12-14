-- Prove2me | solution 1 for Renneson.FormalLayers.concrete_lengths
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:31:32.965233+00:00
-- url     : https://prove2.me/submissions/5539fb12-a014-425e-8257-33ca7c099c71

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]

omit [DecidableEq G] in
lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

omit [DecidableEq G] in
lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb

end
end FormalCuts
end

section -- FormalCuts.Edges
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)

/-- At a missing edge at least one opposite letter is unused. -/
lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A\S) a)) : edge A S b a := by
  obtain ⟨v,hvA,ev⟩ := ua
  obtain ⟨w,hwA,ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a,1) + (b,1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev,ew,
      stamp,stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a,1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra h
    have hc : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨h,hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hc ev
  exact mem_filter.mpr ⟨ha', ⟨v,hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩

end
end FormalCuts
end

section -- FormalCuts.Exchange
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

omit [DecidableEq G] in
lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl

lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl

lemma cancel_masks (h : dblStamp b U = dblStamp a V) :
    dblStamp b (U\V) = dblStamp a (V\U) := by
  have hu := val_complement (A:=U) (S:=U∩V) inter_subset_left
  have hv := val_complement (A:=V) (S:=U∩V) inter_subset_right
  rw [sdiff_inter_self_left] at hu
  rw [sdiff_inter_self_right] at hv
  apply add_right_cancel (b:=wordVal (U∩V).val)
  unfold dblStamp
  rw [add_right_comm, hu, add_right_comm _ (a+a,2), hv]
  exact h

end
end FormalCuts
end

section -- FormalLayers.Profile
namespace FormalLayers

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem pairs_eq (n : ℕ) : pairs n = n.choose 2 :=
  (Nat.choose_two_right n).symm

end FormalLayers
end

section -- FormalLayers.Indices
namespace FormalLayers
open Finset
variable {n s k t r : ℕ}

lemma ranks_iff :
    (t,r) ∈ (ranks n).toFinset ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [List.mem_toFinset,ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map,Prod.mk.injEq,List.mem_range'_1]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    omega
  · rintro ⟨ht,hr,k⟩
    exact ⟨t,by omega,r,by omega,rfl,rfl⟩

lemma low_ge (n : ℕ) : 2 ≤ low n := le_max_left ..

lemma indices_le (hn : 6 ≤ n) :
    low n < high n ∧ high n ≤ n - low n + 1 ∧ n-low n+1 < n := by
  unfold low high
  split_ifs <;> omega

lemma length_iff : s ∈ lengthSet n ↔ low n ≤ s ∧ s ≤ high n := by
  simp only [lengthSet,lengths,List.mem_toFinset,List.mem_range'_1]
  omega

lemma cut_iff : k ∈ cutSet n ↔ low n ≤ k ∧ k ≤ n-low n := by
  simp only [cutSet,cuts,List.mem_toFinset,List.mem_range'_1]
  have h := low_ge n
  omega

lemma xSet_iff : k ∈ xSet n s ↔ 1 ≤ k ∧ k ≤ n-s+1 := by
  simp only [xSet,List.mem_toFinset,List.mem_range'_1]
  omega

lemma length_bounds (hn : 6 ≤ n) (hs : s ∈ lengthSet n) : 2 ≤ s ∧ s ≤ n := by
  rw [length_iff] at hs
  have hh := indices_le hn
  have hl := low_ge n
  omega

lemma cut_bounds (hn : 6 ≤ n) (hk : k ∈ cutSet n) : 2 ≤ k ∧ k ≤ n-2 := by
  rw [cut_iff] at hk
  have hl := low_ge n
  omega

end FormalLayers
end

section -- FormalLayers.Family
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

omit [DecidableEq G] in
lemma mem_full {i : Finset G × Finset G} :
    i ∈ full A b a ↔ FullRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩

omit [DecidableEq G] in
lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

omit [DecidableEq G] in
lemma FullRow.symm (h : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨h.neg,h.pos,h.disj.symm,h.equal.symm⟩

omit [DecidableEq G] in
lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl

/-- A plain pivot is absent from every mask at that sum. -/
lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout,U.nodup⟩)).mpr ?_
    exact fun x hx => (FormalCuts.Supported.of_sub hu).cons hb x hx
  have sup := (((FormalCuts.Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha)
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b,1))
    rw [← val_cons_word,wordVal_double,he,← val_cons_word,← wordVal_double]
    rw [Multiset.cons_swap b a,Multiset.cons_swap b a,erase_val,Multiset.cons_erase hin]
  have h := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at h
  exact (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..)

lemma FullRow.out_b (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := by
  intro hin
  exact avoids_plain hv hb ha h.pos h.neg (fun k => disjoint_left.mp h.disj k hin) h.equal hin

lemma FullRow.out_a (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := h.symm.out_b hv ha hb

omit [DecidableEq G] in
lemma FullRow.positive (h : FullRow A b a P Q) (hd : Doubling A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) : 0 < P.card := by
  by_contra! hzero
  have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
  have hq := card_eq_zero.mp (h.balanced.symm.trans (Nat.eq_zero_of_le_zero hzero))
  exact hne (hd a ha b hb (by simpa [hp,hq] using h.eq.symm))

omit [AddCommGroup G] in
lemma rowType_le (b a : G) (P Q : Finset G) : rowType b a P Q ≤ 2 := by
  unfold rowType
  split_ifs <;> omega

omit [AddCommGroup G] in
lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P
  · simp [hb]
  · simp [hb]

lemma FullRow.pinned (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.out_b hv hb ha],h.out_a hv hb ha,h.disj⟩

lemma FullRow.size (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := h.balanced
  unfold rowType
  omega

end
end FormalLayers
end

section -- FormalLayers.Data
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

def used (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => Used A a (z,s)

variable [Fintype G]

omit [Fintype G] in
lemma ordinary_iff : z ∈ ordinary A s ↔ ∃ U ⊆ A, U.card = s ∧ U.val.sum = z := by
  simp only [ordinary,mem_image,mem_powersetCard]
  exact ⟨fun ⟨u,⟨h,k⟩,e⟩ => ⟨u,h,k,e⟩,fun ⟨u,h,k,e⟩ => ⟨u,⟨h,k⟩,e⟩⟩

omit [Fintype G] [DecidableEq G] in
lemma wordVal_subset (hs : S.card = s) (hz : S.val.sum = z) : wordVal S.val = (z,s) :=
  Prod.ext hz hs

omit [Fintype G] in
lemma ordinary_card (hv : UniqueSums A) (s : ℕ) :
    (ordinary A s).card = A.card.choose s := by
  unfold ordinary
  rw [card_image_of_injOn,card_powersetCard]
  intro U hu V hv' he
  obtain ⟨hU,hUc⟩ := mem_powersetCard.mp hu
  obtain ⟨hV,hVc⟩ := mem_powersetCard.mp hv'
  exact same_subset hv hU hV (Prod.ext he (hUc.trans hVc.symm))

omit [DecidableEq G] in
lemma sums_iff : z ∈ sums A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s) := by
  simp [sums]

lemma ordinary_subset (A : Finset G) (s : ℕ) : ordinary A s ⊆ sums A s := by
  intro z hz
  obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp hz
  exact sums_iff.mpr ⟨U.val, FormalCuts.Supported.of_sub hu, wordVal_subset hc e⟩

theorem repeated_iff (hv : UniqueSums A) :
    z ∈ repeated A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ ¬w.Nodup ∧ wordVal w = (z,s) := by
  constructor
  · intro hz
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,he⟩ := sums_iff.mp hz
    refine ⟨w,hw,fun h => ho ?_,he⟩
    exact ordinary_iff.mpr ⟨⟨w,h⟩,fun {_} hx => hw _ hx,
      congrArg Prod.snd he,congrArg Prod.fst he⟩
  · rintro ⟨w,hw,hd,he⟩
    refine mem_sdiff.mpr ⟨sums_iff.mpr ⟨w,hw,he⟩,fun ho => hd ?_⟩
    obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp ho
    have eq := hv (val_le_iff.mpr hu) hw ((wordVal_subset hc e).trans he.symm)
    exact eq ▸ U.nodup

theorem layer_card (hv : UniqueSums A) (s : ℕ) :
    (sums A s).card = A.card.choose s + (repeated A s).card := by
  rw [← ordinary_card hv s,add_comm]
  exact (card_sdiff_add_card_eq_card (ordinary_subset A s)).symm

lemma repeated_disjoint (hv : UniqueSums A) (hs : s ≤ A.card) :
    Disjoint (repeated A s) ((sums A (A.card-s)).image (A.val.sum - ·)) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨v,hvA,hd,hv'⟩ := (repeated_iff hv).mp hz
  obtain ⟨y,hy,hyz⟩ := mem_image.mp hw
  obtain ⟨w,hwA,hw'⟩ := sums_iff.mp hy
  have eq : wordVal A.val = wordVal (v+w) := by
    rw [val_add_word,hv',hw',← hyz]
    exact Prod.ext (sub_add_cancel _ _).symm (Nat.add_sub_of_le hs).symm
  have hh := hv le_rfl (hvA.add hwA) eq
  exact hd (Multiset.nodup_of_le (hh.symm ▸ Multiset.le_add_right v w) A.nodup)

/-- L1 in integer form. -/
theorem opposite_card (hv : UniqueSums A) (hs : s ≤ A.card) :
    (repeated A s).card + (repeated A (A.card-s)).card + A.card.choose s ≤ Fintype.card G := by
  have hh := card_le_univ
    (repeated A s ∪ (sums A (A.card-s)).image (A.val.sum - ·))
  have hi : Function.Injective (fun y => A.val.sum - y) := fun _ _ he => sub_right_injective he
  rw [card_union_of_disjoint (repeated_disjoint hv hs),card_image_of_injective _ hi,
    layer_card hv, Nat.choose_symm hs] at hh
  omega

theorem middle_card (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*(repeated A s).card + A.card.choose s + 1 < 2^A.card := by
  have h := (opposite_card hv (show s ≤ A.card by omega)).trans_lt hm
  rw [show A.card-s = s by omega] at h
  obtain ⟨k,hk⟩ : 2 ∣ A.card.choose s := by
    rw [← hs]
    exact Nat.two_dvd_centralBinom_of_one_le hpos
  have he : 2 ∣ (2:ℕ)^A.card := dvd_pow_self 2 (by omega)
  obtain ⟨t,ht⟩ := he
  omega

end
end FormalLayers
end

section -- FormalLayers.Pivots
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

def labels (A : Finset G) (s : ℕ) (z : G) := plain A s z ∪ triple A s z

omit [DecidableEq G] in
lemma card_mask (he : dblStamp b U = (z,s)) : U.card + 2 = s :=
  congrArg Prod.snd he

omit [DecidableEq G] in
lemma unique_mask (hv : UniqueSums A) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = dblStamp b V) : U = V :=
  same_subset hv hu hv' (add_right_cancel he)

omit [DecidableEq G] in
lemma unique_label (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (he : dblStamp b U = dblStamp a U) : b = a :=
  hd b hb a ha (congrArg Prod.fst (add_left_cancel he))

lemma plain_iff : b ∈ plain A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∉ U ∧ dblStamp b U = (z,s) := by
  constructor
  · intro hb
    obtain ⟨hb,S,hs,hb',e⟩ := mem_filter.mp hb
    exact ⟨hb,S.erase b,(erase_subset ..).trans hs,notMem_erase b S,
      (stamp_to_dblStamp hb').symm.trans e⟩
  · rintro ⟨hb,U,hu,hb',e⟩
    refine mem_filter.mpr ⟨hb,insert b U,insert_subset hb hu,mem_insert_self ..,?_⟩
    rwa [stamp_to_dblStamp (mem_insert_self ..),erase_insert hb']

lemma triple_iff : b ∈ triple A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∈ U ∧ dblStamp b U = (z,s) := mem_filter

lemma labels_iff : b ∈ labels A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ dblStamp b U = (z,s) := by
  rw [labels,mem_union,plain_iff,triple_iff]
  constructor
  · rintro (⟨hb,U,hu,_,e⟩ | ⟨hb,U,hu,_,e⟩) <;> exact ⟨hb,U,hu,e⟩
  · rintro ⟨hb,U,hu,e⟩
    by_cases h : b ∈ U
    · exact .inr ⟨hb,U,hu,h,e⟩
    · exact .inl ⟨hb,U,hu,h,e⟩

lemma triple_mask_iff (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : b ∈ triple A s z ↔ b ∈ U := by
  constructor
  · intro hx
    obtain ⟨_,V,hv',hb',e⟩ := triple_iff.mp hx
    exact unique_mask hv hv' hu (e.trans he.symm) ▸ hb'
  · exact fun h => triple_iff.mpr ⟨hb,U,hu,h,he⟩

lemma labels_disjoint (hv : UniqueSums A) (s : ℕ) (z : G) :
    Disjoint (plain A s z) (triple A s z) := by
  refine disjoint_left.mpr fun b hp ht => ?_
  obtain ⟨hb,U,hu,hout,e⟩ := plain_iff.mp hp
  exact hout ((triple_mask_iff hv hb hu e).mp ht)

lemma labels_subset (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ A :=
  fun _ hb => (labels_iff.mp hb).1

lemma labels_card (hv : UniqueSums A) (s : ℕ) (z : G) :
    (labels A s z).card = (plain A s z).card + (triple A s z).card :=
  card_union_of_disjoint (labels_disjoint hv s z)

lemma labels_bound (hv : UniqueSums A) (s : ℕ) (z : G) :
    (plain A s z).card + (triple A s z).card ≤ A.card := by
  rw [← labels_card hv]
  exact card_le_card (labels_subset ..)

lemma plain_disjoint_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : Disjoint (plain A s z) U := by
  refine disjoint_left.mpr fun a ha => ?_
  obtain ⟨ha,V,hv',hout,e⟩ := plain_iff.mp ha
  exact avoids_plain hv ha hb hv' hu hout (e.trans he.symm)

lemma mask_used (hb : b ∈ A) (hu : U ⊆ A) (he : dblStamp b U = (z,s)) :
    U ⊆ used A s z := by
  intro a ha
  refine mem_filter.mpr ⟨hu ha,?_⟩
  rw [← he, ← wordVal_double]
  exact used_of_mem (((FormalCuts.Supported.of_sub hu).cons hb).cons hb) (by simp [ha])

lemma labels_used (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ used A s z := by
  intro b hb
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  exact mem_filter.mpr ⟨hb,b ::ₘ U.val,(FormalCuts.Supported.of_sub hu).cons hb,
    (wordVal_double b U).trans e⟩

omit [DecidableEq G] in
lemma used_unused (A : Finset G) (s : ℕ) (z : G) :
    (used A s z).card + (unused A s z).card = A.card :=
  card_filter_add_card_filter_not ..

omit [DecidableEq G] in
lemma distinct_masks (hd : Doubling A)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (he : dblStamp a U = dblStamp b V) : U ≠ V := by
  rintro rfl
  exact hne (unique_label hd ha hb he)

lemma small_pivots (hd : Doubling A) (z : G)
    (h : (labels A 2 z).Nonempty) :
    (plain A 2 z).card = 1 ∧ (triple A 2 z).card = 0 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  have hU := card_mask e
  have eU : U = ∅ := card_eq_zero.mp (by omega)
  have he : plain A 2 z = {b} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro ha
      obtain ⟨ha,V,_,_,e'⟩ := plain_iff.mp ha
      have hV := card_mask e'
      have eV : V = ∅ := card_eq_zero.mp (by omega)
      rw [eV,← eU] at e'
      exact unique_label hd ha hb (e'.trans e.symm)
    · rintro rfl
      exact plain_iff.mpr ⟨hb,U,hu,by simp [eU],e⟩
  refine ⟨by rw [he,card_singleton], card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,V,_,ha,e'⟩ := triple_iff.mp ha
  have hV := card_mask e'
  exact (Nat.not_lt_of_ge (show V.card ≤ 0 by omega)) (card_pos.mpr ⟨a,ha⟩)

lemma many_used (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (h : (labels A s z).Nonempty) :
    (plain A s z).card + (s-2) + (if 2 ≤ (labels A s z).card then 1 else 0)
      ≤ (used A s z).card := by
  have hpu : plain A s z ⊆ used A s z := subset_union_left.trans (labels_used ..)
  split
  · rename_i htwo
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp htwo
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    obtain ⟨hb,V,hv',f⟩ := labels_iff.mp hb
    have neq := distinct_masks hd ha hb hne (e.trans f.symm)
    have hU := card_mask e
    have hV := card_mask f
    have hlt : U.card < (U ∪ V).card := by
      by_contra! hle
      have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=U) (s₂:=V)) hle
      have eq' := eq_of_subset_of_card_le (subset_union_right (s₁:=U) (s₂:=V))
        (show (U ∪ V).card ≤ V.card by omega)
      exact neq (eq.trans eq'.symm)
    have hh := card_le_card (union_subset hpu (union_subset (mask_used ha hu e) (mask_used hb hv' f)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨plain_disjoint_mask hv ha hu e,plain_disjoint_mask hv hb hv' f⟩)] at hh
    omega
  · obtain ⟨a,ha⟩ := h
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    have hh := card_le_card (union_subset hpu (mask_used ha hu e))
    rw [card_union_of_disjoint (plain_disjoint_mask hv ha hu e)] at hh
    have hU := card_mask e
    omega

lemma bound_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    (plain A s z).card ≤ A.card-s+1 := by
  by_cases hx : 2 ≤ (plain A s z).card
  · have hh : 2 ≤ (labels A s z).card := by rw [labels_card hv]; omega
    have hu := many_used hv hd hs (card_pos.mp (show 0 < (labels A s z).card by omega))
    rw [if_pos hh] at hu
    have hA := used_unused A s z
    omega
  · omega

variable [Fintype G]

lemma repeated_of_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : z ∈ repeated A s := by
  refine (repeated_iff hv).mpr ⟨b ::ₘ b ::ₘ U.val, ((FormalCuts.Supported.of_sub hu).cons hb).cons hb,
    fun h => (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..),?_⟩
  exact (wordVal_double b U).trans he

end
end FormalLayers
end

section -- FormalLayers.Restore
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B C P Q U V : Finset G} {a b : G} {s i r t : ℕ}

lemma split_partition (hu : U ⊆ A ∩ B) (hv : V ⊆ A\B) :
    U ∪ V ⊆ A ∧ (U ∪ V) ∩ B = U ∧ (U ∪ V)\B = V := by
  refine ⟨union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset), ?_, ?_⟩
  · ext x
    rw [mem_inter,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto
  · ext x
    rw [mem_sdiff,mem_union]
    have h₁ : x ∈ U → x ∈ B := fun h => (mem_inter.mp (hu h)).2
    have h₂ : x ∈ V → x ∉ B := fun h => (mem_sdiff.mp (hv h)).2
    tauto

lemma restore_partition (A B : Finset G) (s i r t : ℕ) :
    (A.powerset.filter fun C => r+C.card+2 = s ∧ t+(C ∩ B).card = i).card =
      if t ≤ i ∧ r+i+2 ≤ s+t then
        (A∩B).card.choose (i-t) * (A\B).card.choose (s+t-r-i-2)
      else 0 := by
  split
  · rename_i h
    rw [← card_powersetCard,← card_powersetCard,← card_product]
    refine card_bij' (fun C _ => (C∩B,C\B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hc,he,hf⟩ := mem_filter.mp hC
      have hh := card_sdiff_add_card_inter C B
      have hc' := mem_powerset.mp hc
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter hc' Subset.rfl,
        by dsimp only; omega⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff hc' Subset.rfl,by dsimp only; omega⟩⟩
    · rintro ⟨U,V⟩ hp
      obtain ⟨⟨hu,heu⟩,⟨hv,hev⟩⟩ := (mem_product.trans (and_congr mem_powersetCard
        mem_powersetCard)).mp hp
      obtain ⟨hs,h₁,h₂⟩ := split_partition hu hv
      have hh := card_sdiff_add_card_inter (U∪V) B
      rw [h₁,h₂] at hh
      refine mem_filter.mpr ⟨mem_powerset.mpr hs,by dsimp only at *; omega,?_⟩
      change t + ((U ∪ V) ∩ B).card = i
      rw [h₁]
      omega
    · intro C _
      exact (union_comm _ _).trans (sdiff_union_inter ..)
    · rintro ⟨U,V⟩ hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨_,h₁,h₂⟩ := split_partition (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
      exact Prod.ext h₁ h₂
  · rename_i h
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨_,he,hf⟩ := mem_filter.mp hC
    have hh := card_sdiff_add_card_inter C B
    omega

lemma pair_inter_card (hne : a ≠ b) (C : Finset G) :
    (C ∩ {b,a}).card = (if b ∈ C then 1 else 0) + (if a ∈ C then 1 else 0) := by
  by_cases h : b ∈ C
  · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp [hne.symm])]
    by_cases k : a ∈ C <;> simp [h,k]
  · rw [inter_insert_of_notMem h]
    by_cases k : a ∈ C <;> simp [h,k]

def restored (A : Finset G) (b a : G) (P Q : Finset G) (s i : ℕ) : Finset (Finset G) :=
  (A\(P∪Q)).powerset.filter fun C =>
    P.card + C.card + 2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i

lemma mem_restored :
    C ∈ restored A b a P Q s i ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
      P.card+C.card+2 = s ∧ rowType b a P Q + (C ∩ {b,a}).card = i := by
  rw [restored,mem_filter,mem_powerset]
  have hh : C ⊆ A\(P∪Q) ↔ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C := by
    constructor
    · intro h
      exact ⟨h.trans sdiff_subset, disjoint_left.mpr fun _ hp hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inl hp)), disjoint_left.mpr fun _ hq hc =>
        (mem_sdiff.mp (h hc)).2 (mem_union.mpr (.inr hq))⟩
    · rintro ⟨h,hp,hq⟩ x hx
      exact mem_sdiff.mpr ⟨h hx,fun hy => (mem_union.mp hy).elim
        (fun k => disjoint_left.mp hp k hx) (fun k => disjoint_left.mp hq k hx)⟩
  rw [hh]
  tauto

lemma rowType_union (b a : G) (hne : a ≠ b) (hp : Disjoint P C) (hq : Disjoint Q C) :
    rowType b a (P ∪ C) (Q ∪ C) = rowType b a P Q + (C ∩ {b,a}).card := by
  rw [pair_inter_card hne]
  have hb' : b ∈ P → b ∉ C := fun h => disjoint_left.mp hp h
  have ha' : a ∈ Q → a ∉ C := fun h => disjoint_left.mp hq h
  simp only [rowType,mem_union]
  split_ifs <;> first | omega | tauto

variable [AddCommGroup G]

lemma FullRow.restore_sizes (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    ((A\(P∪Q)) ∩ {b,a}).card = 2-rowType b a P Q ∧
    ((A\(P∪Q))\{b,a}).card = A.card+rowType b a P Q-2-2*P.card := by
  have e : (A\(P∪Q))\{b,a} = A\(insert b P ∪ insert a Q) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    tauto
  have hp := card_sdiff_add_card_eq_card
    (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hp
  have hu := card_sdiff_add_card_eq_card (union_subset h.pos h.neg)
  rw [card_union_of_disjoint h.disj] at hu
  have hh := card_sdiff_add_card_inter (A\(P∪Q)) {b,a}
  rw [e] at hh ⊢
  have h₁ := card_insert_indicator b P
  have h₂ := card_insert_indicator a Q
  have h₃ := h.balanced
  unfold rowType
  omega

theorem restored_card (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) (s i : ℕ) :
    (restored A b a P Q s i).card = restorations A.card s (rowType b a P Q) P.card i := by
  obtain ⟨h₁,h₂⟩ := h.restore_sizes hv hb ha hne
  rw [restored,restore_partition,h₁,h₂,restorations]
  simp only [binom_eq_choose]

end
end FormalLayers
end

section -- FormalLayers.Coincidence
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A C P Q U V : Finset G} {z a b : G} {s i : ℕ}

def splitParts (U V : Finset G) : MaskParts G := ⟨(U\V,V\U),U∩V⟩

lemma splitParts_left (hd : Disjoint P Q) (hc : Disjoint P C) :
    (P∪C)\(Q∪C) = P := by
  ext x
  simp only [mem_sdiff,mem_union]
  have h₁ : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
  have h₂ : x ∈ P → x ∉ C := fun h => disjoint_left.mp hc h
  tauto

lemma splitParts_rev (hd : Disjoint P Q) (hp : Disjoint P C) (hq : Disjoint Q C) :
    splitParts (P∪C) (Q∪C) = ⟨(P,Q),C⟩ := by
  have eq : (P∪C)∩(Q∪C) = C := by
    ext x
    simp only [mem_inter,mem_union]
    have h₁ : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd h
    tauto
  rw [splitParts,splitParts_left hd hp,splitParts_left hd.symm hq,eq]

variable [AddCommGroup G]

def witnesses (A : Finset G) (b a : G) (s i : ℕ) : Finset (MaskParts G) :=
  (full A b a).sigma (fun m => restored A b a m.1 m.2 s i)

lemma mem_witnesses :
    (⟨(P,Q),C⟩ : MaskParts G) ∈ witnesses A b a s i ↔
      FullRow A b a P Q ∧ C ⊆ A ∧ Disjoint P C ∧ Disjoint Q C ∧
        P.card + C.card + 2 = s ∧ rowType b a P Q + (C∩{b,a}).card = i := by
  simp only [witnesses,mem_sigma,mem_full,mem_restored]

lemma splitParts_mem (hne : a ≠ b) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z,s)) (hf : dblStamp a V = (z,s))
    (hi : rowType b a U V = i) :
    splitParts U V ∈ witnesses A b a s i := by
  have h₁ : Disjoint (U\V) (U∩V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have h₂ : Disjoint (V\U) (U∩V) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').1
  have h := rowType_union b a hne h₁ h₂
  rw [sdiff_union_inter,inter_comm U V,sdiff_union_inter,inter_comm V U] at h
  apply mem_witnesses.mpr
  refine ⟨⟨sdiff_subset.trans hu,sdiff_subset.trans hv',?_,cancel_masks (he.trans hf.symm)⟩,
    inter_subset_left.trans hu,h₁,h₂,?_,h.symm.trans hi⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  · rw [card_sdiff_add_card_inter]
    exact card_mask he

lemma FullRow.restore_equal (h : FullRow A b a P Q) (hp : Disjoint P C)
    (hq : Disjoint Q C) :
    dblStamp b (P∪C) = dblStamp a (Q∪C) := by
  have e₁ := val_complement (A:=P∪C) (S:=C) subset_union_right
  have e₂ := val_complement (A:=Q∪C) (S:=C) subset_union_right
  rw [union_sdiff_cancel_right hp] at e₁
  rw [union_sdiff_cancel_right hq] at e₂
  unfold dblStamp
  rw [← e₁,← e₂,add_right_comm,add_right_comm _ _ (a+a,2)]
  exact congrArg (· + wordVal C.val) h.equal

def toSum (b : G) (p : MaskParts G) : G := (dblStamp b (p.1.1 ∪ p.2)).1

lemma witness_masks {p : MaskParts G} (h : p ∈ witnesses A b a s i) :
    p.1.1 ∪ p.2 ⊆ A ∧ p.1.2 ∪ p.2 ⊆ A ∧
    dblStamp b (p.1.1 ∪ p.2) = (toSum b p,s) ∧ dblStamp a (p.1.2 ∪ p.2) = (toSum b p,s) ∧
    splitParts (p.1.1 ∪ p.2) (p.1.2 ∪ p.2) = p := by
  rcases p with ⟨⟨P,Q⟩,C⟩
  obtain ⟨hr,hs,hp,hq,hl,_⟩ := mem_witnesses.mp h
  have eq : dblStamp b (P∪C) = (toSum b ⟨(P,Q),C⟩,s) := by
    refine Prod.ext rfl ?_
    change (P ∪ C).card + 2 = s
    rw [card_union_of_disjoint hp,hl]
  exact ⟨union_subset hr.pos hs,union_subset hr.neg hs,eq,
    (hr.restore_equal hp hq).symm.trans eq,splitParts_rev hr.disj hp hq⟩

lemma witness_injective (hv : UniqueSums A) {p q : MaskParts G}
    (hp : p ∈ witnesses A b a s i) (hq : q ∈ witnesses A b a s i)
    (h : toSum b p = toSum b q) : p = q := by
  obtain ⟨hu₁,hv₁,e₁,f₁,g₁⟩ := witness_masks hp
  obtain ⟨hu₂,hv₂,e₂,f₂,g₂⟩ := witness_masks hq
  rw [h] at e₁ f₁
  rw [unique_mask hv hu₁ hu₂ (e₁.trans e₂.symm),
    unique_mask hv hv₁ hv₂ (f₁.trans f₂.symm)] at g₁
  exact g₁.symm.trans g₂

def labelType (A : Finset G) (s : ℕ) (z b a : G) :=
  rowType b a (triple A s z) (triple A s z)

lemma labelType_eq (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = (z,s)) (hf : dblStamp a V = (z,s)) :
    labelType A s z b a = rowType b a U V := by
  simp only [labelType,rowType,triple_mask_iff hv hb hu he,triple_mask_iff hv ha hv' hf]

variable [Fintype G]

def commonSums (A : Finset G) (b a : G) (s i : ℕ) : Finset G :=
  (repeated A s).filter fun z =>
    b ∈ labels A s z ∧ a ∈ labels A s z ∧ labelType A s z b a = i

theorem coincidence (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (s i : ℕ) :
    (commonSums A b a s i).card = (witnesses A b a s i).card := by
  symm
  refine card_bij (fun p _ => toSum b p) ?_ (fun _ hp _ hq h => witness_injective hv hp hq h) ?_
  · rintro ⟨⟨P,Q⟩,C⟩ h
    obtain ⟨hu,hv',e,f,_⟩ := witness_masks h
    obtain ⟨_,_,hp,hq,_,hi⟩ := mem_witnesses.mp h
    exact mem_filter.mpr ⟨repeated_of_mask hv hb hu e,labels_iff.mpr ⟨hb,_,hu,e⟩,
      labels_iff.mpr ⟨ha,_,hv',f⟩, (labelType_eq hv hb ha hu hv' e f).trans
        ((rowType_union b a hne hp hq).trans hi)⟩
  · intro z hz
    obtain ⟨_,hb',ha',hi⟩ := mem_filter.mp hz
    obtain ⟨_,U,hu,e⟩ := labels_iff.mp hb'
    obtain ⟨_,V,hv',f⟩ := labels_iff.mp ha'
    rw [labelType_eq hv hb ha hu hv' e f] at hi
    refine ⟨splitParts U V,splitParts_mem hne hu hv' e f hi,?_⟩
    change (dblStamp b (U\V ∪ U∩V)).1 = z
    rw [sdiff_union_inter,e]

end
end FormalLayers
end

section -- FormalLayers.Ordered
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A B P T : Finset G} {a b : G}

lemma two_pairs (n : ℕ) : 2*pairs n = n*(n-1) := by
  rw [pairs_eq]
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right,mul_comm _ (1+1)] at h
    simpa using h.symm

lemma rowType_sum (hd : Disjoint P T) (b : G) (i : ℕ) :
    (∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      (P.erase b).card * (if (if b ∈ T then 1 else 0) = i then 1 else 0) +
      (T.erase b).card * (if (if b ∈ T then 1 else 0) + 1 = i then 1 else 0) := by
  rw [erase_union_distrib,sum_union (hd.mono (erase_subset ..) (erase_subset ..))]
  simp only [← smul_eq_mul,← sum_const]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
  · simp [rowType,show a ∉ T from disjoint_left.mp hd (mem_erase.mp ha).2]
  · simp [rowType,(mem_erase.mp ha).2]

lemma ordered_pairs (hd : Disjoint P T) (i : ℕ) :
    (∑ b ∈ P ∪ T, ∑ a ∈ (P ∪ T).erase b, if rowType b a T T = i then 1 else 0) =
      2 * localMoment i P.card T.card := by
  calc
    _ = (∑ _b ∈ P, ((P.card-1) * (if 0=i then 1 else 0) +
            T.card * (if 1=i then 1 else 0))) +
        (∑ _b ∈ T, (P.card * (if 1=i then 1 else 0) +
            (T.card-1) * (if 2=i then 1 else 0))) := by
      rw [sum_union hd]
      refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun b hb => ?_)
      · have ht := disjoint_left.mp hd hb
        rw [rowType_sum hd,card_erase_of_mem hb,erase_eq_of_notMem ht,if_neg ht]
      · have hp := disjoint_left.mp hd.symm hb
        rw [rowType_sum hd,card_erase_of_mem hb,erase_eq_of_notMem hp,if_pos hb]
    _ = _ := by
      rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      by_cases h₀ : i = 0
      · subst i
        simp [localMoment,two_pairs]
      by_cases h₁ : i = 1
      · subst i
        simp [localMoment]
        ring
      by_cases h₂ : i = 2
      · subst i
        simp [localMoment,two_pairs]
      simp [localMoment,h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂]

lemma restrict_ordered (h : B ⊆ A) (f : G → G → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0) =
      ∑ b ∈ B, ∑ a ∈ B.erase b, f b a := by
  calc
    _ = ∑ b ∈ B, ∑ a ∈ A.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
      symm
      exact sum_subset h fun b _ hb => by simp [hb]
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      calc
        _ = ∑ a ∈ B.erase b, if b ∈ B ∧ a ∈ B then f b a else 0 := by
          symm
          refine sum_subset (erase_subset_erase b h) fun a ha ha' => ?_
          have hn : a ∉ B := fun h => ha' (mem_erase.mpr ⟨(mem_erase.mp ha).1,h⟩)
          simp [hn]
        _ = _ := sum_congr rfl fun a ha => by simp [hb,(mem_erase.mp ha).2]

variable [AddCommGroup G] [Fintype G]

theorem local_second (hv : UniqueSums A) (s i : ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, (commonSums A b a s i).card) =
      2 * ∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card := by
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ z ∈ repeated A s,
        if b ∈ labels A s z ∧ a ∈ labels A s z then
          (if labelType A s z b a = i then 1 else 0) else 0 := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      rw [commonSums,card_filter]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      simp only [sum_comm (s:=A.erase _) (t:=repeated A s)]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [restrict_ordered (labels_subset A s z) (fun b a => if labelType A s z b a = i then 1 else 0)]
      exact ordered_pairs (labels_disjoint hv s z) i

end
end FormalLayers
end

section -- FormalLayers.FirstMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

omit [Fintype G] [DecidableEq G] in
lemma stamp_pair (b : G) (hS : S.card = k) :
    stamp S b = ((stamp S b).1,k+1) :=
  Prod.ext rfl (congrArg (· + 1) hS)

omit [Fintype G] [DecidableEq G] in
lemma double_pair (b : G) (hS : S.card = h) :
    dblStamp b S = ((dblStamp b S).1,h+2) :=
  Prod.ext rfl (congrArg (· + 2) hS)

lemma stamp_repeated (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (e : stamp S b = (z,s)) : z ∈ repeated A s := by
  refine repeated_of_mask hv (hs hb) ((erase_subset b S).trans hs) ?_
  rw [← stamp_to_dblStamp hb,e]

theorem plain_weighted (hv : UniqueSums A) (k : ℕ) (f : G → ℕ) :
    (∑ S ∈ A.powersetCard k, ∑ b ∈ S, f (stamp S b).1) =
      ∑ z ∈ repeated A (k+1), (plain A (k+1) z).card * f z := by
  calc
    _ = ∑ m ∈ (A.powersetCard k).sigma (fun S => S), f (stamp m.1 m.2).1 := by
      rw [sum_sigma]
    _ = ∑ p ∈ (repeated A (k+1)).sigma (fun z => plain A (k+1) z), f p.1 := by
      refine sum_bij (fun m _ => ⟨(stamp m.1 m.2).1,m.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,b⟩ hm
        obtain ⟨hs,hb⟩ := mem_sigma.mp hm
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
        exact mem_sigma.mpr ⟨stamp_repeated hv hs hb (stamp_pair b hc),
          mem_filter.mpr ⟨hs hb,S,hs,hb,stamp_pair b hc⟩⟩
      · rintro ⟨S,b⟩ hm ⟨T,a⟩ hn he
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sigma.mp hm).1
        obtain ⟨ht,hd⟩ := mem_powersetCard.mp (mem_sigma.mp hn).1
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : stamp S b = stamp T b := by
          rw [stamp_pair b hc,stamp_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        have hst := same_subset hv hs ht (add_right_cancel heq)
        change S = T at hst
        subst T
        rfl
      · rintro ⟨z,b⟩ hz
        obtain ⟨_,S,hs,hb,e⟩ := mem_filter.mp (mem_sigma.mp hz).2
        have hc : S.card+1 = k+1 := congrArg Prod.snd e
        refine ⟨⟨S,b⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hs,Nat.add_right_cancel hc⟩,hb⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (stamp S b).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by
      rw [sum_sigma]
      simp only [sum_const,smul_eq_mul]

theorem first_plain (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (plain A (h+2) z).card) =
      A.card * (A.card-1).choose h := by
  have hh := plain_weighted hv (h+1) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  calc
    _ = ∑ _S ∈ A.powersetCard (h+1), (h+1) :=
      sum_congr rfl fun _ hs => (mem_powersetCard.mp hs).2
    _ = _ := by
      rw [sum_const,smul_eq_mul,card_powersetCard]
      have he := Nat.add_one_mul_choose_eq (A.card-1) h
      rw [Nat.sub_add_cancel hn] at he
      exact he.symm

theorem first_all (hv : UniqueSums A) (h : ℕ) :
    (∑ z ∈ repeated A (h+2), (labels A (h+2) z).card) =
      A.card * A.card.choose h := by
  calc
    _ = ((repeated A (h+2)).sigma (fun z => labels A (h+2) z)).card := by rw [card_sigma]
    _ = (A ×ˢ A.powersetCard h).card := by
      symm
      refine card_bij (fun m _ => ⟨(dblStamp m.1 m.2).1,m.1⟩) ?_ ?_ ?_
      · rintro ⟨b,U⟩ hm
        obtain ⟨hb,hu⟩ := mem_product.mp hm
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
        exact mem_sigma.mpr ⟨repeated_of_mask hv hb hu (double_pair b hc),
          labels_iff.mpr ⟨hb,U,hu,double_pair b hc⟩⟩
      · rintro ⟨b,U⟩ hm ⟨a,V⟩ hn he
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp (mem_product.mp hm).2
        obtain ⟨hv',hd⟩ := mem_powersetCard.mp (mem_product.mp hn).2
        have hba : b = a := congrArg (fun p : Σ _ : G, G => p.2) he
        subst a
        have heq : dblStamp b U = dblStamp b V := by
          rw [double_pair b hc,double_pair b hd]
          exact Prod.ext (congrArg Sigma.fst he) rfl
        exact Prod.ext rfl (unique_mask hv hu hv' heq)
      · rintro ⟨z,b⟩ hz
        obtain ⟨hb,U,hu,e⟩ := labels_iff.mp (mem_sigma.mp hz).2
        have hc := Nat.add_right_cancel (card_mask e)
        refine ⟨(b,U),mem_product.mpr ⟨hb,mem_powersetCard.mpr ⟨hu,hc⟩⟩,?_⟩
        change Sigma.mk (β := fun _ : G => G) (dblStamp b U).1 b = ⟨z,b⟩
        rw [e]
    _ = _ := by rw [card_product,card_powersetCard]

theorem first_triple (hv : UniqueSums A) (h : ℕ) (hn : 0 < A.card) :
    (∑ z ∈ repeated A (h+2), (triple A (h+2) z).card) = tripleCount A.card h := by
  have hh := first_all hv h
  simp only [labels_card hv, sum_add_distrib, first_plain hv h hn] at hh
  unfold tripleCount
  split
  · rename_i h0
    subst h
    simp only [Nat.choose_zero_right,mul_one] at hh
    omega
  · rename_i h0
    rw [Nat.choose_eq_choose_pred_add hn (Nat.pos_of_ne_zero h0),mul_add,add_comm
      (A.card * (A.card-1).choose (h-1))] at hh
    exact Nat.add_left_cancel hh

theorem unusedNum_eq (hv : UniqueSums A) (k : ℕ) :
    unusedNum A k = ∑ z ∈ repeated A (k+1),
      (plain A (k+1) z).card * (unused A (k+1) z).card :=
  plain_weighted hv k (fun z => (unused A (k+1) z).card)

end
end FormalLayers
end

section -- FormalLayers.Growth
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

omit [Fintype G] in
lemma ordinary_used (hv : UniqueSums A) (hz : z ∈ ordinary A s) :
    (used A s z).card = s := by
  obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp hz
  have eq : used A s z = U := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,w,hw,hv'⟩ := mem_filter.mp ha
      have hh := hv (val_le_iff.mpr hu) (hw.cons ha)
        ((wordVal_subset hc e).trans hv'.symm)
      change a ∈ U.val
      rw [hh]
      exact Multiset.mem_cons_self ..
    · intro ha
      refine mem_filter.mpr ⟨hu ha,?_⟩
      rw [← wordVal_subset hc e]
      exact used_of_mem (FormalCuts.Supported.of_sub hu) ha
  rwa [eq]

lemma sums_using (ha : a ∈ A) (k : ℕ) :
    ((sums A (k+1)).filter (fun z => Used A a (z,k+1))) =
      (sums A k).image (fun y => y+a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨_,w,hw,e⟩ := mem_filter.mp hz
    rw [val_cons_word] at e
    have hc : w.card + 1 = k + 1 := congrArg Prod.snd e
    exact mem_image.mpr ⟨w.sum,sums_iff.mpr ⟨w,hw,Prod.ext rfl (Nat.add_right_cancel hc)⟩,
      congrArg Prod.fst e⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,e⟩ := sums_iff.mp hy
    have he : wordVal (a ::ₘ w) = (y+a,k+1) := by rw [val_cons_word,e]; rfl
    exact mem_filter.mpr ⟨sums_iff.mpr ⟨a ::ₘ w,hw.cons ha,he⟩,w,hw,he⟩

theorem used_total (A : Finset G) (k : ℕ) :
    (∑ z ∈ sums A (k+1), (used A (k+1) z).card) =
      A.card*(sums A k).card := by
  calc
    _ = ∑ z ∈ sums A (k+1), ∑ a ∈ A, if Used A a (z,k+1) then 1 else 0 := by
      simp only [used,← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ _a ∈ A, (sums A k).card := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter,sums_using ha,sum_const,smul_eq_mul,mul_one,
        card_image_of_injective _ (fun x y h => add_right_cancel h)]
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem repeated_used (hv : UniqueSums A) (k : ℕ) :
    (∑ z ∈ repeated A (k+1), (used A (k+1) z).card) + A.card.choose (k+1)*(k+1) =
      A.card * (sums A k).card := by
  rw [← used_total]
  have h := sum_sdiff (ordinary_subset A (k+1)) (f := fun z => (used A (k+1) z).card)
  rw [← h]
  refine congrArg (_ + ·) ?_
  rw [← ordinary_card hv,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hz => (ordinary_used hv hz).symm

theorem growth_exact (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ) :
    A.card * (repeated A (h+2)).card =
      A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h +
      ∑ z ∈ repeated A (h+2), (unused A (h+2) z).card := by
  have h₁ := repeated_used hv (h+1)
  have hc := Nat.add_one_mul_choose_eq (A.card-1) (h+1)
  rw [Nat.sub_add_cancel hn] at hc
  rw [← hc, layer_card hv, Nat.choose_eq_choose_pred_add hn (show 0 < h+1 by omega)] at h₁
  rw [Nat.add_sub_cancel,mul_add,mul_add] at h₁
  have h₂ : (∑ z ∈ repeated A (h+2), (used A (h+2) z).card) +
      (∑ z ∈ repeated A (h+2), (unused A (h+2) z).card) =
      (repeated A (h+2)).card * A.card := by
    rw [← sum_add_distrib]
    simp only [used_unused,sum_const,smul_eq_mul]
  rw [mul_comm (repeated A (h+2)).card] at h₂
  have hrw : (∑ z ∈ repeated A (h+2), (used A (h+2) z).card) =
      A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h := by
    apply Nat.add_right_cancel
    exact h₁.trans (by ac_rfl)
  rw [← h₂, hrw]

theorem growth_filtered (hv : UniqueSums A) (hn : 0 < A.card) (h : ℕ)
    (indices : Finset ℕ) :
    A.card * (repeated A (h+1)).card + A.card * (A.card-1).choose h +
      ∑ x ∈ indices, vacancyNum A (h+2) x ≤ A.card * (repeated A (h+2)).card := by
  rw [growth_exact hv hn]
  refine Nat.add_le_add_left ?_ _
  unfold vacancyNum
  rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A (h+2) z).card)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _

end
end FormalLayers
end

section -- FormalLayers.Buckets
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}

lemma xySet_iff : (x,y) ∈ xySet n s ↔ x ≤ n-s+1 ∧ 0 < x+y ∧ x+y ≤ n ∧
    (s=2 → x=1 ∧ y=0) := by
  simp only [xySet,mem_filter,mem_product,mem_range]
  omega

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}

def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card,(triple A s z).card)

lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy,xySet_iff,← card_pos,labels_card hv]
  refine ⟨fun h => h.2.1,fun h => ⟨bound_plain hv hd hs hs' z,h,labels_bound hv s z,?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))

lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (h : xy A s z ∉ xySet A.card s) : xy A s z = (0,0) := by
  rw [xy_mem hv hd hs hs',← card_pos,labels_card hv] at h
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)

variable [Fintype G]

def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card

lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeated A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x,y⟩
  simp only [bucket,xy,Prod.mk.injEq]

lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeated A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq,sum_const,smul_eq_mul,mul_comm]

lemma bucket_total (A : Finset G) (s : ℕ) :
    bucketSum A s (fun _ _ => 1) ≤ (repeated A s).card := by
  rw [bucket_reindex,sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..

lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeated A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z h h' => ?_
  have eq := xy_zero hv hd hs hs' (fun k => h' (mem_filter.mpr ⟨h,k⟩))
  rw [eq]
  exact hz

lemma vacancy_bucket (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hx : 1 ≤ x) :
    vacancyNum A s x +
      bucketSum A s (fun i j => if i=x then minUsed s i j else 0) ≤
      bucketSum A s (fun i _ => if i=x then A.card else 0) := by
  rw [bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),
      bucket_moment hv hd hs hs' _ (by simp [show 0 ≠ x by omega]),vacancyNum,sum_filter,
      ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases he : (plain A s z).card = x
  · have hh := many_used hv hd hs (z:=z) (card_pos.mp (by rw [labels_card hv]; omega))
    rw [labels_card hv] at hh
    have hu := used_unused A s z
    rw [if_pos he,if_pos he,if_pos he]
    unfold minUsed
    omega
  · simp [he]

lemma vacancy_weighted (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ x ∈ xSet A.card s, x * vacancyNum A s x) = unusedNum A (s-1) := by
  rw [unusedNum_eq hv,Nat.sub_add_cancel (by omega)]
  unfold vacancyNum
  simp only [mul_sum]
  calc
    _ = ∑ x ∈ xSet A.card s, ∑ z ∈ repeated A s with (plain A s z).card = x,
        (plain A s z).card * (unused A s z).card := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter _ _ (fun z => (plain A s z).card)]
      refine sum_subset (filter_subset ..) fun z hz h => ?_
      have hb := bound_plain hv hd hs hs' z
      have hzero : (plain A s z).card = 0 := by
        by_contra! hne
        exact h (mem_filter.mpr ⟨hz,xSet_iff.mpr ⟨by omega,hb⟩⟩)
      rw [hzero,zero_mul]

lemma vacancy_le (A : Finset G) (s x : ℕ) :
    vacancyNum A s x ≤ A.card * Fintype.card G := by
  calc
    _ ≤ ∑ _z ∈ (repeated A s).filter (fun z => (plain A s z).card = x), A.card :=
      sum_le_sum fun z _ => card_filter_le ..
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_univ _)

end
end FormalLayers
end

section -- FormalLayers.Sampling
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b : G} {n k : ℕ}

lemma sample_choose (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n * (n-1).choose (k-1) * (n-k) := by
  have h := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1 = n-1 by omega,show n-1-(k-1)=n-k by omega] at h
  rw [sampleSize,mul_assoc,mul_comm (n-1),h,mul_assoc]

lemma sample_card (hk : 1 ≤ k) (hn : k < n) :
    sampleSize n k = n.choose k * (k * (n-k)) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.sub_add_cancel hk] at h
  rw [sample_choose hk hn,h,mul_assoc]

lemma sample_pos (hk : 1 ≤ k) (hn : k < n) : 0 < sampleSize n k := by
  rw [sample_card hk hn]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hk (by omega))

lemma sample_symm (hk : 1 ≤ k) (hn : k < n) : sampleSize n (n-k) = sampleSize n k := by
  rw [sample_card (by omega) (by omega),sample_card hk hn,Nat.choose_symm (by omega : k ≤ n),
    Nat.sub_sub_self (by omega),mul_comm (n-k)]

lemma sample_ratio (hk : 2 ≤ k) (hn : k < n) :
    (n-k)*sampleSize n (k-1) = (k-1)*sampleSize n k := by
  have h := Nat.choose_succ_right_eq (n-2) (k-2)
  rw [show k-2+1=k-1 by omega,show n-2-(k-2)=n-k by omega] at h
  unfold sampleSize
  rw [show k-1-1=k-2 by omega,← mul_assoc,mul_comm (n-k),mul_assoc,mul_comm (n-k),← h]
  ac_rfl

def samples (A : Finset G) (b a : G) (k : ℕ) :=
  (A.powersetCard k).filter (fun S => b ∈ S ∧ a ∉ S)

lemma mem_samples : S ∈ samples A b a k ↔ S ⊆ A ∧ S.card = k ∧ b ∈ S ∧ a ∉ S := by
  rw [samples,mem_filter,mem_powersetCard]
  tauto

def cutSum (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ samples A b a k, f b a S

lemma cutSum_eq (A : Finset G) (k : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k f = ∑ S ∈ A.powersetCard k, ∑ b ∈ S, ∑ a ∈ A\S, f b a S := by
  unfold cutSum samples
  simp only [sum_filter,sum_comm (s:=A.erase _) (t:=A.powersetCard k)]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have h := (mem_powersetCard.mp hs).1
  calc
    _ = ∑ b ∈ S, ∑ a ∈ A.erase b, if b ∈ S ∧ a ∉ S then f b a S else 0 := by
      exact (sum_subset h fun b _ hb => by simp [hb]).symm
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      have he : (A.erase b).filter (fun a => a ∉ S) = A\S := by
        ext a
        simp only [mem_filter,mem_erase,mem_sdiff]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e.symm ▸ hb),h.1⟩,h.2⟩⟩
      simp only [hb,true_and,← sum_filter,he]

lemma total_samples (hk : 1 ≤ k) (hn : k < A.card) :
    cutSum A k (fun _ _ _ => 1) = sampleSize A.card k := by
  rw [cutSum_eq,sample_card hk hn,← card_powersetCard,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_sdiff_of_subset hs,hc,mul_one]

lemma complement_samples (hb : b ∈ A) (ha : a ∈ A) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, f (A\S)) = ∑ T ∈ samples A a b (A.card-k), f T := by
  refine sum_bij' (fun S _ => A\S) (fun T _ => A\T) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hs
    obtain ⟨hS,hc,hb,ha'⟩ := mem_samples.mp hs
    exact mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hS,hc],
      mem_sdiff.mpr ⟨ha,ha'⟩,fun h => (mem_sdiff.mp h).2 hb⟩
  · intro T ht
    obtain ⟨hT,hc,ha',hb⟩ := mem_samples.mp ht
    refine mem_samples.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hT,hc,Nat.sub_sub_self hn],
      mem_sdiff.mpr ⟨?_,hb⟩,fun h => (mem_sdiff.mp h).2 ha'⟩
    assumption
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_samples.mp h).1

lemma cutSum_complement (hn : k ≤ A.card) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f a b (A\S)) = cutSum A (A.card-k) f := by
  unfold cutSum
  calc
    _ = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ T ∈ samples A a b (A.card-k), f a b T := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      exact complement_samples hb (mem_erase.mp ha).2 hn (f a b)
    _ = _ := by
      rw [sum_sigma' A,sum_sigma' A]
      refine sum_bij' (fun p _ => ⟨p.2,p.1⟩) (fun p _ => ⟨p.2,p.1⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      all_goals
        intro p hp
        obtain ⟨h,h'⟩ := mem_sigma.mp hp
        obtain ⟨hne,h''⟩ := mem_erase.mp h'
        exact mem_sigma.mpr ⟨h'',mem_erase.mpr ⟨hne.symm,h⟩⟩

variable [AddCommGroup G]

def unusedFlag (A : Finset G) (b a : G) (S : Finset G) :=
  if Used A a (stamp S b) then 0 else 1

lemma subset_used (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ S) :
    Used A a (stamp S b) := by
  rw [stamp,← val_cons_word]
  exact used_of_mem ((FormalCuts.Supported.of_sub hs).cons (hs hb)) (by simp [ha])

lemma unusedFlag_sum (A : Finset G) (k : ℕ) :
    cutSum A k (unusedFlag A) = unusedNum A k := by
  rw [cutSum_eq,unusedNum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun b hb => ?_
  obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
  have he : (A\S).filter (fun a => ¬ Used A a (stamp S b)) =
      unused A (k+1) (stamp S b).1 := by
    ext a
    rw [unused,mem_filter,mem_filter,mem_sdiff,← stamp_pair b hc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun k => h.2 (subset_used hS hb k)⟩,h.2⟩⟩
  rw [← he,card_filter]
  exact sum_congr rfl fun a _ => by simp [unusedFlag]

lemma unusedNum_le (hk : 1 ≤ k) (hn : k < A.card) : unusedNum A k ≤ sampleSize A.card k := by
  rw [← unusedFlag_sum,← total_samples hk hn]
  unfold cutSum
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => sum_le_sum fun S _ => ?_
  unfold unusedFlag
  split <;> simp

end
end FormalLayers
end

section -- FormalLayers.Deletion
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S T : Finset G} {a b u : G} {k : ℕ}

lemma delete_count (ha : a ∈ A) (hk : 1 ≤ k) (hn : k ≤ A.card)
    (f : Finset G → ℕ) :
    (∑ S ∈ samples A b a k, ∑ u ∈ S.erase b, f (S.erase u)) =
      (A.card-k) * ∑ T ∈ samples A b a (k-1), f T := by
  calc
    _ = ∑ T ∈ samples A b a (k-1), ∑ _u ∈ (A\T).erase a, f T := by
      rw [sum_sigma',sum_sigma' (samples A b a (k-1))]
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩) (fun p _ => ⟨insert p.2 p.1,p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S,u⟩ h
        obtain ⟨hs,hu⟩ := mem_sigma.mp h
        obtain ⟨hs,hc,hb,ha'⟩ := mem_samples.mp hs
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨(erase_subset ..).trans hs,
          by rw [card_erase_of_mem hu,hc],mem_erase.mpr ⟨hne.symm,hb⟩,
          fun h => ha' (mem_erase.mp h).2⟩,
          mem_erase.mpr ⟨fun h => ha' (h ▸ hu),
          mem_sdiff.mpr ⟨hs hu,notMem_erase u S⟩⟩⟩
      · rintro ⟨T,u⟩ h
        obtain ⟨ht,hu⟩ := mem_sigma.mp h
        obtain ⟨ht,hc,hb,ha'⟩ := mem_samples.mp ht
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
        exact mem_sigma.mpr ⟨mem_samples.mpr ⟨insert_subset hu ht,
          by rw [card_insert_of_notMem hout,hc,Nat.sub_add_cancel hk],mem_insert_of_mem hb,
          by simp [hne.symm,ha']⟩,
          mem_erase.mpr ⟨fun h => hout (h.symm ▸ hb),mem_insert_self ..⟩⟩
      · rintro ⟨S,u⟩ h
        have h' := (mem_erase.mp (mem_sigma.mp h).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) (insert u (S.erase u)) u = ⟨S,u⟩
        rw [insert_erase h']
      · rintro ⟨T,u⟩ h
        have h' := (mem_sdiff.mp (mem_erase.mp (mem_sigma.mp h).2).2).2
        change Sigma.mk (β:=fun _ : Finset G => G) ((insert u T).erase u) u = ⟨T,u⟩
        rw [erase_insert h']
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨ht,hc,_,ha'⟩ := mem_samples.mp ht
      rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_sdiff.mpr ⟨ha,ha'⟩),
        card_sdiff_of_subset ht,hc,show A.card-(k-1)-1=A.card-k by omega]

variable [AddCommGroup G]

def deletedCount (A : Finset G) (b a : G) (S : Finset G) :=
  ∑ u ∈ S.erase b, unusedFlag A b a (S.erase u)

theorem deletion_sum (hk : 1 ≤ k) (hn : k ≤ A.card) :
    cutSum A k (deletedCount A) = (A.card-k) * unusedNum A (k-1) := by
  rw [← unusedFlag_sum]
  unfold cutSum
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => delete_count (mem_erase.mp ha).2 hk hn (unusedFlag A b a)

lemma stamp_erase (hu : u ∈ S) (b : G) :
    stamp (S.erase u) b + (u,1) = stamp S b := by
  unfold stamp
  rw [add_right_comm,← val_cons_word,erase_val,Multiset.cons_erase hu]

lemma used_after (hs : S ⊆ A) (hu : u ∈ S) (h : Used A a (stamp (S.erase u) b)) :
    Used A a (stamp S b) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨u ::ₘ w,hw.cons (hs hu),?_⟩
  rw [Multiset.cons_swap,val_cons_word,he,stamp_erase hu]

lemma deleted_at_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hu : u ∈ S)
    (ht : T ⊆ A) (hout : u ∉ T) (he : stamp T a = stamp S b) :
    ¬ Used A a (stamp (S.erase u) b) := by
  rintro ⟨w,hw,e⟩
  have eq : wordVal T.val = wordVal (u ::ₘ w) := by
    apply add_right_cancel (b:=(a,1))
    change stamp T a = _
    rw [he,← stamp_erase hu,← e,val_cons_word,val_cons_word,add_right_comm]
  have h := hv (val_le_iff.mpr ht) (hw.cons (hs hu)) eq
  apply hout
  change u ∈ T.val
  rw [h]
  exact Multiset.mem_cons_self ..

lemma unused_deletes (hs : S ⊆ A) (hb : b ∈ S) (hc : S.card = k) :
    (k-1)*unusedFlag A b a S ≤ deletedCount A b a S := by
  by_cases h : Used A a (stamp S b)
  · simp [unusedFlag,h]
  rw [deletedCount,unusedFlag,if_neg h,mul_one]
  calc
    _ = ∑ _u ∈ S.erase b, 1 := by rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hb,hc]
    _ ≤ _ := sum_le_sum fun u hu => by
      rw [unusedFlag,if_neg (fun e => h (used_after hs (mem_erase.mp hu).2 e))]

end
end FormalLayers
end

section -- FormalLayers.SecondMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G}

def fullRank (b a : G) (m : Finset G × Finset G) :=
  (rowType b a m.1 m.2,m.1.card)

lemma fullAt_eq (A : Finset G) (b a : G) (tr : ℕ × ℕ) :
    fullAt A b a tr.1 tr.2 = (full A b a).filter (fun m => fullRank b a m = tr) := by
  rcases tr with ⟨t,r⟩
  simp only [fullAt,fullRank,Prod.mk.injEq]

lemma fullRank_mem (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A)
    (ha : a ∈ A) (hne : a ≠ b) :
    ∀ p ∈ full A b a, fullRank b a p ∈ (ranks A.card).toFinset := by
  intro p hp
  have h := mem_full.mp hp
  exact ranks_iff.mpr ⟨rowType_le ..,h.positive hd hb ha hne,h.size hv hb ha hne⟩

lemma fullRank_sum (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (f : ℕ × ℕ → ℕ) :
    (∑ p ∈ full A b a, f (fullRank b a p)) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card * f tr := by
  rw [← sum_fiberwise_of_maps_to' (fullRank_mem hv hd hb ha hne) f]
  exact sum_congr rfl fun tr _ => by rw [fullAt_eq,sum_const,smul_eq_mul]

lemma fullCount_sum (A : Finset G) (f : ℕ × ℕ → ℕ) :
    (∑ b ∈ A, ∑ a ∈ A.erase b, ∑ tr ∈ (ranks A.card).toFinset,
      (fullAt A b a tr.1 tr.2).card * f tr) =
      ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * f tr := by
  simp only [sum_comm (s:=A.erase _) (t:=(ranks A.card).toFinset)]
  rw [sum_comm]
  simp only [fullCount,sum_mul]

variable [Fintype G]

theorem second_moments (hv : UniqueSums A) (hd : Doubling A) (s i : ℕ) :
    2 * (∑ z ∈ repeated A s, localMoment i (plain A s z).card (triple A s z).card) =
      ∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i := by
  rw [← local_second hv,← fullCount_sum A (fun tr => restorations A.card s tr.1 tr.2 i)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [coincidence hv hb ha hne,witnesses,card_sigma,
    ← fullRank_sum hv hd hb ha hne (fun tr => restorations A.card s tr.1 tr.2 i)]
  exact sum_congr rfl fun p hp => restored_card (mem_full.mp hp) hv hb ha hne s i

end
end FormalLayers
end

section -- FormalLayers.Hits
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A S T : Finset G} {a b : G} {k : ℕ} {p q : MaskParts G}

def markFirst (b : G) (p : MaskParts G) := insert b (p.1.1 ∪ p.2)
def markSecond (a : G) (p : MaskParts G) := insert a (p.1.2 ∪ p.2)

lemma plain_witness (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    b ∉ p.1.1 ∪ p.2 ∧ a ∉ p.1.2 ∪ p.2 := by
  rcases p with ⟨⟨P,Q⟩,C⟩
  obtain ⟨_,_,hp,hq,_,hi⟩ := mem_witnesses.mp h
  have he := (rowType_union b a hne hp hq).trans hi
  simp only [rowType,Nat.add_eq_zero_iff,ite_eq_right_iff,one_ne_zero,imp_false] at he
  exact he

lemma markFirst_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markFirst b p) b = (toSum b p,k+1) := by
  rw [markFirst,stamp_to_dblStamp (mem_insert_self ..),erase_insert (plain_witness hne h).1]
  exact (witness_masks h).2.2.1

lemma markSecond_stamp (hne : a ≠ b) (h : p ∈ witnesses A b a (k+1) 0) :
    stamp (markSecond a p) a = stamp (markFirst b p) b := by
  rw [markFirst_stamp hne h,markSecond,stamp_to_dblStamp (mem_insert_self ..),
    erase_insert (plain_witness hne h).2]
  exact (witness_masks h).2.2.2.1

lemma markFirst_mem (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) : markFirst b p ∈ samples A b a k := by
  obtain ⟨hu,hv',e,f,_⟩ := witness_masks h
  obtain ⟨hb',ha'⟩ := plain_witness hne h
  have hc := card_mask e
  have hout := avoids_plain hv ha hb hv' hu ha' (f.trans e.symm)
  exact mem_samples.mpr ⟨insert_subset hb hu,by
    rw [markFirst,card_insert_of_notMem hb']; omega,mem_insert_self ..,
    by simp only [markFirst,mem_insert,not_or]; exact ⟨hne,hout⟩⟩

lemma markSecond_mem (ha : a ∈ A) (h : p ∈ witnesses A b a (k+1) 0) :
    markSecond a p ⊆ A := insert_subset ha (witness_masks h).2.1

lemma forced_deletions (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (h : p ∈ witnesses A b a (k+1) 0) :
    p.1.1.card ≤ deletedCount A b a (markFirst b p) := by
  have hS := (mem_samples.mp (markFirst_mem hv hb ha hne h)).1
  have hT := markSecond_mem ha h
  have he := markSecond_stamp hne h
  have h₁ : p.1.1 ⊆ (markFirst b p).erase b := by
    rw [markFirst,erase_insert (plain_witness hne h).1]
    exact subset_union_left
  have h₂ : Disjoint p.1.1 (markSecond a p) := by
    rcases p with ⟨⟨P,Q⟩,C⟩
    obtain ⟨hr,_,hp,_,_,_⟩ := mem_witnesses.mp h
    exact disjoint_insert_right.mpr ⟨hr.out_a hv hb ha, disjoint_union_right.mpr ⟨hr.disj,hp⟩⟩
  calc
    _ = ∑ _u ∈ p.1.1, 1 := by simp
    _ = ∑ u ∈ p.1.1, unusedFlag A b a ((markFirst b p).erase u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [unusedFlag,if_neg (deleted_at_pivot hv hS (mem_erase.mp (h₁ hu)).2 hT
        (disjoint_left.mp h₂ hu) he)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ => Nat.zero_le _

def hits (A : Finset G) (b a : G) (k : ℕ) (S : Finset G) :=
  (witnesses A b a (k+1) 0).filter fun p => markFirst b p = S

lemma hit_of_edge (hne : a ≠ b) (hs : S ∈ samples A b a k) (e : edge A S b a) :
    (hits A b a k S).Nonempty := by
  obtain ⟨hS,hc,hb,_⟩ := mem_samples.mp hs
  obtain ⟨_,T,hT,ha,he⟩ := mem_filter.mp e
  let U := S.erase b
  let V := T.erase a
  have hU : U ⊆ A := (erase_subset ..).trans hS
  have hV : V ⊆ A := (erase_subset ..).trans hT
  have eqU : dblStamp b U = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp hb).symm.trans (stamp_pair b hc)
  have eqV : dblStamp a V = ((stamp S b).1,k+1) :=
    (stamp_to_dblStamp ha).symm.trans (he.trans (stamp_pair b hc))
  have hi : rowType b a U V = 0 := by simp [rowType,U,V]
  refine ⟨splitParts U V,mem_filter.mpr ⟨splitParts_mem hne hU hV eqU eqV hi,?_⟩⟩
  change insert b (U\V ∪ U∩V) = S
  rw [sdiff_union_inter]
  exact insert_erase hb

lemma hit_singleton (hv : UniqueSums A) (hne : a ≠ b)
    (hp : p ∈ hits A b a k S) : hits A b a k S = {p} := by
  ext q
  rw [mem_singleton]
  constructor
  · intro hq
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    apply witness_injective hv hq hp
    have ep' := markFirst_stamp hne hp
    have eq' := markFirst_stamp hne hq
    rw [ep] at ep'
    rw [eq] at eq'
    exact (Prod.mk.inj (eq'.symm.trans ep')).1
  · rintro rfl
    exact hp

def hitSum (A : Finset G) (k : ℕ) (f : ℕ → ℕ) (b a : G) (S : Finset G) :=
  ∑ p ∈ hits A b a k S, f p.1.1.card

lemma complement_bound (hv : UniqueSums A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    1 ≤ unusedFlag A b a S + unusedFlag A a b (A\S) + hitSum A k (fun _ => 1) b a S := by
  obtain ⟨hS,_,hb,ha'⟩ := mem_samples.mp hs
  unfold unusedFlag
  split_ifs with h₁ h₂
  · have h := hit_of_edge hne hs (edge_of_used hv hS hb (mem_sdiff.mpr ⟨ha,ha'⟩) h₁ h₂)
    simpa [hitSum] using card_pos.mpr h
  all_goals omega

lemma deletion_bound (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b)
    (hs : S ∈ samples A b a k) :
    (k-1)*unusedFlag A b a S + hitSum A k id b a S ≤ deletedCount A b a S := by
  by_cases h : (hits A b a k S).Nonempty
  · obtain ⟨p,hp⟩ := h
    rw [hitSum,hit_singleton hv hne hp,sum_singleton,id_eq]
    obtain ⟨hw,rfl⟩ := mem_filter.mp hp
    have hu : Used A a (stamp (markFirst b p) b) := by
      rw [← markSecond_stamp hne hw]
      exact subset_used (markSecond_mem ha hw) (mem_insert_self ..) (mem_insert_self ..)
    rw [unusedFlag,if_pos hu,mul_zero,zero_add]
    exact forced_deletions hv hb ha hne hw
  · obtain ⟨hS,hc,hb',_⟩ := mem_samples.mp hs
    rw [hitSum,not_nonempty_iff_eq_empty.mp h,sum_empty,add_zero]
    exact unused_deletes hS hb' hc

end
end FormalLayers
end

section -- FormalLayers.CutMoments
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {a b : G} {n k t r : ℕ}

lemma edgeChoices_eq (h : (t,r) ∈ (ranks n).toFinset) (k : ℕ) :
    edgeChoices n k t r = restorations n (k+1) t r 0 := by
  obtain ⟨_,_,hh⟩ := ranks_iff.mp h
  unfold edgeChoices restorations
  rw [binom_eq_choose,binom_eq_choose]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨rfl,_,_⟩ := h₁
    simp only [Nat.add_zero,Nat.sub_zero,Nat.choose_zero_right,one_mul]
    rw [show n-2-2*r=n-2*r-2 by omega,show k+1-r-2=k-r-1 by omega]
  · omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+t-2-2*r < k+1+t-r-0-2),mul_zero]
  · rfl

lemma hitSum_eq (hv : UniqueSums A) (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (hne : a ≠ b) (k : ℕ) (f : ℕ → ℕ) :
    (∑ S ∈ samples A b a k, hitSum A k f b a S) =
      ∑ tr ∈ (ranks A.card).toFinset, (fullAt A b a tr.1 tr.2).card *
        (edgeChoices A.card k tr.1 tr.2 * f tr.2) := by
  have hm : ∀ p ∈ witnesses A b a (k+1) 0, markFirst b p ∈ samples A b a k :=
    fun _ hp => markFirst_mem hv hb ha hne hp
  unfold hitSum hits
  rw [sum_fiberwise_of_maps_to hm,witnesses,sum_sigma]
  calc
    _ = ∑ m ∈ full A b a, (restorations A.card (k+1) (rowType b a m.1 m.2) m.1.card 0 *
        f m.1.card) := by
      exact sum_congr rfl fun m hm => by
        dsimp only
        rw [sum_const,smul_eq_mul,restored_card (mem_full.mp hm) hv hb ha hne]
    _ = _ := by
      refine (fullRank_sum hv hd hb ha hne
        (fun tr => restorations A.card (k+1) tr.1 tr.2 0 * f tr.2)).trans ?_
      exact sum_congr rfl fun tr ht => by rw [edgeChoices_eq ht]

def edgeCount (A : Finset G) (k : ℕ) (f : ℕ → ℕ) :=
  ∑ tr ∈ (ranks A.card).toFinset, fullCount A tr.1 tr.2 * (edgeChoices A.card k tr.1 tr.2 * f tr.2)

lemma edgeCount_eq (hv : UniqueSums A) (hd : Doubling A) (k : ℕ) (f : ℕ → ℕ) :
    cutSum A k (hitSum A k f) = edgeCount A k f := by
  rw [cutSum,edgeCount,← fullCount_sum A (fun tr => edgeChoices A.card k tr.1 tr.2 * f tr.2)]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  exact hitSum_eq hv hd hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 k f

omit [AddCommGroup G] in
lemma cutSum_add (A : Finset G) (k : ℕ) (f g : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => f b a S + g b a S) = cutSum A k f + cutSum A k g := by
  simp only [cutSum,sum_add_distrib]

omit [AddCommGroup G] in
lemma cutSum_mul (A : Finset G) (k c : ℕ) (f : G → G → Finset G → ℕ) :
    cutSum A k (fun b a S => c * f b a S) = c * cutSum A k f := by
  simp only [cutSum,mul_sum]

omit [AddCommGroup G] in
lemma cutSum_mono {f g : G → G → Finset G → ℕ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, ∀ S ∈ samples A b a k, f b a S ≤ g b a S) :
    cutSum A k f ≤ cutSum A k g := by
  unfold cutSum
  exact sum_le_sum fun b hb => sum_le_sum fun a ha => sum_le_sum (h b hb a ha)

theorem complement_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    sampleSize A.card k ≤ unusedNum A k + unusedNum A (A.card-k) + edgeCount A k (fun _ => 1) := by
  rw [← total_samples hk hn,← unusedFlag_sum,← unusedFlag_sum,
    ← cutSum_complement hn.le,← edgeCount_eq hv hd,← cutSum_add,← cutSum_add]
  exact cutSum_mono fun b _ a ha _ hs =>
    complement_bound hv (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

theorem deletion_raw (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k) (hn : k < A.card) :
    (k-1)*unusedNum A k + edgeCount A k id ≤ (A.card-k)*unusedNum A (k-1) := by
  rw [← deletion_sum hk hn.le,← unusedFlag_sum,← edgeCount_eq hv hd,← cutSum_mul,← cutSum_add]
  exact cutSum_mono fun b hb a ha _ hs =>
    deletion_bound hv hb (mem_erase.mp ha).2 (mem_erase.mp ha).1 hs

end
end FormalLayers
end

section -- FormalLayers.LengthProfile
namespace FormalLayers
open Finset
noncomputable section

lemma pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n := by
  rw [pairs_eq]
  exact Nat.choose_pos hn

end
end FormalLayers
end

section -- FormalLayers.Normalize
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)

lemma freqZ_val (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => (f a b:ℝ)) =
      (bucketSum A s f:ℝ) / N A.card := by
  simp only [freqZ,withLayers,zValue,bucketSum,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]

lemma exchangeMoment_val (hn : 2 ≤ A.card) (s i : ℕ) :
    exchangeMoment A.card (withLayers A x) s i =
      (↑(∑ tr ∈ (ranks A.card).toFinset,
        fullCount A tr.1 tr.2 * restorations A.card s tr.1 tr.2 i):ℝ) / (2*N A.card) := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos hn
  have hN := N_pos A.card
  simp only [exchangeMoment,withLayers,exchangeMass,Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp

lemma edgeFreq_val (hk : 1 ≤ k) (hn : k < A.card) (f : ℕ → ℕ) :
    edgeFreq A.card (withLayers A x) k f = (edgeCount A k f:ℝ) / sampleSize A.card k := by
  have hp : (0:ℝ) < pairs A.card := by exact_mod_cast pairs_pos (show 2 ≤ A.card by omega)
  have hc : (0:ℝ) < (A.card-2).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ A.card-2 by omega)
  rw [sampleSize,← two_pairs]
  simp only [edgeFreq,withLayers,exchangeMass,edgeCount,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_ofNat,sum_div]
  refine sum_congr rfl fun tr _ => ?_
  field_simp

lemma vValue_scaled (hn : 0 < A.card) (s i : ℕ) :
    (A.card:ℝ) * vValue A s i = (vacancyNum A s i:ℝ) / N A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  rw [vValue]
  field_simp

lemma uValue_unit (hm : Fintype.card G < 2^A.card) (s : ℕ) : inUnit (uValue A s) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (repeated A s)).trans hm.le

lemma zValue_unit (hm : Fintype.card G < 2^A.card) (s i j : ℕ) : inUnit (zValue A s i j) := by
  refine ⟨div_nonneg (by positivity) (N_pos _).le,(div_le_one (N_pos _)).mpr ?_⟩
  unfold N
  exact_mod_cast (card_le_univ (bucket A s i j)).trans hm.le

lemma vValue_unit (hm : Fintype.card G < 2^A.card) (hn : 0 < A.card) (s i : ℕ) :
    inUnit (vValue A s i) := by
  have hN := N_pos A.card
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  unfold inUnit vValue
  refine ⟨by positivity,(div_le_one (mul_pos ha hN)).mpr ?_⟩
  unfold N
  exact_mod_cast (vacancy_le A s i).trans (Nat.mul_le_mul_left A.card hm.le)

omit [Fintype G] in
lemma qValue_unit (A : Finset G) (k : ℕ) : inUnit (qValue A k) := by
  unfold qValue
  split
  · rename_i h
    have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos h.1 h.2
    exact ⟨div_nonneg (by positivity) hc.le,(div_le_one hc).mpr (by
      exact_mod_cast unusedNum_le h.1 h.2)⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma normalized_opposite (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : s ≤ A.card) :
    uValue A s + uValue A (A.card-s) + ((A.card.choose s:ℝ)+1)/N A.card ≤ 1 := by
  rw [uValue,uValue,← add_div,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show (repeated A s).card + (repeated A (A.card-s)).card +
    (A.card.choose s + 1) ≤ 2^A.card by
      have hh := (opposite_card hv hs).trans_lt hm
      omega)

lemma normalized_middle (hv : UniqueSums A) (hm : Fintype.card G < 2^A.card)
    (hs : 2*s = A.card) (hpos : 0 < s) :
    2*uValue A s + ((A.card.choose s:ℝ)+2)/N A.card ≤ 1 := by
  rw [uValue,← mul_div_assoc,← add_div,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast (show 2*(repeated A s).card + (A.card.choose s + 2) ≤ 2^A.card by
    have hh := middle_card hv hm hs hpos
    omega)

lemma normalized_support (A : Finset G) (s : ℕ) :
    freqZ A.card (withLayers A x) s (fun _ _ => 1) ≤ uValue A s := by
  have h := freqZ_val x A s (fun _ _ => 1)
  simp only [Nat.cast_one] at h
  rw [h,uValue]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bucket_total A s) (N_pos _).le

lemma normalized_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun i _ => i) =
      (A.card:ℝ) * (A.card-1).choose (s-2) / N A.card := by
  rw [freqZ_val x A s (fun i _ => i),bucket_moment hv hd hs hs' _ rfl]
  have h := first_plain hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h,Nat.cast_mul]

lemma normalized_triple (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    freqZ A.card (withLayers A x) s (fun _ j => j) =
      (tripleCount A.card (s-2):ℝ) / N A.card := by
  rw [freqZ_val x A s (fun _ j => j),bucket_moment hv hd hs hs' _ rfl]
  have h := first_triple hv (s-2) (by omega)
  rw [Nat.sub_add_cancel hs] at h
  rw [h]

lemma normalized_second (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (i : ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => localMoment i a b) =
      exchangeMoment A.card (withLayers A x) s i := by
  rw [freqZ_val x A s (localMoment i),bucket_moment hv hd hs hs' _ (by
    simp [localMoment,pairs]),exchangeMoment_val x (hs.trans hs'),
    ← second_moments hv hd,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end
end FormalLayers
end

section -- FormalLayers.NormalizeUses
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)

lemma vacCost_eq (n : ℕ) (x : Var → ℝ) (s i : ℕ) :
    vacCost n x s i =
      freqZ n x s (fun a b => ↑(if a=i then minUsed s a b else 0)) -
      freqZ n x s (fun a _ => ↑(if a=i then n else 0)) := by
  unfold vacCost freqZ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1=i <;> simp [h,sub_mul]

lemma normalized_vacant (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (hi : 1 ≤ i) :
    (A.card:ℝ) * vValue A s i + vacCost A.card (withLayers A x) s i ≤ 0 := by
  rw [vValue_scaled (by omega),vacCost_eq,freqZ_val,freqZ_val,← add_sub_assoc,
    sub_nonpos,← add_div,div_le_div_iff_of_pos_right (N_pos _)]
  exact_mod_cast vacancy_bucket hv hd hs hs' hi

lemma normalized_growth (hv : UniqueSums A) (hs : 2 ≤ s) (hs' : s ≤ A.card) :
    uValue A (s-1) + ((A.card-1).choose (s-2):ℝ)/N A.card +
      (∑ i ∈ xSet A.card s, vValue A s i) ≤ uValue A s := by
  have hn : 0 < A.card := by omega
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn
  have h := growth_filtered hv hn (s-2) (xSet A.card s)
  rw [Nat.sub_add_cancel hs,show s-2+1=s-1 by omega] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,mul_add,mul_sum,uValue,uValue,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc]
  simp only [vValue_scaled hn,← sum_div,← add_div]
  rw [div_le_div_iff_of_pos_right (N_pos _)]
  exact_mod_cast h

lemma normalized_uses (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) :
    (∑ i ∈ xSet A.card s, (A.card:ℝ)*i*vValue A s i) =
      useScale A.card s * qValue A (s-1) := by
  have hn : 0 < A.card := by omega
  have h₁ : 1 ≤ s-1 := by omega
  have h₂ : s-1 < A.card := by omega
  have hc : (0:ℝ) < sampleSize A.card (s-1) := by exact_mod_cast sample_pos h₁ h₂
  have he : useScale A.card s = (sampleSize A.card (s-1):ℝ) / N A.card := by
    rw [useScale,sample_choose h₁ h₂,show s-1-1=s-2 by omega,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = (↑(∑ i ∈ xSet A.card s, i * vacancyNum A s i):ℝ) / N A.card := by
      rw [Nat.cast_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm (A.card:ℝ),mul_assoc,vValue_scaled hn,← mul_div_assoc,Nat.cast_mul]
    _ = _ := by
      rw [vacancy_weighted hv hd hs hs',he,qValue,if_pos ⟨h₁,h₂⟩]
      field_simp

lemma normalized_complement (hv : UniqueSums A) (hd : Doubling A) (hk : 1 ≤ k)
    (hn : k < A.card) :
    1 ≤ qValue A k + qValue A (A.card-k) +
      edgeFreq A.card (withLayers A x) k (fun _ => 1) := by
  have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos hk hn
  rw [edgeFreq_val x hk hn,qValue,qValue,if_pos ⟨hk,hn⟩,if_pos (by omega),
    sample_symm hk hn,← add_div,← add_div,one_le_div hc]
  exact_mod_cast complement_raw hv hd hk hn

lemma normalized_deletion (hv : UniqueSums A) (hd : Doubling A) (hk : 2 ≤ k)
    (hn : k < A.card) :
    ((k-1:ℕ):ℝ)*qValue A k + edgeFreq A.card (withLayers A x) k id ≤
      ((k-1:ℕ):ℝ)*qValue A (k-1) := by
  have hk' : 1 ≤ k := by omega
  have hc : (0:ℝ) < sampleSize A.card k := by exact_mod_cast sample_pos hk' hn
  have hp : (0:ℝ) < sampleSize A.card (k-1) := by
    exact_mod_cast sample_pos (show 1 ≤ k-1 by omega) (by omega : k-1 < A.card)
  have he : ((k-1:ℕ):ℝ)*qValue A (k-1) =
      ((A.card-k:ℕ):ℝ)*(unusedNum A (k-1):ℝ)/sampleSize A.card k := by
    rw [qValue,if_pos (by omega),← mul_div_assoc,div_eq_div_iff hp.ne' hc.ne']
    have hr : ((A.card-k:ℕ):ℝ)*(sampleSize A.card (k-1):ℝ) =
        ((k-1:ℕ):ℝ)*(sampleSize A.card k:ℝ) := by exact_mod_cast sample_ratio hk hn
    rw [mul_right_comm,mul_right_comm ((A.card-k:ℕ):ℝ),hr]
  rw [he,edgeFreq_val x hk' hn,qValue,if_pos ⟨hk',hn⟩,← mul_div_assoc,
    ← add_div,div_le_div_iff_of_pos_right hc]
  exact_mod_cast deletion_raw hv hd hk' hn

theorem concrete_lengths (hv : UniqueSums A) (hd : Doubling A) (hn : 6 ≤ A.card)
    (hm : Fintype.card G < 2^A.card) :
    LengthProfile A.card (withLayers A x) where
  uBounds := uValue_unit hm
  zBounds := zValue_unit hm
  vBounds := vValue_unit hm (by omega)
  qBounds := qValue_unit A
  opposite s hs := normalized_opposite hv hm
    (length_bounds hn (mem_filter.mp hs).1).2
  middle s hs e := normalized_middle hv hm e (by have := length_bounds hn hs; omega)
  support := fun s _ => normalized_support x A s
  plain s hs := normalized_plain x hv hd (length_bounds hn hs).1 (length_bounds hn hs).2
  triple s hs := normalized_triple x hv hd (length_bounds hn hs).1 (length_bounds hn hs).2
  moment s hs i _ := normalized_second x hv hd (length_bounds hn hs).1
    (length_bounds hn hs).2 i
  vacant s hs i hi := normalized_vacant x hv hd (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2 (xSet_iff.mp hi).1
  growth s hs := normalized_growth hv (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2
  uses s hs := normalized_uses hv hd (length_bounds hn (mem_filter.mp hs).1).1
    (length_bounds hn (mem_filter.mp hs).1).2
  complement k hk := by
    have hh := cut_bounds hn (mem_filter.mp hk).1
    exact normalized_complement x hv hd (by omega) (by omega)
  deletion k hk := by
    have hh := cut_bounds hn (mem_filter.mp hk).1
    exact normalized_deletion x hv hd hh.1 (by omega)

end
end FormalLayers
end

end Renneson

theorem solution : type_of% @Renneson.FormalLayers.concrete_lengths := @Renneson.FormalLayers.concrete_lengths
