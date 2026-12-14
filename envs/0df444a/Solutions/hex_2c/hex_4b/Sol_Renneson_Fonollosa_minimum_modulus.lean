-- Prove2me | solution 1 for Renneson.Fonollosa.minimum_modulus
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:49:02.297247+00:00
-- url     : https://prove2.me/submissions/8f57d757-5627-45a2-ad92-007392878d27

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
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_2f.hex_00.Thm_Renneson_Fonollosa_injective_classification
import Theorems.hex_f9.hex_d5.Thm_Renneson_Research_Modulus_Small_fifth_28
import Theorems.hex_f7.hex_73.Thm_Renneson_Research_Modulus_Small_fifth_30
import Theorems.hex_42.hex_7f.Thm_Renneson_Research_Modulus_Small_fifth_31
import Theorems.hex_ed.hex_77.Thm_Renneson_Research_Modulus_Small_five_labels_29
import Theorems.hex_8e.hex_b9.Thm_Renneson_Research_Modulus_Small_five_labels_A
import Theorems.hex_b3.hex_81.Thm_Renneson_Research_Modulus_Small_five_labels_B
import Theorems.hex_d0.hex_f4.Thm_Renneson_Research_Modulus_Small_five_labels_C
import Theorems.hex_35.hex_20.Thm_Renneson_Research_Modulus_Small_four_labels
import Theorems.hex_cd.hex_70.Thm_Renneson_Research_Modulus_Small_three_labels
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- Research
namespace Research

namespace Modulus
open Finset

def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)

def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

end Modulus
end Research
end

section -- ExchangePacking
namespace Research.Modulus
open Finset

/-- A word of the right size and sum is the original squarefree multiset. -/
theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

end Research.Modulus
end

section -- AntipodalTransfer
namespace Research.Modulus

/-- In a valid board a squarefree triple cannot be replaced by a repeated pair
and one other board label. -/
theorem triple_ne_repeated {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a b z x y : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    a+b+z ≠ x+x+y := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,z}
  let w : Multiset (ZMod N) := {x,x,y}
  have nd : v.Nodup := by simp [v, hab, haz, hbz]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have mem : ∀ p ∈ w, p ∈ A := by
    intro p hp
    simp [w] at hp
    rcases hp with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub mem (by simp [v,w])
    (by simpa [v,w,add_assoc] using eq.symm)
  have bad : w.Nodup := same ▸ nd
  simp [w] at bad

/-- A lifted quotient edge is forced in the presence of the pair a,a+h.
Here h is the involution, y is the chosen image of the split point, and z
is the predicted image of x. The premise says its quotient class is occupied. -/
theorem antipodal_edge_transfer {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a h x y z : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (ha : a ∈ A) (hb : a+h ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (edge : z=x+x-(a+a-y)) (occupied : z ∈ A ∨ z+h ∈ A) : z ∈ A := by
  rcases occupied with good | wrong
  · exact good
  by_contra absent
  have hab : a ≠ a+h := by intro e; exact hh (by simpa using e.symm)
  have invol : z+h+h=z := by rw [add_assoc,order,add_zero]
  have haz : a ≠ z+h := by
    intro e
    apply absent
    rwa [e,invol] at hb
  have hbz : a+h ≠ z+h := by
    intro e
    exact absent (add_right_cancel e ▸ ha)
  apply triple_ne_repeated hv ha hb wrong hx hy hab haz hbz
  calc
    a+(a+h)+(z+h) = (a+a+z)+(h+h) := by abel
    _ = x+x+y := by rw [order,add_zero,edge]; abel

/-- Every closed affine doubling map on a quotient with two-point fibers
lifts to a closed affine doubling map on a valid board containing a full fiber. -/
theorem affine_doubling_lifts {N : ℕ} {Q : Type*} [AddCommGroup Q]
    (π : ZMod N →+ Q) {A : Finset (ZMod N)} (hv : Valid A)
    {a h : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (kernel : ∀ t, π t=0 → t=0 ∨ t=h) (ha : a ∈ A) (hb : a+h ∈ A)
    {C : Q} (closed : ∀ x ∈ A, ∃ w ∈ A, π w=π x+π x-C) :
    ∃ c : ZMod N, π c=C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨y,hy,ey⟩ := closed a ha
  let c := a+a-y
  have ec : π c=C := by simp [c,map_sub,map_add,ey]
  refine ⟨c,ec,?_⟩
  intro x hx
  obtain ⟨w,hw,ew⟩ := closed x hx
  let z := x+x-c
  have ez : π z=π w := by simp [z,map_sub,map_add,ec,ew]
  have ek : π (w-z)=0 := by rw [map_sub,ez,sub_self]
  apply antipodal_edge_transfer hv hh order ha hb hx hy (z:=z) rfl
  rcases kernel (w-z) ek with e | e
  · exact Or.inl (sub_eq_zero.mp e ▸ hw)
  · have eq : w=z+h := by rw [add_comm]; exact (sub_eq_iff_eq_add).mp e
    exact Or.inr (eq ▸ hw)

end Research.Modulus
end

section -- BinaryOrbit
namespace Research.Modulus
open Finset

private theorem binary_difference_val {a b n M : ℕ} (hm : 2^(n-1) ≤ M) (hab : a < b) (hb : b < n) :
    ((2 : ZMod M)^b - 2^a).val = (2:ℕ)^b - 2^a := by
  have hba := Nat.pow_le_pow_right (n:=2) (by decide) hab.le
  have hbm := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ n-1 by omega)
  have hpos : 0 < (2:ℕ)^a := by positivity
  have hcast : ((2^b-2^a : ℕ) : ZMod M) = (2 : ZMod M)^b-2^a := by
    rw [Nat.cast_sub hba]; norm_num
  rw [←hcast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem binaryCoins_card_of_large {n M : ℕ} (hm : 2^(n-1) ≤ M) :
    (binaryCoins n M).card = n := by
  have diff {i j : ℕ} (hij : i<j) (hj : j<n) (he : (2 : ZMod M)^i=2^j) : False := by
    have hv := binary_difference_val hm hij hj
    rw [←he,sub_self] at hv
    simp only [ZMod.val_zero] at hv
    have hlt := Nat.pow_lt_pow_right (a:=2) (by decide) hij
    omega
  calc (binaryCoins n M).card = (range n).card := card_image_iff.mpr (by
         intro i hi j hj he
         rcases lt_trichotomy i j with hij|hij|hij
         · exact (diff hij (mem_range.mp hj) he).elim
         · exact hij
         · exact (diff hij (mem_range.mp hi) he.symm).elim)
       _ = n := card_range n

end Research.Modulus
end

section -- EndpointWitnesses
namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Every set bit encodes a reachable residue. Larger bit positions may
    represent a second lift of the same residue. -/
def shifts (mask : ℕ) : List (ZMod N) → ℕ
  | [] => 0
  | a :: rest => (mask <<< a.val) ||| (mask >>> (N-a.val)) ||| shifts mask rest

def layer (coins : List (ZMod N)) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts (layer coins k) coins

private theorem shifts_witness {mask i : ℕ} (coins : List (ZMod N))
    (hit : (shifts mask coins).testBit i = true) :
    ∃ a ∈ coins, ∃ j : ℕ, mask.testBit j = true ∧ a + (j : ZMod N) = (i : ZMod N) := by
  induction coins with
  | nil => simp [shifts] at hit
  | cons a rest ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with (⟨hle, h⟩ | h) | h
    · refine ⟨a, List.mem_cons_self, i-a.val, h, ?_⟩
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      abel
    · refine ⟨a, List.mem_cons_self, N-a.val+i, h, ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_zmod_val]
      simp
    · obtain ⟨b,hb,j,hj,he⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,j,hj,he⟩

/-- Every set bit, including one beyond the first period, has an actual word. -/
theorem layer_witness (coins : List (ZMod N)) (k i : ℕ)
    (hit : (layer coins k).testBit i = true) :
    ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = (i : ZMod N) := by
  induction k generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst i
    exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,j,hj,he⟩ := shifts_witness coins hit
    obtain ⟨w,hw,hm,hs⟩ := ih j hj
    exact ⟨a::w, by simp [hw], by simpa using And.intro ha hm, by simpa [hs] using he⟩

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

theorem subset_sum_floor {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) : 2^(A.card-1) ≤ M := by
  classical
  have bound := Finset.card_le_card_of_injOn (s:=(A.erase a).powerset) (t:=Finset.univ)
    _ (fun _ _ => Finset.mem_univ _) (anchored_sum_injective hv ha)
  simpa [Finset.card_erase_of_mem ha,ZMod.card] using bound

end Research.Modulus.Witness
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

/-- If a two-element fiber is contained in the board, deleting either
member leaves at most one label in every fiber. -/
theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible

/-- A projected inventory on representatives can be completed upstairs
by adding one copy of either member of the full fiber. Its multiplicity
at the deleted member then forces the right choice. -/
theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, if_neg (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)

/-- Projection with kernel of order two and a full fiber preserves
validity and decreases the cardinality by exactly one. -/
theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- The canonical reduction from modulus 2m to modulus m. -/
def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

/-- The only possible obstruction to injective doubling in a cyclic
group is its unique nonzero involution, including for odd moduli. -/
theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

/-- A board carrying a collision has even modulus. -/
theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩

theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]

theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)

theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩

theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- Every board containing an antipodal pair projects to a valid
board with precisely one fewer label. -/
theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht

/-- An affine doubling closure on the projected board lifts to an
affine closure on the entire original board, at a compatible center. -/
theorem fold_lifts_closure [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) {C : ZMod m}
    (closed : ∀ x ∈ A.image (foldMap m), x+x-C ∈ A.image (foldMap m)) :
    ∃ c : ZMod (2*m), foldMap m c = C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  apply affine_doubling_lifts (foldMap m).toAddMonoidHom hv half_ne_zero
    (half_add_half m) foldMap_kernel ha hb
  intro x hx
  exact mem_image.mp (closed _ (mem_image_of_mem _ hx))

end Cyclic
end Research.Modulus
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

/-- Affine changes of coordinates can be composed. -/
theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

/-- A unit of a cyclic quotient lifts to a unit, with no parity
assumption on the quotient modulus. -/
theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩

/-- Any affine normalization of a quotient can be induced by an
affine normalization of the original set. -/
theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]

end Research.Modulus
end

section -- FormalReduction.Terminal
namespace Research.Modulus
open Finset

variable {N m : ℕ}

theorem lift_nonzero_involution [NeZero m] {x : ZMod (2*m)}
    (nonzero : foldMap m x ≠ 0) (order : foldMap m x + foldMap m x = 0) :
    x+x = (m : ZMod (2*m)) := by
  apply (foldMap_kernel (x+x) (by rwa [map_add])).resolve_left
  exact fun e => nonzero ((foldMap_eq_zero_iff x).mpr e)

/-- Replacing a squarefree four-letter subset by two doubled
labels contradicts validity, even if the replacing labels coincide. -/
theorem four_ne_double_double {A : Finset (ZMod N)} (hv : Valid A)
    {a b c d x y : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hx : x ∈ A) (hy : y ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a+b+c+d ≠ x+x+(y+y) := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,c,d}
  let w : Multiset (ZMod N) := {x,x,y,y}
  have nd : v.Nodup := by simp [v,hab,hac,had,hbc,hbd,hcd]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have within : ∀ z ∈ w, z ∈ A := by
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub within (by simp [v,w])
    (by simpa [w,v,add_assoc] using eq.symm)
  have impossible : w.Nodup := same ▸ nd
  simp [w] at impossible

/-- Two of at least three edges have the same error in the
two-element kernel. -/
theorem fold_error_collision [NeZero m] {C : Finset (ZMod m)} (size : 3 ≤ C.card)
    (d : ZMod m → ZMod (2*m)) (hd : ∀ x ∈ C, foldMap m (d x) = 0) :
    ∃ x ∈ C, ∃ y ∈ C, d x = d y ∧ x ≠ y := by
  by_contra! h
  have inj : Set.InjOn d ↑C := fun x hx y hy => h x hx y hy
  have sub : C.image d ⊆ {0,(m : ZMod (2*m))} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa using foldMap_kernel _ (hd x hx)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have le : ({0, (m : ZMod (2*m))} : Finset _).card ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  omega

/-- Splitting the involution would allow two cycle edges with
equal errors to replace two deleted antipodes. -/
theorem no_split_involution [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    (nonzero : foldMap m a ≠ 0) (order : foldMap m a + foldMap m a = 0)
    {C : Finset (ZMod m)} (outside : foldMap m a ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  have lifts : ∀ x ∈ C, ∃ y ∈ A, foldMap m y = x := fun _ hx => mem_image.mp (covered hx)
  choose! f hf he using lifts
  have closed (x) (hx : x ∈ C) : x+x ∈ C :=
    cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have inj : Set.InjOn (fun x : ZMod m => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  let d := fun x => f x + f x - f (x+x)
  have err (x) (hx : x ∈ C) : foldMap m (d x) = 0 := by
    rw [show d x = f x + f x - f (x+x) from rfl, map_sub, map_add,
      he x hx, he _ (closed x hx), sub_self]
  obtain ⟨x,hx,y,hy,eq,ne⟩ := fold_error_collision size d err
  have collide : d x + d y = 0 := by
    rw [eq]
    exact (foldMap_eq_zero_iff _).mp (err y hy)
  have no (z) (hz : z ∈ C) : a ≠ f z ∧ a+m ≠ f z := by
    constructor
    · intro h
      exact outside (by rwa [h,he z hz])
    · intro h
      have eq := congrArg (foldMap m) h
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he z hz] at eq
      exact outside (eq.symm ▸ hz)
  have hxy : f (x+x) ≠ f (y+y) := by
    intro h
    have eq := congrArg (foldMap m) h
    rw [he _ (closed x hx), he _ (closed y hy)] at eq
    exact ne (inj hx hy eq)
  have dz : a+(a+m) = 0 := by
    rw [← add_assoc, lift_nonzero_involution nonzero order, half_add_half]
  apply four_ne_double_double hv ha hb (hf _ (closed x hx)) (hf _ (closed y hy))
    (hf x hx) (hf y hy) (by simpa using (half_ne_zero (m := m)))
    (no _ (closed x hx)).1 (no _ (closed y hy)).1
    (no _ (closed x hx)).2 (no _ (closed y hy)).2 hxy
  dsimp only [d] at collide
  rw [dz,zero_add]
  linear_combination -collide

/-- The sum of a union of affine doubling cycles is its size times
the center. This identity does not require the center to vanish. -/
theorem affine_cycle_sum {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D) :
    D.val.sum = D.card • c := by
  let f := fun x => x+x-c
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [show D.image f = D from cycle])
  have e := congrArg (fun Z : Finset (ZMod N) => ∑ x ∈ Z, x) (show D.image f = D from cycle)
  rw [sum_image inj] at e
  simp only [f, sum_sub_distrib, sum_add_distrib, sum_const] at e
  have val : D.val.sum = ∑ x ∈ D, x := by
    change _ = (D.val.map id).sum
    rw [Multiset.map_id]
  rw [val]
  exact add_left_cancel (sub_eq_iff_eq_add.mp e)

/-- Repeatedly split a label along an affine doubling cycle. Each
split increases the length by one and the sum by the center. -/
theorem affine_cycle_word {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D)
    {y : ZMod N} (hy : y ∈ D) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ D) ∧ w.card = k+1 ∧ w.sum = y + k • c := by
  induction k generalizing y with
  | zero => exact ⟨{y},by simpa,by simp,by simp⟩
  | succ k ih =>
    have hy' : y ∈ D.image (fun x => x+x-c) := by rwa [cycle]
    obtain ⟨x,hx,e⟩ := mem_image.mp hy'
    obtain ⟨w,within,len,total⟩ := ih hx
    refine ⟨x ::ₘ w,?_,by rw [Multiset.card_cons,len],?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact within z hz
    · rw [Multiset.sum_cons,total,add_nsmul,one_nsmul,← e]
      abel

/-- An affine doubling cycle with one opposite point and a separate
lift of the quotient involution supplies a repeated rival. -/
theorem affine_cycle_obstruction {A D : Finset (ZMod N)} {h c y t : ZMod N}
    (hv : Valid A) (inside : D ⊆ A) (size : 3 ≤ D.card)
    (cycle : D.image (fun x => x+x-c) = D) (order : c+c = 0)
    (hy : y ∈ D) (opp : y+h ∈ A) (out : y+h ∉ D)
    (ht : t ∈ A) (tout : t ∉ D) (diff : t ≠ y+h) (dt : t+t = h) : False := by
  let k := D.card - 2
  obtain ⟨w,hw,len,sum⟩ := affine_cycle_word cycle hy k
  have sk : D.val.sum = k • c := by
    rw [affine_cycle_sum cycle]
    calc
      D.card • c = (k+2) • c := by rw [show k+2 = D.card from Nat.sub_add_cancel (by omega)]
      _ = k • c := by rw [add_nsmul,two_nsmul,order,add_zero]
  let v := t ::ₘ (y+h) ::ₘ D.val
  let W := t ::ₘ t ::ₘ t ::ₘ w
  have nd : v.Nodup := by simp [v, diff, tout, out,D.nodup]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    simp only [v, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ht
    · exact opp
    · exact inside hx
  have within : ∀ x ∈ W, x ∈ A := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | hx
    · exact ht
    · exact inside (hw _ hx)
  have length : W.card = v.card := by
    simp only [W,v,Multiset.card_cons,len]
    change k+1+1+1+1 = D.card+1+1
    dsimp [k]
    omega
  have weight : W.sum = v.sum := by
    simp only [W,v,Multiset.sum_cons,sum,sk,← dt]
    abel
  have same := subword_eq_of_valid hv sub within length weight
  have impossible : W.Nodup := same ▸ nd
  simp [W] at impossible
/-- Restricting a valid board preserves validity. -/
theorem valid_restrict {A B : Finset (ZMod N)} (hv : Valid A) (sub : B ⊆ A) :
    Valid B := by
  intro f len total x hx
  let g := fun y => if y ∈ B then f y else 1
  have length : (∑ y ∈ A, g y) = A.card := by
    have one : (∑ y ∈ A \ B, g y) = (A \ B).card := by
      exact (sum_congr rfl fun y hy => if_neg (mem_sdiff.mp hy).2).trans (by simp)
    have inside : (∑ y ∈ B, g y) = B.card :=
      (sum_congr rfl fun y hy => if_pos hy).trans len
    rw [← sum_sdiff sub,one,inside,card_sdiff_add_card_eq_card sub]
  have sums : (∑ y ∈ A, g y • y) = ∑ y ∈ A, y := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := fun z => z)]
    congr 1
    · exact sum_congr rfl fun y hy => by rw [show g y = 1 from if_neg (mem_sdiff.mp hy).2,one_smul]
    · rw [← total]
      exact sum_congr rfl fun y hy => by rw [show g y = f y from if_pos hy]
  simpa [g,hx] using hv g length sums x (sub hx)

/-- Restrict the lift to the full fibers above a stable set C. Its
first affine doubling image D is stable and maps bijectively to C. -/
theorem lift_partial_cycle [NeZero m] {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {C : Finset (ZMod m)} (mem : foldMap m a ∈ C)
    (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) :
    ∃ (c : ZMod (2*m)) (D : Finset (ZMod (2*m))), c+c = 0 ∧
      D ⊆ A ∧ D.image (fun x => x+x-c) = D ∧ D.image (foldMap m) = C ∧
        Set.InjOn (foldMap m) ↑D := by
  let E := A.filter (fun x => foldMap m x ∈ C)
  have EA : E ⊆ A := filter_subset _ _
  have proj : E.image (foldMap m) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (covered hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have hn : ¬ DoubleInj E := by
    have a1 : a ∈ E := mem_filter.mpr ⟨ha,mem⟩
    have a2 : a+m ∈ E := mem_filter.mpr ⟨hb,by simp [mem]⟩
    intro h
    apply half_ne_zero (m := m)
    have he : a+m = a := h a2 a1 ((foldMap_eq_iff _ _).mp (by simp))
    exact add_left_cancel (he.trans (add_zero _).symm)
  have closed : ∀ x ∈ E.image (foldMap m), x+x-0 ∈ E.image (foldMap m) := by
    rw [proj]
    intro x hx
    rw [sub_zero]
    exact cycle ▸ mem_image_of_mem (fun z => z+z) hx
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure (valid_restrict hv EA) hn closed
  let f := fun x => x+x-c
  let D := E.image f
  have de : D ⊆ E := image_subset_iff.mpr stable
  have dp : D.image (foldMap m) = C := by
    calc
      D.image (foldMap m) = (E.image (foldMap m)).image (fun x => x+x) := by
        dsimp only [D]
        rw [image_image,image_image]
        congr 1
        funext x
        simp [f,map_sub,map_add,hc]
      _ = C := by rw [proj,cycle]
  have perm : D.image f = D := by
    apply Subset.antisymm (image_mono f de)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have inD : foldMap m x ∈ D.image (foldMap m) := by
      rw [dp, ← proj]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := mem_image.mp inD
    exact mem_image.mpr ⟨y,hy,congrArg (· - c) ((foldMap_eq_iff _ _).mp he)⟩
  refine ⟨c,D,(foldMap_eq_zero_iff c).mp hc,de.trans EA,perm,dp,?_⟩
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [perm])
  intro x hx y hy he
  exact inj hx hy (congrArg (· - c) ((foldMap_eq_iff x y).mp he))

/-- If the split label belongs to the cycle, the stable affine lift
contains a spare opposite point. This rules out a separate involution. -/
theorem no_split_cycle [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {t : ZMod (2*m)} (ht : t ∈ A)
    (nonzero : foldMap m t ≠ 0) (order : foldMap m t + foldMap m t = 0)
    {C : Finset (ZMod m)} (outside : foldMap m t ∉ C)
    (mem : foldMap m a ∈ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  obtain ⟨c,D,hc,inside,stable,proj,inj⟩ := lift_partial_cycle hv ha hb mem cycle covered
  have mem' : foldMap m a ∈ D.image (foldMap m) := by rwa [proj]
  obtain ⟨y,hy,he⟩ := mem_image.mp mem'
  have alt : y+m ∈ A := by
    rcases foldMap_kernel (y-a) (by rw [map_sub,he,sub_self]) with e | e
    · rwa [sub_eq_zero.mp e]
    · rw [sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]
      exact ha
  have ye : foldMap m (y+m) = foldMap m a := by rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he]
  have yout : y+m ∉ D := by
    intro yin
    have h : y+m = y := inj yin hy (ye.trans he.symm)
    exact half_ne_zero (m := m) (add_left_cancel (h.trans (add_zero _).symm))
  have tout : t ∉ D := fun h => outside (proj ▸ mem_image_of_mem (foldMap m) h)
  have diff : t ≠ y+m := fun h => outside (by rwa [h,ye])
  have card : C.card = D.card := by rw [← proj, card_image_of_injOn inj]
  exact affine_cycle_obstruction hv inside (by omega) stable hc hy alt yout ht tout diff
    (lift_nonzero_involution nonzero order)

/-- General terminality. The only hypotheses on the projected cycle
are closure under doubling as a permutation and cardinality at least
three. Neither the binary modulus nor an upper bound is needed. -/
theorem cycle_involution_terminal [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A) (hn : ¬ DoubleInj A)
    {t : ZMod m} (nonzero : t ≠ 0) (order : t+t = 0)
    {C : Finset (ZMod m)} (outside : t ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (proj : A.image (foldMap m) = insert t C) : False := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  have covered : C ⊆ A.image (foldMap m) := by rw [proj]; exact subset_insert _ _
  have inBase : foldMap m a ∈ insert t C := proj ▸ mem_image_of_mem _ ha
  rcases mem_insert.mp inBase with e | e
  · subst t
    exact no_split_involution hv ha hb nonzero order outside size cycle covered
  · have tin : t ∈ A.image (foldMap m) := by rw [proj]; exact mem_insert_self _ _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp tin
    exact no_split_cycle hv ha hb hu nonzero order outside e size cycle covered
end Research.Modulus
end

section -- FormalReduction.BinaryLift
namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

theorem binary_wrap (eq : m + 2^j = 2^r) :
    (2 : ZMod m)^r = 2^j := by
  have he := congrArg (fun k : ℕ => (k : ZMod m)) eq
  simpa using he.symm

theorem binary_closed (eq : m + 2^j = 2^r) (hj : j < r) :
    ∀ x ∈ binaryCoins r m, x+x-0 ∈ binaryCoins r m := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [sub_zero, ← two_mul, ← pow_succ']
  apply mem_binaryCoins.mpr
  by_cases h : i+1 = r
  · exact ⟨j,hj,by rw [h,binary_wrap eq]⟩
  · exact ⟨i+1,by omega,rfl⟩

/-- A unit in the quotient lifts to a unit if multiplication by the
chosen representative fixes the nonzero kernel element. -/
theorem isUnit_of_foldMap [NeZero m] {x : ZMod (2*m)}
    (hu : IsUnit (foldMap m x)) (h : x*(m : ZMod (2*m)) = m) : IsUnit x := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) v
  have hk : foldMap m (x*V-1) = 0 := by
    rw [map_sub,map_mul,map_one,sub_eq_zero]
    exact hv
  apply isUnit_iff_exists_inv.mpr
  rcases foldMap_kernel _ hk with e | e
  · exact ⟨V,sub_eq_zero.mp e⟩
  · exact ⟨V+m, by rw [mul_add,h,sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]⟩

theorem half_mul_two_pow (m k : ℕ) (hk : 0 < k) :
    (m : ZMod (2*m)) * 2^k = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ', ← mul_assoc, mul_two, half_add_half, zero_mul]

theorem half_square (eq : m + 2^j = 2^r) (hj : j < r) :
    (m : ZMod (2*m))*m = if j = 0 then (m : ZMod (2*m)) else 0 := by
  have rel : (m : ZMod (2*m)) + 2^j = 2^r := by
    simpa using congrArg (fun k : ℕ => (k : ZMod (2*m))) eq
  have hz : (m : ZMod (2*m))*m + m*2^j = 0 := by
    rw [← mul_add, rel, half_mul_two_pow m r (by omega)]
  by_cases h : j = 0
  · rw [if_pos h]
    apply add_right_cancel (b := (m : ZMod (2*m)))
    rw [half_add_half]
    simpa [h] using hz
  · rw [if_neg h]
    rwa [half_mul_two_pow m j (by omega), add_zero] at hz

/-- At an odd Mersenne base, the projection is a cycle. A label
outside the doubled image must be the other lift of a cycle member. -/
theorem unit_in_cycle_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) (eq : m + 2^0 = 2^r) (hr : 0 < r)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  let D := fun x : ZMod (2*m) => x+x
  have outside : ¬ A ⊆ A.image D := by
    intro sub
    apply h
    exact card_image_iff.mp (le_antisymm card_image_le (card_le_card sub))
  obtain ⟨x,hx,hout⟩ := not_subset.mp outside
  have xmem : foldMap m x ∈ binaryCoins r m := proj ▸ mem_image_of_mem _ hx
  obtain ⟨i,hi,hxval⟩ := mem_binaryCoins.mp xmem
  have cycle := binary_wrap eq
  rw [pow_zero] at cycle
  have hunit : IsUnit (2 : ZMod m) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [hk,pow_succ'] at cycle
    exact isUnit_iff_exists_inv.mpr ⟨_,cycle⟩
  obtain ⟨k,hk,pre⟩ : ∃ k < r, (2 : ZMod m)^(k+1) = foldMap m x := by
    cases i with
    | zero => exact ⟨r-1,by omega,by rw [show r-1+1 = r by omega, cycle, ← hxval, pow_zero]⟩
    | succ i => exact ⟨i,by omega,hxval⟩
  have inBase : (2 : ZMod m)^k ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨k,hk,rfl⟩
  obtain ⟨y,hy,hyval⟩ := mem_image.mp inBase
  have kernel : foldMap m (x - (y+y)) = 0 := by
    rw [map_sub, map_add, hyval, ← two_mul, ← pow_succ', pre, sub_self]
  have alt : x - (y+y) = (m : ZMod (2*m)) := by
    rcases foldMap_kernel _ kernel with e | e
    · exact (hout (mem_image.mpr ⟨y,hy,(sub_eq_zero.mp e).symm⟩)).elim
    · exact e
  refine ⟨x,hx,isUnit_of_foldMap ?_ ?_⟩
  · rw [← hxval]
    exact hunit.pow i
  · rw [sub_eq_iff_eq_add.mp alt, add_mul, half_square eq hr, if_pos rfl,
      ← two_mul y, mul_comm (2 : ZMod (2*m)) y, mul_assoc, two_mul (m : ZMod (2*m)), half_add_half,
      mul_zero, add_zero]

/-- At an even base, either lift of the initial label 1 is a unit. -/
theorem unit_in_even_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (eq : m + 2^j = 2^r) (hj : j < r) (hj0 : j ≠ 0)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  have one : (1 : ZMod m) ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨0,by omega,pow_zero _⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp one
  have kernel : foldMap m (x-1) = 0 := by rw [map_sub,he,map_one,sub_self]
  refine ⟨x,hx,isUnit_of_foldMap (by rw [he]; exact isUnit_one) ?_⟩
  rcases foldMap_kernel _ kernel with e | e
  · rw [sub_eq_zero.mp e, one_mul]
  · rw [sub_eq_iff_eq_add.mp e, add_mul, one_mul, half_square eq hj, if_neg hj0, zero_add]

/-- A closed board containing a unit contains its entire binary
path. At large modulus the first n labels already have full cardinality. -/
theorem affine_binary_of_unit_closed {A : Finset (ZMod N)}
    (large : 2^(r-1) ≤ N) (size : A.card = r)
    (unit : ∃ x ∈ A, IsUnit x)
    (closed : ∀ x ∈ A, x+x ∈ A) :
    AffineEquivalent (binaryCoins r N) A := by
  obtain ⟨u,hu,unit⟩ := unit
  have iter (i : ℕ) : u*2^i ∈ A := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_two]
      exact closed _ ih
  refine ⟨u,0,unit,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp hx
    simpa using iter i
  · rw [card_image_of_injective _ (affine_injective unit 0), binaryCoins_card_of_large large,size]

/-- Translating by the lifted center preserves the projected board
and makes its lifted affine doubling map ordinary doubling. -/
theorem normalize_closed_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A)
    (closed : ∀ x ∈ A.image (foldMap m), x+x-0 ∈ A.image (foldMap m)) :
    ∃ B, AffineEquivalent A B ∧ B.image (foldMap m) = A.image (foldMap m) ∧
      ∀ x ∈ B, x+x ∈ B := by
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure hv hn closed
  let f := fun x : ZMod (2*m) => x-c
  refine ⟨A.image f, ⟨1,-c,isUnit_one,by simp [f,sub_eq_add_neg]⟩, ?_, ?_⟩
  · rw [image_image]
    congr 1
    funext x
    simp [f,map_sub,hc]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,stable x hx,by dsimp [f]; abel⟩

theorem large_doubled_modulus (eq : m + 2^j = 2^r) (hj : j < r) :
    2^((r+1)-1) ≤ 2*m := by
  have sub : 2^(j+1) ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ] at sub
  rw [Nat.add_sub_cancel]
  omega

/-- A valid antipodal lift of a binary board is again binary.
The assumed relation m + 2^j = 2^r and j < r suffice here. The
additional bound on the deficit is a consequence of validity. -/
theorem binary_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) := by
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left m 2) down
  change A'.image (foldMap m) = binaryCoins r m at proj
  have hn : ¬ DoubleInj A' := by
    intro hd
    have inj : Set.InjOn (foldMap m) ↑A' := by
      intro x hx y hy he
      exact hd hx hy ((foldMap_eq_iff x y).mp he)
    have less : (A'.image (foldMap m)).card ≤ r := by
      rw [proj]
      exact le_trans card_image_le (le_of_eq (card_range _))
    rw [card_image_of_injOn inj, ← ae.card_eq, size] at less
    omega
  have closed : ∀ x ∈ A'.image (foldMap m), x+x-0 ∈ A'.image (foldMap m) := by
    rw [proj]
    exact binary_closed eq hj
  obtain ⟨B,be,proj',stable⟩ := normalize_closed_lift (ae.valid hv) hn closed
  have hunit : ∃ x ∈ B, IsUnit x := by
    by_cases h : j = 0
    · subst j
      exact unit_in_cycle_lift (fun b => hn (be.symm.doubleInj b)) eq hj (proj'.trans proj)
    · exact unit_in_even_lift eq hj h (proj'.trans proj)
  have size' : B.card = r+1 := by rw [← be.card_eq, ← ae.card_eq, size]
  have final := affine_binary_of_unit_closed (large_doubled_modulus eq hj) size' hunit stable
  exact (ae.trans be).trans final.symm
end Research.Modulus
end

section -- FormalReduction.Deficit
namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

theorem powers_sum_add_one (R : Type*) [CommSemiring R] (k : ℕ) :
    (∑ i ∈ range k, (2 : R)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,mul_two]

/-- Every length between the initial number of distinct powers and
the all-ones length can realize the same positive integer target. -/
theorem binary_target_word (low : j ≤ n) (high : n < 2^j) :
    ∃ w : Multiset ℕ, w.card = n ∧ w.sum + 1 = 2^j ∧
        ∀ x ∈ w, ∃ i < j, 2^i = x := by
  induction n, low using Nat.le_induction with
  | base =>
    refine ⟨(range j).val.map (fun i => 2^i), ?_, ?_, ?_⟩
    · rw [Multiset.card_map]
      exact card_range _
    · exact powers_sum_add_one ℕ j
    · intro x hx
      obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp hx
      exact ⟨i,mem_range.mp hi,he⟩
  | succ n _ ih =>
    obtain ⟨w, size, total, support⟩ := ih (by omega)
    have h : ∃ x ∈ w, x ≠ 1 := by
      by_contra! h
      have allOnes (v : Multiset ℕ) (ones : ∀ x ∈ v, x = 1) : v.sum = v.card := by
        induction v using Multiset.induction_on with
        | empty => simp
        | @cons x v ih =>
          have e := ones x (Multiset.mem_cons_self _ _)
          have v1 := ih (fun y hy => ones y (Multiset.mem_cons_of_mem hy))
          rw [Multiset.sum_cons, Multiset.card_cons, v1, e, Nat.add_comm]
      have := allOnes w h
      omega
    obtain ⟨x,hx,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := support x hx
    cases i with
    | zero => exact (hne rfl).elim
    | succ i =>
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
      refine ⟨2^i ::ₘ 2^i ::ₘ v,?_,?_,?_⟩
      · simp only [Multiset.card_cons] at size ⊢
        omega
      · rw [Multiset.sum_cons, pow_succ] at total
        simp only [Multiset.sum_cons]
        omega
      · intro x hx
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
        · exact support _ (Multiset.mem_cons_of_mem hx)

/-- Sum of the distinct binary labels in the cyclic group. -/
theorem binary_sum_add_one (large : 2^(n-1) ≤ N) :
    (binaryCoins n N).val.sum + 1 = (2 : ZMod N)^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) := by
    apply card_image_iff.mp
    exact (binaryCoins_card_of_large large).trans (card_range _).symm
  have s : (binaryCoins n N).val.sum = ∑ x ∈ binaryCoins n N, x := by
    change _ = ((binaryCoins n N).val.map id).sum
    rw [Multiset.map_id]
  rw [s,binaryCoins,sum_image inj]
  exact powers_sum_add_one (ZMod N) n

theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

/-- At modulus 2^n-2^j with j < n, validity of the binary labels
forces the sharp numerical condition 2^j ≤ n. -/
theorem valid_binary_deficit (eq : N + 2^j = 2^n) (hj : j < n)
    (hv : Valid (binaryCoins n N)) : 2^j ≤ n := by
  by_contra! high
  have large := large_binary_modulus eq hj
  have card := binaryCoins_card_of_large large
  obtain ⟨w,size,total,support⟩ := binary_target_word hj.le high
  let v : Multiset (ZMod N) := w.map (↑)
  have short : ∀ y ∈ v, y ∈ binaryCoins j N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := support x hx
    exact mem_binaryCoins.mpr ⟨i,hi,by simp⟩
  have within : ∀ y ∈ v, y ∈ binaryCoins n N := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_binaryCoins.mp (short y hy)
    exact mem_binaryCoins.mpr ⟨i,hi.trans hj,e⟩
  have len : v.card = (binaryCoins n N).card := by simp [v,size,card]
  have sums : v.sum = (binaryCoins n N).val.sum := by
    apply add_right_cancel (b := (1 : ZMod N))
    rw [binary_sum_add_one large, binary_wrap eq]
    simpa [v] using congrArg (fun k : ℕ => (k : ZMod N)) total
  have same := word_eq_of_valid hv within len sums
  have sub : binaryCoins n N ⊆ binaryCoins j N := by
    intro x hx
    apply short
    rw [same]
    exact hx
  have bound : (binaryCoins j N).card ≤ j :=
    le_trans card_image_le (le_of_eq (card_range _))
  have := card_le_card sub
  omega

/-- Combining the structural result with the sharp deficit bound. -/
theorem binary_lift_with_deficit [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) ∧
      2*m + 2^(j+1) = 2^(r+1) ∧ 2^(j+1) ≤ r+1 := by
  have lifted := binary_lift hv size eq hj down
  have next : 2*m + 2^(j+1) = 2^(r+1) := by
    rw [pow_succ, pow_succ]
    omega
  exact ⟨lifted, next, valid_binary_deficit next (Nat.succ_lt_succ hj) (lifted.valid hv)⟩

end Research.Modulus
end

section -- FormalReduction.EvenCycle
namespace Research.Modulus
open Finset

variable {N h r : ℕ}

theorem mem_evenCycle {x : ZMod N} :
    x ∈ evenCycle r N ↔ ∃ i < r, (2 : ZMod N)^(i+1) = x := by
  simp [evenCycle,binaryCoins,mem_image,pow_succ']

theorem evenCycle_card (large : 2^r ≤ N) : (evenCycle r N).card = r := by
  have large' : 2^((r+1)-1) ≤ N := by simpa
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range (r+1)) :=
    card_image_iff.mp ((binaryCoins_card_of_large large').trans (card_range _).symm)
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  rw [e, card_image_of_injOn,card_range]
  intro i hi j hj he
  exact Nat.succ.inj (inj (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
                            (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))) he)

theorem evenCycle_stable (eq : N + 2 = 2^(r+1)) (hr : 0 < r) :
    (evenCycle r N).image (fun x => x+x) = evenCycle r N := by
  have wrap : (2 : ZMod N)^(r+1) = 2 := by
    simpa using binary_wrap (m := N) (j := 1) (r := r+1) (by simpa)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
  cases i with
  | zero =>
    have last : (2 : ZMod N)^r ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨r-1,by omega,by rw [Nat.sub_add_cancel hr]⟩
    exact mem_image.mpr ⟨_,last,by rw [← two_mul, ← pow_succ',wrap,pow_one]⟩
  | succ i =>
    have prev : (2 : ZMod N)^(i+1) ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨i,by omega,rfl⟩
    exact mem_image.mpr ⟨_,prev,by rw [← two_mul, ← pow_succ']⟩

theorem involution_outside_stable {C : Finset (ZMod N)}
    (cycle : C.image (fun x => x+x) = C)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0) : t ∉ C := by
  intro ht
  have z : (0 : ZMod N) ∈ C := by
    rw [← cycle]
    exact mem_image.mpr ⟨t,ht,order⟩
  have inj : Set.InjOn (fun x : ZMod N => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  exact hn (inj ht z (by simpa))

/-- The downstairs cycle at modulus 2h, h+1 = 2^r, with the
involution inserted, is terminal even after an affine change. -/
theorem even_exception_terminal [NeZero h]
    {A : Finset (ZMod (2*(2*h)))} (hv : Valid A) (hn : ¬ DoubleInj A)
    (eq : h+1 = 2^r) (hr : 3 ≤ r)
    (down : AffineEquivalent (A.image (foldMap (2*h)))
      (insert (h : ZMod (2*h)) (evenCycle r (2*h)))) : False := by
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have large : 2^r ≤ 2*h := by have := NeZero.pos h; omega
  have stable := evenCycle_stable mod (by omega)
  have out := involution_outside_stable stable (half_add_half h) half_ne_zero
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left (2*h) 2) down
  exact cycle_involution_terminal (ae.valid hv) (fun hd => hn (ae.symm.doubleInj hd))
    half_ne_zero (half_add_half h) out (by rw [evenCycle_card large]; exact hr) stable proj

end Research.Modulus
end

section -- FormalReduction.Reduction
namespace Research.Modulus
open Finset

/-- A board equivalent to the first n powers at binary deficit 2^j. -/
def BinaryForm {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ j : ℕ, j < A.card ∧ N + 2^j = 2^A.card ∧ 2^j ≤ A.card ∧
    AffineEquivalent A (binaryCoins A.card N)

/-- Exactly the small-size consequences needed by the induction.
In the second line only boards with a valid six-label lift are tested. -/
def SmallReduction : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 2 ≤ A.card → A.card ≤ 5 →
    N < 2^A.card → Valid A → threshold A.card ≤ N) ∧
  (∀ (m : ℕ) (A : Finset (ZMod (2*m))), 0 < m → m < 32 → A.card = 6 →
    Valid A → ¬ DoubleInj A → BinaryForm (A.image (foldMap m)))

/-- If the projected board has either classified form then the
lift is binary. The exceptional alternative is terminal. -/
theorem classified_lift {m : ℕ} [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A) (size : 6 ≤ A.card)
    (down : BinaryForm (A.image (foldMap m)) ∨ EvenException (A.image (foldMap m))) :
    BinaryForm A := by
  obtain ⟨_,card⟩ := fold_preserves hv hn
  rcases down with ⟨j,hj,eq,_,aff⟩ | ⟨_,h,rfl,eq,aff⟩
  · obtain ⟨lifted,mod,bound⟩ := binary_lift_with_deficit hv card.symm eq hj aff
    refine ⟨j+1,by omega,?_,by omega,?_⟩
    · rwa [← card]
    · rwa [← card]
  · have hh := NeZero.pos (2*h)
    have : NeZero h := ⟨by omega⟩
    exact (even_exception_terminal hv hn eq (by omega) aff).elim

/-- Descent from any size at least six to the injective cases
and the small boundary. The last lift cannot pass through an
exceptional cycle. -/
theorem classification_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) {N : ℕ} {A : Finset (ZMod N)}
    (hN : 0 < N) (size : 6 ≤ A.card) (short : N < 2^A.card)
    (hv : Valid A) : BinaryForm A ∨ EvenException A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases inj : DoubleInj A
    · rcases base N A hN size short hv inj with ⟨mod,aff⟩ | exc
      · exact Or.inl ⟨0,by omega,by simpa,by rw [pow_zero]; omega,aff⟩
      · exact Or.inr exc
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj inj
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨vb,card⟩ := fold_preserves hv inj
    have smallM : m < 2^(A.image (foldMap m)).card := by
      rw [← card,pow_succ] at short
      omega
    apply Or.inl
    apply classified_lift hv inj size
    by_cases six : A.card = 6
    · have eq : (A.image (foldMap m)).card = 5 := by omega
      rw [eq] at smallM
      exact Or.inl (small.2 m A hm smallM six hv inj)
    · exact ih m (by omega) hm (by omega) smallM vb

theorem threshold_of_deficit {n N j : ℕ} (eq : N + 2^j = 2^n) (bound : 2^j ≤ n) :
    threshold n ≤ N := by
  have step := Nat.le_log_of_pow_le (by decide : 1 < 2) bound
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) step
  unfold threshold
  omega

theorem threshold_of_classified {N : ℕ} {A : Finset (ZMod N)}
    (size : 2 ≤ A.card) (forms : BinaryForm A ∨ EvenException A) :
    threshold A.card ≤ N := by
  rcases forms with ⟨j,_,eq,bound,_⟩ | ⟨_,h,rfl,eq,_⟩
  · exact threshold_of_deficit eq bound
  · apply threshold_of_deficit (j := 1) _ (by simpa)
    have p : 2^A.card = 2^(A.card-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    rw [p,pow_one]
    omega

/-- The full minimum conjecture as stated in Research.lean, with
the remaining input statements visible in its type. -/
theorem minimum_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) : MinimumConjecture := by
  intro n N hn hN lt A card hv
  subst n
  have short : N < 2^A.card := lt.trans_le (Nat.sub_le _ _)
  apply (not_lt_of_ge _ lt)
  by_cases size : A.card ≤ 5
  · exact small.1 N A hN hn size short hv
  · exact threshold_of_classified hn
      (classification_of_injective_base base small hN (by omega) short hv)

end Research.Modulus
end

section -- FormalReduction.SmallProof
namespace Research.Modulus.Small
open Finset

variable {N : ℕ} {xs : List ℕ}

/-- The residues represented by the list. -/
def board (N : ℕ) (xs : List ℕ) : Finset (ZMod N) :=
  (xs.map Nat.cast).toFinset

theorem mem_board {x : ZMod N} : x ∈ board N xs ↔ ∃ a ∈ xs, (a : ZMod N) = x := by
  simp [board]

theorem board_mono {ys : List ℕ} (h : xs ⊆ ys) : board N xs ⊆ board N ys := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_board.mp hx
  exact mem_board.mpr ⟨a,h ha,rfl⟩

theorem cast_inj (bound : ∀ a ∈ xs, a < N) {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : (a : ZMod N) = b) : a = b := by
  have e := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (bound a ha),ZMod.val_natCast_of_lt (bound b hb)] at e

theorem shifts_eq (bound : ∀ a ∈ xs, a < N) (mask : ℕ) :
    shifts N mask xs = Witness.shifts mask (xs.map (Nat.cast : ℕ → ZMod N)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [shifts,List.map_cons,Witness.shifts,shiftMask,
      ZMod.val_natCast_of_lt (bound a List.mem_cons_self),
      ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))]

theorem layer_eq (bound : ∀ a ∈ xs, a < N) (k : ℕ) :
    layer N xs k = Witness.layer (xs.map (Nat.cast : ℕ → ZMod N)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [layer,Witness.layer,ih,shifts_eq bound]

variable [NeZero N]

/-- Every checked omission of a valid board must fail to reach the
total. Extra bits beyond the first period are safe because the
underlying witness lemma covers every bit position. -/
theorem accepts_of_valid (bound : ∀ a ∈ xs, a < N) (nd : xs.Nodup)
    (hv : Valid (board N xs)) : accepts N xs = true := by
  refine List.all_eq_true.mpr ?_
  intro a ha
  have eraseBound (b : ℕ) (hb : b ∈ xs.erase a) : b < N :=
    bound b (List.mem_of_mem_erase hb)
  rw [layer_eq eraseBound,Bool.not_eq_true']
  by_contra! h
  have hit := Bool.eq_true_of_not_eq_false h
  obtain ⟨w,length,allowed,total⟩ := Witness.layer_witness _ _ _ hit
  have mapnd : (xs.map (Nat.cast : ℕ → ZMod N)).Nodup :=
    nd.map_on fun _ hx _ hy => cast_inj bound hx hy
  have card : (board N xs).card = xs.length := by
    rw [board,List.toFinset_card_of_nodup mapnd,List.length_map]
  have sum : (board N xs).val.sum = (↑(xs.sum % N) : ZMod N) := by
    rw [board,List.toFinset_val,List.dedup_eq_self.mpr mapnd,Multiset.sum_coe,
      ZMod.natCast_mod,Nat.cast_list_sum]
  have within : ∀ x ∈ (↑w : Multiset (ZMod N)), x ∈ board N xs := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (allowed x (Multiset.mem_coe.mp hx))
    exact mem_board.mpr ⟨b,List.mem_of_mem_erase hb,rfl⟩
  have same := word_eq_of_valid hv within (by simpa [card])
    (by rw [Multiset.sum_coe,total,sum])
  have present : (a : ZMod N) ∈ w :=
    Multiset.mem_coe.mp (same.symm ▸ (mem_val.mpr (mem_board.mpr ⟨a,ha,rfl⟩)))
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (allowed _ present)
  have e : b = a := cast_inj bound (List.mem_of_mem_erase hb) ha eq
  exact nd.not_mem_erase (e ▸ hb)

/-- The increasing order ensures that each prefix extension is
examined by the search. Validity descends to each prefix. -/
theorem mem_anchored (bound : ∀ a ∈ xs, a < N) (pw : xs.Pairwise (· < ·))
    (zero : 0 ∈ xs) (hv : Valid (board N xs)) : xs ∈ anchored N (xs.length-1) := by
  induction xs using List.reverseRecOn with
  | nil => simp at zero
  | append_singleton pre x ih =>
    by_cases h : pre = []
    · subst pre
      simp at zero
      subst x
      simp [anchored]
    have xlt := bound x (by simp)
    have hlast := (List.pairwise_append.mp pw).2.2 _ (List.getLast_mem h) x (by simp)
    have zpre : 0 ∈ pre := by
      simp at zero
      rcases zero with hz | hz
      · exact hz
      · omega
    have sub : pre ⊆ pre ++ [x] := fun _ ha => List.mem_append_left _ ha
    have mem := ih (fun a ha => bound a (sub ha)) (List.pairwise_append.mp pw).1 zpre
      (valid_restrict hv (board_mono sub))
    have step : (pre ++ [x]).length-1 = pre.length-1+1 := by
      have pos := List.length_pos_iff.mpr h
      simp
      omega
    rw [step,anchored]
    refine List.mem_flatMap.mpr ⟨pre,mem,List.mem_filterMap.mpr ⟨x,?_,?_⟩⟩
    · rw [List.getLast?_eq_some_getLast h]
      simp only [Option.getD_some]
      refine List.mem_range'.mpr ⟨x-(pre.getLast h+1),by omega,?_⟩
      rw [one_mul]
      omega
    · simp [accepts_of_valid bound pw.nodup hv]

theorem anchored_representation {A : Finset (ZMod N)} (hv : Valid A) (zero : 0 ∈ A) :
    ∃ xs ∈ anchored N (A.card-1), board N xs = A ∧ xs.length = A.card ∧
      xs.Nodup ∧ ∀ x ∈ xs, x < N := by
  let S := A.image ZMod.val
  let xs := S.sort (· ≤ ·)
  have mem (x : ℕ) : x ∈ xs ↔ ∃ y ∈ A, y.val = x := by simp [xs,S]
  have eq : board N xs = A := by
    ext x
    rw [mem_board]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (mem n).mp hn
      simpa using hy
    · intro hx
      exact ⟨x.val,(mem _).mpr ⟨x,hx,rfl⟩,ZMod.natCast_zmod_val _⟩
  have length : xs.length = A.card := by
    rw [show xs = S.sort (· ≤ ·) from rfl,Finset.length_sort]
    exact card_image_of_injective _ (ZMod.val_injective N)
  have pw : xs.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have bound : ∀ x ∈ xs, x < N := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := (mem x).mp hx
    exact ZMod.val_lt _
  refine ⟨xs,?_,eq,length,pw.nodup,bound⟩
  rw [← length]
  exact mem_anchored bound pw ((mem _).mpr ⟨0,zero,ZMod.val_zero⟩) (eq.symm ▸ hv)

end Research.Modulus.Small
end

section -- FormalReduction.LiftTest
namespace Research.Modulus.Small
open Finset

variable {N m : ℕ} {xs : List ℕ}

/-- A successful affine test gives equivalence to binary powers.
Only the inclusion from powers to the candidate list is tested. -/
theorem binaryTest_sound (card : (board N xs).card = xs.length)
    (large : 2^(xs.length-1) ≤ N) (h : binaryTest N xs = true) :
    AffineEquivalent (board N xs) (binaryCoins xs.length N) := by
  obtain ⟨y,_,hz⟩ := List.any_eq_true.mp h
  obtain ⟨z,_,hc⟩ := List.any_eq_true.mp hz
  let u := (z+N-y)%N
  change (Nat.gcd u N == 1 && (List.range xs.length).all
    (fun i => (u*(2^i-1)+y)%N ∈ xs)) = true at hc
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
  have unit : IsUnit (u : ZMod N) :=
    (ZMod.isUnit_iff_coprime u N).mpr (Nat.coprime_iff_gcd_eq_one.mpr hc.1)
  apply AffineEquivalent.symm
  refine ⟨u,(y : ZMod N)-u,unit,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp ht
    refine mem_board.mpr ⟨(u*(2^i-1)+y)%N,of_decide_eq_true (hc.2 i (List.mem_range.mpr hi)),?_⟩
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow i 2 (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [card_image_of_injective _ (affine_injective unit _),binaryCoins_card_of_large large,card]

theorem choices_complete {f : ℕ → ℕ} (choice : ∀ x, f x = x ∨ f x = x+m) :
    xs.map f ∈ choices m xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,List.map_cons]
    refine List.mem_flatMap.mpr ⟨xs.map f,ih,?_⟩
    rcases choice x with h | h <;> simp [h]

variable [NeZero m] {A : Finset (ZMod (2*m))}

/-- If zero splits to both 0 and m, every other residue has an
available representative after m is erased. -/
theorem representative_exists (zero : 0 ∈ A) {x : ℕ}
    (mem : (x : ZMod m) ∈ A.image (foldMap m)) :
    (x : ZMod (2*m)) ∈ A.erase ↑m ∨ ((x+m : ℕ) : ZMod (2*m)) ∈ A.erase ↑m := by
  obtain ⟨y,hy,he⟩ := mem_image.mp mem
  obtain ⟨w,hw,e⟩ : ∃ w ∈ A.erase (m : ZMod (2*m)), foldMap m w = (x : ZMod m) := by
    by_cases h : y = m
    · subst y
      rw [map_natCast,ZMod.natCast_self] at he
      exact ⟨0,mem_erase.mpr ⟨half_ne_zero.symm,zero⟩,(map_zero _).trans he⟩
    · exact ⟨y,mem_erase.mpr ⟨h,hy⟩,he⟩
  rcases foldMap_kernel (w-(x : ZMod (2*m))) (by rw [map_sub,map_natCast,e,sub_self]) with e | e
  · left
    rwa [← sub_eq_zero.mp e]
  · right
    rw [Nat.cast_add,add_comm,← sub_eq_iff_eq_add.mp e]
    exact hw

/-- All valid lifts of a prescribed lower list pass the existential
guard. No assumption on which representatives were chosen is needed. -/
theorem liftTest_complete (hv : Valid A) (zero : 0 ∈ A)
    (down : board m xs = A.image (foldMap m)) (len : xs.length+1 = A.card)
    (nd : xs.Nodup) (bound : ∀ x ∈ xs, x < m) (mate : (m : ZMod (2*m)) ∈ A) :
    liftTest m xs = true := by
  let f (x : ℕ) := if (x : ZMod (2*m)) ∈ A.erase ↑m then x else x+m
  have options (x : ℕ) : f x = x ∨ f x = x+m := by unfold f; split <;> simp
  have reach (x : ℕ) (hx : x ∈ xs) : (f x : ZMod (2*m)) ∈ A.erase ↑m := by
    have mem : (x : ZMod m) ∈ A.image (foldMap m) := by
      rw [← down]
      exact mem_board.mpr ⟨x,hx,rfl⟩
    unfold f
    split
    · assumption
    · exact (representative_exists zero mem).resolve_left (by assumption)
  have project (x : ℕ) : (f x : ZMod m) = x := by
    rcases options x with h | h <;> simp [h]
  have mapped : (xs.map f).Nodup := by
    apply nd.map_on
    intro x hx y hy eq
    exact cast_inj bound hx hy (by rw [← project x,← project y,eq])
  have nd' : (m::xs.map f).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,mapped⟩
    intro mem
    obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
    exact (mem_erase.mp (reach x hx)).1 (congrArg Nat.cast e)
  have bound' (z : ℕ) (hz : z ∈ m::xs.map f) : z < 2*m := by
    rcases List.mem_cons.mp hz with h | hz
    · have := NeZero.pos m
      omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := bound x hx
    rcases options x with h | h <;> omega
  have full : board (2*m) (m::xs.map f) = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_board.mp hz
      rcases List.mem_cons.mp ha with h | ha
      · rwa [h]
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact mem_of_mem_erase (reach x hx)
    · have nodup : ((m::xs.map f).map (Nat.cast : ℕ → ZMod (2*m))).Nodup :=
        nd'.map_on fun _ hx _ hy => cast_inj bound' hx hy
      rw [board,List.toFinset_card_of_nodup nodup,List.length_map,List.length_cons,
        List.length_map,len]
  exact List.any_eq_true.mpr ⟨xs.map f,choices_complete options,
    accepts_of_valid bound' nd' (full.symm ▸ hv)⟩

end Research.Modulus.Small
end

section -- FormalReduction.Boundary
namespace Research.Modulus
open Finset

namespace Small

variable {N k a c m : ℕ}

theorem excludes (h : emptyRange k a c = true)
    (lo : a ≤ N) (hi : N < a+c) {xs : List ℕ}
    (mem : xs ∈ anchored N k) : False := by
  have within : N ∈ List.range' a c := by
    refine List.mem_range'.mpr ⟨N-a,by omega,?_⟩
    rw [one_mul]
    omega
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp h N within)
  rw [empty] at mem
  contradiction

theorem five_moduli {xs : List ℕ} (mem : xs ∈ anchored N 4)
    (lo : 16 ≤ N) (hi : N < 32) : N = 28 ∨ N = 30 ∨ N = 31 := by
  by_cases h : N < 22
  · exact (excludes five_labels_A lo h mem).elim
  by_cases h' : N < 25
  · exact (excludes five_labels_B (by omega) h' mem).elim
  by_cases h'' : N < 28
  · exact (excludes five_labels_C (by omega) h'' mem).elim
  by_cases e : N = 29
  · exact (excludes five_labels_29 (by omega) (by omega) mem).elim
  omega

theorem small_minimum (hN : 0 < N) {A : Finset (ZMod N)}
    (lo : 2 ≤ A.card) (hi : A.card ≤ 5) (lt : N < 2^A.card)
    (hv : Valid A) : threshold A.card ≤ N := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have lower := Witness.subset_sum_floor hv ha
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  obtain ⟨xs,mem,_⟩ := anchored_representation (aff.valid hv) zero
  rw [← aff.card_eq] at mem
  by_cases two : A.card = 2
  · rw [two] at lower ⊢
    exact (by decide : threshold 2 ≤ 2^(2-1)).trans lower
  by_cases three : A.card = 3
  · rw [three] at lower mem ⊢
    by_contra! h
    exact excludes three_labels lower (lt_of_lt_of_le h (by decide)) mem
  by_cases four : A.card = 4
  · rw [four] at lower mem ⊢
    by_contra! h
    exact excludes four_labels lower (lt_of_lt_of_le h (by decide)) mem
  rw [show A.card = 5 by omega] at lower mem lt ⊢
  rcases five_moduli mem lower lt with rfl | rfl | rfl <;> decide

theorem split_at_zero [NeZero m] {B : Finset (ZMod (2*m))}
    (zero : 0 ∈ B) (mate : (m : ZMod (2*m)) ∈ B)
    (card : B.card = 6) (short : m < 32) (hv : Valid B) (hn : ¬ DoubleInj B) :
    BinaryForm (B.image (foldMap m)) := by
  obtain ⟨vd,size⟩ := fold_preserves hv hn
  have size' : (B.image (foldMap m)).card = 5 := by omega
  have zero' : 0 ∈ B.image (foldMap m) := mem_image.mpr ⟨0,zero,map_zero _⟩
  obtain ⟨xs,mem,down,len,nd,bound⟩ := anchored_representation vd zero'
  have floor := Witness.subset_sum_floor vd zero'
  rw [size'] at floor mem len
  have opt := five_moduli mem floor short
  have ok : classified m = true := by
    rcases opt with rfl | rfl | rfl
    · exact fifth_28
    · exact fifth_30
    · exact fifth_31
  have lift := liftTest_complete hv zero down (by omega) nd bound mate
  have tested := List.all_eq_true.mp ok xs mem
  simp only [lift, Bool.not_true, Bool.or_false] at tested
  have binary := binaryTest_sound (by rw [down,size',len]) (by rw [len]; exact floor) tested
  rw [down,len] at binary
  unfold BinaryForm
  rw [size']
  rcases opt with rfl | rfl | rfl
  · exact ⟨2,by decide,by decide,by decide,binary⟩
  · exact ⟨1,by decide,by decide,by decide,binary⟩
  · exact ⟨0,by decide,by decide,by decide,binary⟩

theorem six_split {A : Finset (ZMod (2*m))} (hm : 0 < m)
    (short : m < 32) (card : A.card = 6) (hv : Valid A) (hn : ¬ DoubleInj A) :
    BinaryForm (A.image (foldMap m)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  have mate : (m : ZMod (2*m)) ∈ B := mem_image.mpr ⟨a+m,hb,by simp⟩
  have basic := split_at_zero zero mate (aff.card_eq.symm.trans card)
    short (aff.valid hv) (fun d => hn (aff.symm.doubleInj d))
  have below : AffineEquivalent (A.image (foldMap m)) (B.image (foldMap m)) := by
    refine ⟨1,-foldMap m a,isUnit_one,?_⟩
    simp only [B,image_image,Function.comp_def,one_mul,map_add,map_neg]
  obtain ⟨j,hj,eq,bound,binary⟩ := basic
  unfold BinaryForm
  rw [below.card_eq]
  exact ⟨j,hj,eq,bound,below.trans binary⟩

end Small

/-- All direct and lifted small cases used by the induction. -/
theorem smallReduction_proved : SmallReduction :=
  ⟨fun _ _ hN lo hi lt hv => Small.small_minimum hN lo hi lt hv,
   fun _ _ hm short card hv hn => Small.six_split hm short card hv hn⟩

end Research.Modulus
end

section -- FormalReduction.Carrying
namespace Research.Modulus
open Finset

variable {N n j : ℕ}

/-- Converse to word_eq_of_valid. -/
theorem valid_of_words {A : Finset (ZMod N)}
    (unique : ∀ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ A) →
      w.card = A.card → w.sum = A.val.sum → w = A.val) : Valid A := by
  intro f len total x hx
  let w := A.val.bind (fun y => Multiset.replicate (f y) y)
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    obtain ⟨z,hz,he⟩ := Multiset.mem_bind.mp hy
    exact (Multiset.eq_of_mem_replicate he).symm ▸ hz
  have length : w.card = A.card := by
    simp only [w,Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    exact len
  have sum : w.sum = A.val.sum := by
    have target : A.val.sum = ∑ y ∈ A, y := by
      change _ = (A.val.map id).sum
      rw [Multiset.map_id]
    rw [target]
    simp only [w,Multiset.sum_bind,Multiset.sum_replicate]
    exact total
  have eq := unique _ inside length sum
  have pos (y) (hy : y ∈ A) : 1 ≤ f y := by
    have yw : y ∈ w := eq.symm ▸ (show y ∈ A.val from hy)
    obtain ⟨z,_,he⟩ := Multiset.mem_bind.mp yw
    obtain ⟨nz,rfl⟩ := Multiset.mem_replicate.mp he
    omega
  have ones : (∑ _y ∈ A, (1:ℕ)) = ∑ y ∈ A, f y := by simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp ones x hx).symm

/-- A word that is not squarefree has a pair that can be carried. -/
theorem repeated_word {α : Type*} {w : Multiset α} (h : ¬ w.Nodup) :
    ∃ (x : α) (v : Multiset α), w = x ::ₘ x ::ₘ v := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < w.count x by omega))
  rw [Multiset.count_cons_self] at hx
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v.count x by omega))
  exact ⟨x,u,rfl⟩

/-- Sum of least nonnegative representatives, with multiplicity. -/
def wordHeight {N : ℕ} (w : Multiset (ZMod N)) : ℕ := (w.map ZMod.val).sum

theorem wordHeight_cast [NeZero N] (w : Multiset (ZMod N)) :
    (wordHeight w : ZMod N) = w.sum := by
  rw [wordHeight, Nat.cast_multiset_sum, Multiset.map_map]
  have e : (fun k : ℕ => (k : ZMod N)) ∘ ZMod.val = id := by
    funext x
    exact ZMod.natCast_zmod_val x
  rw [e,Multiset.map_id]

theorem card_le_wordHeight {A : Finset (ZMod N)} (positive : ∀ x ∈ A, 0 < x.val)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A) : w.card ≤ wordHeight w := by
  induction w using Multiset.induction_on with
  | empty => simp [wordHeight]
  | @cons x w ih =>
    have pos := positive _ (support x (Multiset.mem_cons_self _ _))
    have less := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    simp only [wordHeight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at less ⊢
    omega

/-- The height floor survives a carry if every wrap produces a
label at least as large as the floor. A squarefree remainder with
the same residue must include the whole board. -/
theorem carry_unique [NeZero N] {A : Finset (ZMod N)} {b : ℕ}
    (positive : ∀ x ∈ A, 0 < x.val)
    (stable : ∀ x ∈ A, x+x ∈ A)
    (wrap : ∀ x ∈ A, (x+x).val = x.val+x.val ∨ b ≤ (x+x).val)
    (small : wordHeight A.val < N + b)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ A.card) (height : b ≤ wordHeight w)
    (sum : w.sum = A.val.sum) : w = A.val := by
  by_cases nd : w.Nodup
  · have sub : w ≤ A.val := (Multiset.le_iff_subset nd).mpr (fun {_} hx => support _ hx)
    let rest := A.val - w
    have e : w+rest = A.val := add_tsub_cancel_of_le sub
    have hs : rest.sum = 0 := by
      have hh := congrArg Multiset.sum e
      rw [Multiset.sum_add,sum] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have ht : wordHeight w + wordHeight rest = wordHeight A.val := by
      rw [← e]
      simp [wordHeight]
    have lt : wordHeight rest < N := by omega
    have dv : N ∣ wordHeight rest :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((wordHeight_cast rest).trans hs)
    have hz : wordHeight rest = 0 :=
      Nat.eq_zero_of_dvd_of_lt dv lt
    have cs := card_le_wordHeight positive (w := rest)
      (fun x hx => Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
    have zr : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    rwa [zr,add_zero] at e
  · obtain ⟨x,v,rfl⟩ := repeated_word nd
    have hx : x ∈ A := support _ (Multiset.mem_cons_self _ _)
    let W := (x+x) ::ₘ v
    have within : ∀ y ∈ W, y ∈ A := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact stable _ hx
      · exact support _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
    have shorter : W.card < (x ::ₘ x ::ₘ v).card := by simp [W]
    have bound : b ≤ wordHeight W := by
      simp only [W, wordHeight, Multiset.map_cons, Multiset.sum_cons] at height ⊢
      rcases wrap x hx with e | e <;> omega
    have sums : W.sum = A.val.sum := by simpa [W,add_assoc] using sum
    have eq := carry_unique positive stable wrap small within (shorter.le.trans len) bound sums
    rw [eq] at shorter
    exact (not_lt_of_ge len shorter).elim
termination_by w.card

theorem power_label_val (large : 2^(n-1) < N) {i : ℕ} (hi : i < n) :
    ((2 : ZMod N)^i).val = 2^i := by
  have cmp : 2^i < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ n-1)) large
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.val_natCast_of_lt cmp

theorem binary_positive (large : 2^(n-1) < N) :
    ∀ x ∈ binaryCoins n N, 0 < x.val := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [power_label_val large hi]
  positivity

theorem binary_height (large : 2^(n-1) < N) :
    wordHeight (binaryCoins n N).val + 1 = 2^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) :=
    card_image_iff.mp ((binaryCoins_card_of_large large.le).trans (card_range _).symm)
  change (∑ x ∈ binaryCoins n N, x.val) + 1 = 2^n
  rw [binaryCoins, sum_image inj, ← powers_sum_add_one ℕ n]
  exact congrArg (· + 1) (sum_congr rfl fun _ hi => power_label_val large (mem_range.mp hi))

/-- The height condition in this lemma is 2^j. For the Mersenne
cycle it is one, so even a short nonempty word is impossible. -/
theorem binary_word_unique (large : 2^(n-1) < N)
    (eq : N + 2^j = 2^n) (hj : j < n)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ binaryCoins n N)
    (len : w.card ≤ n) (coins : 2^j ≤ w.card)
    (sum : w.sum = (binaryCoins n N).val.sum) : w = (binaryCoins n N).val := by
  have : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt large).ne'⟩
  have pos := binary_positive large
  apply carry_unique (b := 2^j) pos _ _ _ support _ (coins.trans (card_le_wordHeight pos support)) sum
  · intro x hx
    simpa using binary_closed eq hj x hx
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
    rw [← two_mul, ← pow_succ']
    by_cases h : i+1 = n
    · exact Or.inr (by rw [h,binary_wrap eq,power_label_val large hj])
    · exact Or.inl (by rw [power_label_val large (by omega : i+1 < n),
        power_label_val large hi, pow_succ, mul_two])
  · have := binary_height large
    omega
  · rwa [binaryCoins_card_of_large large.le]

theorem two_pow_strict_above (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Nat.succ_sub_one]
    rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    omega

theorem binary_strict_large (hn : 3 ≤ n) (eq : N + 2^j = 2^n) (small : 2^j ≤ n) :
    2^(n-1) < N := by
  have := two_pow_strict_above hn
  rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at eq
  omega

theorem valid_pair {x y : ZMod N} (h : x ≠ y) : Valid ({x,y} : Finset (ZMod N)) := by
  intro f len total z hz
  simp [h] at len total
  have fx : f x = 1 := by
    by_contra hn
    have d : (f x = 0 ∧ f y = 2) ∨ (f x = 2 ∧ f y = 0) := by omega
    rcases d with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy] at total <;> grind
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> omega

/-- Attainment throughout the entire claimed spectrum. -/
theorem valid_binary_of_deficit (hn : 2 ≤ n) (eq : N + 2^j = 2^n)
    (small : 2^j ≤ n) : Valid (binaryCoins n N) := by
  have hj : j < n := by
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  by_cases two : n = 2
  · subst n
    have large := large_binary_modulus eq hj
    have two := binaryCoins_card_of_large large
    obtain ⟨x,y,hxy,e⟩ := Finset.card_eq_two.mp two
    rw [e]
    exact valid_pair hxy
  have large := binary_strict_large (by omega) eq small
  apply valid_of_words
  intro w support len sum
  rw [binaryCoins_card_of_large large.le] at len
  exact binary_word_unique large eq hj support len.le (by omega) sum

/-- In particular, the unrestricted minimum is at most threshold n. -/
theorem threshold_attained (n : ℕ) (hn : 2 ≤ n) :
    0 < threshold n ∧ ∃ A : Finset (ZMod (threshold n)), A.card = n ∧ Valid A := by
  have small : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have short : 2^(Nat.log 2 n) < 2^n := small.trans_lt Nat.lt_two_pow_self
  have eq : threshold n + 2^(Nat.log 2 n) = 2^n := Nat.sub_add_cancel short.le
  have hj : Nat.log 2 n < n := by
    have : Nat.log 2 n < 2^(Nat.log 2 n) := Nat.lt_two_pow_self
    omega
  exact ⟨by omega, binaryCoins n (threshold n),
    binaryCoins_card_of_large (large_binary_modulus eq hj), valid_binary_of_deficit hn eq small⟩
end Research.Modulus
end

section -- FormalReduction.Result
namespace Research.Modulus
open Finset

variable {N : ℕ} {A : Finset (ZMod N)}

/-- The original lower bound with no small-board premises. -/
theorem minimum_from_injective (base : InjectiveBaseTheorem) : MinimumConjecture :=
  minimum_of_injective_base base smallReduction_proved

/-- The threshold is achieved and is the least possible positive
modulus. The upper construction requires no classification input. -/
theorem least_modulus_from_injective (base : InjectiveBaseTheorem)
    (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ B : Finset (ZMod M), B.card = n ∧ Valid B}
      (threshold n) := by
  refine ⟨threshold_attained n hn,?_⟩
  rintro M ⟨hm,B,size,hv⟩
  exact le_of_not_gt (fun lt => minimum_from_injective base n M hn hm lt B size hv)

end Research.Modulus
end

section -- FormalLayers.Statement
namespace Research.Modulus
open Finset
variable {n M : ℕ} {f : Fin n → ZMod M}

/-- The size-n multiplicity vector with the prescribed sum must be all ones. -/
def CoefficientCriterion (f : Fin n → ZMod M) : Prop :=
  ∀ m : Fin n → ℕ, (∑ i, m i) = n →
    (∑ i, m i • f i) = (∑ i, f i) → ∀ i, m i = 1

/-- If two indexed residues coincide, changing their multiplicities from
(1,1) to (0,2) preserves the length and the sum. -/
theorem CoefficientCriterion.injective (h : CoefficientCriterion f) : Function.Injective f := by
  intro i j he
  by_contra hne
  let m := fun k : Fin n => if k=i then 0 else if k=j then 2 else 1
  have move (k : Fin n) : m k + (if k=i then 1 else 0) = 1 + (if k=j then 1 else 0) := by
    unfold m
    split_ifs <;> first | rfl | grind
  have size := sum_congr (s₁:=univ) rfl (fun k _ => move k)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at size
  have value := sum_congr (s₁:=univ) rfl (fun k _ => congrArg (fun r : ℕ => r • f k) (move k))
  simp only [add_nsmul,ite_smul,one_smul,zero_smul,sum_add_distrib,sum_ite_eq',
    mem_univ,if_true,he] at value
  have hi := h m (Nat.add_right_cancel size) (add_right_cancel value) i
  simp [m] at hi

theorem coefficient_iff (f : Fin n → ZMod M) :
    CoefficientCriterion f ↔ Function.Injective f ∧ Valid (univ.image f) := by
  classical
  constructor
  · intro h
    have hf := h.injective
    refine ⟨hf,fun m hs hv a ha => ?_⟩
    rw [sum_image hf.injOn,card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hs
    rw [sum_image hf.injOn,sum_image hf.injOn] at hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact h (fun i => m (f i)) hs hv i
  · rintro ⟨hf,h⟩ m hs hv i
    let g : ZMod M → ℕ := Function.extend f m (fun _ => 0)
    have hg (j : Fin n) : g (f j) = m j := hf.extend_apply m (fun _ => 0) j
    rw [← hg]
    refine h g ?_ ?_ _ (mem_image_of_mem f (mem_univ i))
    · rw [sum_image hf.injOn,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
      simpa only [hg] using hs
    · rw [sum_image hf.injOn,sum_image hf.injOn]
      simpa only [hg] using hv

theorem coefficient_equiv (n M : ℕ) :
    (∃ f : Fin n → ZMod M, CoefficientCriterion f) ↔
      ∃ A : Finset (ZMod M), A.card = n ∧ Valid A := by
  classical
  constructor
  · rintro ⟨f,h⟩
    exact ⟨univ.image f,by rw [card_image_of_injective _ h.injective,card_univ,Fintype.card_fin],
      ((coefficient_iff f).mp h).2⟩
  · rintro ⟨A,hcard,hA⟩
    let e : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (α:=↥A) (by simpa using hcard)).symm
    let f : Fin n → ZMod M := fun i => (e i).val
    have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    have himage : univ.image f = A := by
      ext a
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (e i).property
      · intro ha
        obtain ⟨i,hi⟩ := e.surjective (⟨a,ha⟩ : ↥A)
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    exact ⟨f,(coefficient_iff f).mpr ⟨hf,by rwa [himage]⟩⟩

/-- For n ≥ 2 even a positive-modulus formulation already excludes M=1. -/
theorem CoefficientCriterion.two_le (h : CoefficientCriterion f) (hn : 2 ≤ n) (hm : 0 < M) :
    2 ≤ M := by
  let _ : NeZero M := ⟨hm.ne'⟩
  have hh := Fintype.card_le_of_injective f h.injective
  rw [Fintype.card_fin,ZMod.card] at hh
  exact hn.trans hh

/-- The two formulations give exactly the same set of admissible moduli. -/
theorem coefficient_moduli (n : ℕ) (hn : 2 ≤ n) :
    {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M, CoefficientCriterion f} =
      {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A} := by
  ext M
  simp only [Set.mem_ofPred_eq,← coefficient_equiv]
  exact ⟨fun ⟨hm,h⟩ => ⟨by omega,h⟩,fun ⟨hm,f,h⟩ => ⟨h.two_le hn hm,f,h⟩⟩

theorem coefficient_least_iff (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M, CoefficientCriterion f} (threshold n) ↔
      IsLeast {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A} (threshold n) := by
  rw [coefficient_moduli n hn]

end Research.Modulus
end

section -- Fonollosa
namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

/-- Exact attainment and minimality for sets of n distinct residues. -/
theorem least_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ A : Finset (ZMod M), A.card = n ∧ Valid A}
      (2^n - 2^(Nat.log 2 n)) :=
  least_modulus_from_injective injective_classification n hn

/-- The same theorem without any project-specific predicate in the statement.
The coefficient condition itself forces the n labels to be distinct. -/
theorem minimum_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M,
      ∀ w : Fin n → ℕ, (∑ i, w i) = n →
        (∑ i, w i • f i) = (∑ i, f i) → ∀ i, w i = 1}
      (2^n - 2^(Nat.log 2 n)) :=
  (coefficient_least_iff n hn).mpr (least_modulus n hn)

end Fonollosa
end

end Renneson

theorem solution : type_of% @Renneson.Fonollosa.minimum_modulus := @Renneson.Fonollosa.minimum_modulus
