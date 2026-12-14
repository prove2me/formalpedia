-- Prove2me | solution 1 for Renneson.Research.Modulus.smallReduction_proved
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T19:30:26.044994+00:00
-- url     : https://prove2.me/submissions/25547bfa-8190-4052-bdb9-08515c01802d

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03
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

end Research.Modulus
end

section -- FormalReduction.BinaryLift
namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

end Research.Modulus
end

section -- FormalReduction.Terminal
namespace Research.Modulus
open Finset

variable {N m : ℕ}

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

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.smallReduction_proved := @Renneson.Research.Modulus.smallReduction_proved
