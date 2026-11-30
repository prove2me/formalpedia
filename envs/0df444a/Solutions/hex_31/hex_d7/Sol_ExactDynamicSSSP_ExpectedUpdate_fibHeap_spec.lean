-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.fibHeap_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:28:08.511035+00:00
-- url     : https://prove2.me/submissions/c4e72d49-1a42-4d55-bb2e-21c100ac5291

import Mathlib
import Definitions.hex_8e.hex_cb.Def_ExactDynamicSSSP_ExpectedUpdate_FibHeap

open scoped ENNReal
open ExactDynamicSSSP.ExpectedUpdate
namespace FHX
variable {n : ℕ}
def DegOK (h : FibHeap n) (δ : Fin n → ℕ) : Prop :=
  ∀ p c (B : List (Fin n)), (c :: B) <:+ h.children p →
    B.length ≤ (h.children c).length + (h.marked c).toNat + δ c
structure ForestS (h : FibHeap n) (δ : Fin n → ℕ) : Prop where
  pc : ∀ y p, h.parent y = some p ↔ y ∈ h.children p
  nd : ∀ p, (h.children p).Nodup
  pres : ∀ y p, h.parent y = some p → h.present y = true ∧ h.present p = true
  mrk : ∀ y, h.marked y = true → h.present y = true ∧ h.parent y ≠ none
  rk : ∃ rk : Fin n → ℕ, ∀ y p, h.parent y = some p → rk y < rk p
  deg : DegOK h δ
def OrdOK (h : FibHeap n) : Prop := ∀ y p, h.parent y = some p → h.key p ≤ h.key y
def RootsOK (h : FibHeap n) : Prop :=
  h.roots.Nodup ∧ ∀ y, y ∈ h.roots ↔ (h.present y = true ∧ h.parent y = none)
def MinOK (h : FibHeap n) : Prop :=
  (∀ m, h.minimum = some m → h.present m = true ∧ h.parent m = none ∧
      ∀ y, h.present y = true → h.key m ≤ h.key y) ∧
  (h.minimum = none → ∀ y, h.present y = false)
def Good (h : FibHeap n) : Prop := ForestS h (fun _ => 0) ∧ OrdOK h ∧ RootsOK h ∧ MinOK h
def mcount (h : FibHeap n) : ℕ := (Finset.univ.filter fun y => h.marked y = true).card
def Pot (h : FibHeap n) : ℕ := 2 * h.roots.length + 3 * mcount h
def up (h : FibHeap n) (o : Option (Fin n)) : Option (Fin n) := o.bind h.parent
def SameExceptMin (h h' : FibHeap n) : Prop :=
  h'.key = h.key ∧ h'.present = h.present ∧ h'.parent = h.parent ∧ h'.children = h.children ∧
    h'.marked = h.marked ∧ h'.roots = h.roots
lemma rk_up (h : FibHeap n) (rk : Fin n → ℕ) (hrk : ∀ y p, h.parent y = some p → rk y < rk p) :
    ∀ (m : ℕ) (a b : Fin n), (up h)^[m] (some a) = some b → rk a ≤ rk b ∧ (0 < m → rk a < rk b) := by
  intro m
  induction m with
  | zero => intro a b hab; simp at hab; subst hab; simp
  | succ m ih =>
    intro a b hab
    rw [Function.iterate_succ_apply'] at hab
    cases hc : (up h)^[m] (some a) with
    | none => rw [hc] at hab; simp [up] at hab
    | some c =>
      rw [hc] at hab
      simp only [up, Option.bind_some] at hab
      have h1 := hrk _ _ hab
      have h2 := (ih a c hc).1
      constructor <;> [omega; (intro _; omega)]
lemma suffix_erase {α : Type*} [DecidableEq α] (x y : α) :
    ∀ (L B : List α), (y :: B) <:+ L.erase x → ∃ B', (y :: B') <:+ L ∧ B.length ≤ B'.length := by
  intro L
  induction L with
  | nil => intro B hB; have := hB.length_le; simp at this
  | cons a L ih =>
    intro B hB
    by_cases hax : a = x
    · subst hax
      rw [List.erase_cons_head] at hB
      exact ⟨B, hB.trans (List.suffix_cons a L), le_refl _⟩
    · rw [List.erase_cons_tail (by simpa using hax)] at hB
      rcases List.suffix_cons_iff.mp hB with h1 | h1
      · simp only [List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨L, List.suffix_refl _, List.length_erase_le⟩
      · obtain ⟨B', h2, h3⟩ := ih B h1
        exact ⟨B', h2.trans (List.suffix_cons a L), h3⟩
lemma mem_of_suffix {α : Type*} {c : α} {B L : List α} (h : (c :: B) <:+ L) : c ∈ L :=
  h.subset (by simp)
lemma offerMin_same (h : FibHeap n) (x : Fin n) : SameExceptMin h (h.offerMin x) := by
  unfold FibHeap.offerMin
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
lemma minOK_offerMin (h : FibHeap n) (x : Fin n) (hx : h.present x = true)
    (hxr : h.parent x = none)
    (h1 : ∀ m, h.minimum = some m → h.present m = true ∧ h.parent m = none ∧
      ∀ y, y ≠ x → h.present y = true → h.key m ≤ h.key y)
    (h2 : h.minimum = none → ∀ y, y ≠ x → h.present y = false) : MinOK (h.offerMin x) := by
  unfold FibHeap.offerMin
  split
  · rename_i hm
    refine ⟨?_, ?_⟩
    · intro m hm'
      simp only [Option.some.injEq] at hm'
      subst hm'
      refine ⟨hx, hxr, ?_⟩
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact le_refl _
      · have := h2 hm y hyx; simp [this] at hy
    · intro hc; simp at hc
  · rename_i m hm
    obtain ⟨hmp, hmr, hmk⟩ := h1 m hm
    split
    · rename_i hlt
      refine ⟨?_, ?_⟩
      · intro m' hm'
        simp only [Option.some.injEq] at hm'
        subst hm'
        refine ⟨hx, hxr, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · subst hyx; exact le_refl _
        · exact (le_of_lt hlt).trans (hmk y hyx hy)
      · intro hc; simp at hc
    · rename_i hlt
      refine ⟨?_, ?_⟩
      · intro m' hm'
        rw [hm] at hm'
        simp only [Option.some.injEq] at hm'
        subst hm'
        refine ⟨hmp, hmr, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · subst hyx; exact not_lt.mp hlt
        · exact hmk y hyx hy
      · intro hc; rw [hm] at hc; simp at hc
lemma fold_offerMin (l : List (Fin n)) : ∀ (h : FibHeap n) (S : Fin n → Prop),
    (∀ m, h.minimum = some m → S m ∧ ∀ y, S y → h.key m ≤ h.key y) →
    (h.minimum = none → ∀ y, ¬ S y) →
    SameExceptMin h (l.foldl FibHeap.offerMin h) ∧
    (∀ m, (l.foldl FibHeap.offerMin h).minimum = some m → (S m ∨ m ∈ l) ∧
        ∀ y, (S y ∨ y ∈ l) → h.key m ≤ h.key y) ∧
    ((l.foldl FibHeap.offerMin h).minimum = none → ∀ y, ¬ (S y ∨ y ∈ l)) := by
  induction l with
  | nil =>
    intro h S h1 h2
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h1, h2⟩
  | cons a l ih =>
    intro h S h1 h2
    simp only [List.foldl_cons]
    have hs := offerMin_same h a
    have key_eq : (h.offerMin a).key = h.key := hs.1
    have H1 : ∀ m, (h.offerMin a).minimum = some m → (S m ∨ m = a) ∧
        ∀ y, (S y ∨ y = a) → (h.offerMin a).key m ≤ (h.offerMin a).key y := by
      rw [key_eq]
      unfold FibHeap.offerMin
      split
      · rename_i hm
        intro m hm'
        simp only [Option.some.injEq] at hm'
        subst hm'
        refine ⟨Or.inr rfl, ?_⟩
        rintro y (hy | rfl)
        · exact absurd hy (h2 hm y)
        · exact le_refl _
      · rename_i m0 hm
        obtain ⟨hS0, hk0⟩ := h1 m0 hm
        split
        · rename_i hlt
          intro m hm'
          simp only [Option.some.injEq] at hm'
          subst hm'
          refine ⟨Or.inr rfl, ?_⟩
          rintro y (hy | rfl)
          · exact (le_of_lt hlt).trans (hk0 y hy)
          · exact le_refl _
        · rename_i hlt
          intro m hm'
          rw [hm] at hm'
          simp only [Option.some.injEq] at hm'
          subst hm'
          refine ⟨Or.inl hS0, ?_⟩
          rintro y (hy | rfl)
          · exact hk0 y hy
          · exact not_lt.mp hlt
    have H2 : (h.offerMin a).minimum = none → ∀ y, ¬ (S y ∨ y = a) := by
      unfold FibHeap.offerMin
      split
      · intro hc; simp at hc
      · split
        · intro hc; simp at hc
        · rename_i m0 hm _
          intro hc; rw [hm] at hc; simp at hc
    obtain ⟨r1, r2, r3⟩ := ih (h.offerMin a) (fun y => S y ∨ y = a) H1 H2
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hs
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩
    · intro m hm
      obtain ⟨q1, q2⟩ := r2 m hm
      refine ⟨?_, ?_⟩
      · rcases q1 with (q | q) | q
        · exact Or.inl q
        · exact Or.inr (by simp [q])
        · exact Or.inr (by simp [q])
      · intro y hy
        rw [← key_eq]
        apply q2
        simp only [List.mem_cons] at hy
        tauto
    · intro hm y hy
      apply r3 hm y
      simp only [List.mem_cons] at hy
      tauto
lemma root_below {h : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ) (hO : OrdOK h) :
    ∀ y, h.present y = true → ∃ r, h.present r = true ∧ h.parent r = none ∧ h.key r ≤ h.key y := by
  obtain ⟨rk, hrk⟩ := hF.rk
  let B := Finset.univ.sup rk
  have hB : ∀ y, rk y ≤ B := fun y => Finset.le_sup (Finset.mem_univ y)
  have main : ∀ m y, B - rk y < m → h.present y = true →
      ∃ r, h.present r = true ∧ h.parent r = none ∧ h.key r ≤ h.key y := by
    intro m
    induction m with
    | zero => intro y hy; omega
    | succ m ih =>
      intro y hy hp
      cases hpy : h.parent y with
      | none => exact ⟨y, hp, hpy, le_refl _⟩
      | some p =>
        have h1 := hrk y p hpy
        have h2 := hB p
        obtain ⟨r, hr1, hr2, hr3⟩ := ih p (by omega) (hF.pres y p hpy).2
        exact ⟨r, hr1, hr2, hr3.trans (hO y p hpy)⟩
  intro y hy
  exact main (B - rk y + 1) y (by omega) hy
lemma mcount_unmark (h : FibHeap n) (y : Fin n) (m : Fin n → Bool)
    (hm : m = Function.update h.marked y false) (hy : h.marked y = true) :
    (Finset.univ.filter fun w => m w = true).card + 1 = mcount h := by
  unfold mcount
  have : (Finset.univ.filter fun w => m w = true) =
      (Finset.univ.filter fun w => h.marked w = true).erase y := by
    ext w
    subst hm
    by_cases hw : w = y
    · subst hw; simp
    · simp [Function.update_apply, hw]
  rw [this, Finset.card_erase_add_one]
  simp [hy]
lemma mcount_le_of (m m' : Fin n → Bool) (hmm : ∀ w, m' w = true → m w = true) :
    (Finset.univ.filter fun w => m' w = true).card ≤
      (Finset.univ.filter fun w => m w = true).card := by
  apply Finset.card_le_card
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hmm w
lemma mcount_mark (h : FibHeap n) (y : Fin n) :
    (Finset.univ.filter fun w => Function.update h.marked y true w = true).card ≤ mcount h + 1 := by
  unfold mcount
  have : (Finset.univ.filter fun w => Function.update h.marked y true w = true) ⊆
      insert y (Finset.univ.filter fun w => h.marked w = true) := by
    intro w
    by_cases hw : w = y
    · subst hw; simp
    · simp [Function.update_apply, hw]
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
end FHX
open ExactDynamicSSSP.ExpectedUpdate
namespace FHX
variable {n : ℕ}
def sub (h : FibHeap n) : ℕ → Fin n → Finset (Fin n)
  | 0, x => {x}
  | f + 1, x => insert x ((h.children x).toFinset.biUnion (sub h f))
lemma sub_anc (h : FibHeap n) (hpc : ∀ y p, h.parent y = some p ↔ y ∈ h.children p) :
    ∀ f x w, w ∈ sub h f x → ∃ j ≤ f, (up h)^[j] (some w) = some x := by
  intro f
  induction f with
  | zero =>
    intro x w hw
    simp only [sub, Finset.mem_singleton] at hw
    exact ⟨0, le_refl _, by simp [hw]⟩
  | succ f ih =>
    intro x w hw
    simp only [sub, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at hw
    rcases hw with rfl | ⟨c, hc, hwc⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨j, hj, hjw⟩ := ih c w hwc
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', hjw]
      simp [up, (hpc c x).mpr hc]
lemma no_cycle (h : FibHeap n) (rk : Fin n → ℕ) (hrk : ∀ y p, h.parent y = some p → rk y < rk p)
    (a b : ℕ) (hab : a < b) (w x : Fin n) (ha : (up h)^[a] (some w) = some x)
    (hb : (up h)^[b] (some w) = some x) : False := by
  have e : (up h)^[b] (some w) = (up h)^[b - a] ((up h)^[a] (some w)) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e, ha] at hb
  have := (rk_up h rk hrk (b - a) x x hb).2 (by omega)
  omega
lemma sub_card_succ {h : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ) (f : ℕ) (x : Fin n) :
    (sub h (f + 1) x).card = 1 + ((h.children x).map (fun c => (sub h f c).card)).sum := by
  obtain ⟨rk, hrk⟩ := hF.rk
  have hpar : ∀ c ∈ h.children x, h.parent c = some x := fun c hc => (hF.pc c x).mpr hc
  have hnot : x ∉ (h.children x).toFinset.biUnion (sub h f) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
    intro c hc hxc
    obtain ⟨j, -, hj⟩ := sub_anc h hF.pc f c x hxc
    have h2 : (up h)^[j + 1] (some x) = some x := by
      rw [Function.iterate_succ_apply', hj]; simp [up, hpar c hc]
    exact no_cycle h rk hrk 0 (j + 1) (by omega) x x rfl h2
  simp only [sub]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion, List.sum_toFinset _ (hF.nd x)]
  · ring
  · intro c hc c' hc' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_coe, List.mem_toFinset] at hc hc'
    obtain ⟨j, -, hj⟩ := sub_anc h hF.pc f c w hw
    obtain ⟨j', -, hj'⟩ := sub_anc h hF.pc f c' w hw'
    have h1 : (up h)^[j + 1] (some w) = some x := by
      rw [Function.iterate_succ_apply', hj]; simp [up, hpar c hc]
    have h2 : (up h)^[j' + 1] (some w) = some x := by
      rw [Function.iterate_succ_apply', hj']; simp [up, hpar c' hc']
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact no_cycle h rk hrk (j + 1) (j' + 1) (by omega) w x h1 h2
    · rw [hj] at hj'; exact hne (Option.some.inj hj')
    · exact no_cycle h rk hrk (j' + 1) (j + 1) (by omega) w x h2 h1
lemma fib_suffix (L : List (Fin n)) (g : Fin n → ℕ) (deg : Fin n → ℕ) (f : ℕ)
    (hg : ∀ c ∈ L, Nat.fib (min (deg c) f + 2) ≤ g c)
    (hd : ∀ c (B : List (Fin n)), (c :: B) <:+ L → B.length ≤ deg c + 1) :
    ∀ S : List (Fin n), S <:+ L → Nat.fib (min S.length (f + 1) + 2) ≤ (S.map g).sum + 1 := by
  intro S
  induction S with
  | nil => intro _; simp
  | cons c B ih =>
    intro hS
    have hB : B <:+ L := (List.suffix_cons c B).trans hS
    have ih' := ih hB
    have hdc := hd c B hS
    have hgc := hg c (mem_of_suffix hS)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    by_cases hbf : B.length ≤ f
    · have e1 : min (B.length + 1) (f + 1) = B.length + 1 := by omega
      have e2 : min B.length (f + 1) = B.length := by omega
      rw [e1]; rw [e2] at ih'
      have hm : Nat.fib (B.length + 1) ≤ Nat.fib (min (deg c) f + 2) :=
        Nat.fib_mono (by omega)
      have : Nat.fib (B.length + 1 + 2) = Nat.fib (B.length + 1) + Nat.fib (B.length + 2) := by
        rw [show B.length + 1 + 2 = (B.length + 1) + 2 by ring, Nat.fib_add_two]
      omega
    · have e1 : min (B.length + 1) (f + 1) = f + 1 := by omega
      have e2 : min B.length (f + 1) = f + 1 := by omega
      rw [e1]; rw [e2] at ih'
      omega
lemma sub_card_ge {h : FibHeap n} (hF : ForestS h (fun _ => 0)) :
    ∀ f x, Nat.fib (min (h.children x).length f + 2) ≤ (sub h f x).card := by
  intro f
  induction f with
  | zero => intro x; simp [sub]
  | succ f ih =>
    intro x
    rw [sub_card_succ hF f x]
    have := fib_suffix (h.children x) (fun c => (sub h f c).card) (fun c => (h.children c).length) f
      (fun c _ => ih c)
      (fun c B hB => by
        have := hF.deg x c B hB
        have : (h.marked c).toNat ≤ 1 := Bool.toNat_le _
        omega)
      (h.children x) (List.suffix_refl _)
    omega
lemma sub_present {h : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ) :
    ∀ f x, h.present x = true →
      sub h f x ⊆ Finset.univ.filter fun y => h.present y = true := by
  intro f
  induction f with
  | zero => intro x hx; simp [sub, hx]
  | succ f ih =>
    intro x hx w hw
    simp only [sub, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at hw
    rcases hw with rfl | ⟨c, hc, hwc⟩
    · simp [hx]
    · exact ih c (hF.pres c x ((hF.pc c x).mpr hc)).1 hwc
lemma fib_pow (d : ℕ) : 2 ^ (d / 2) ≤ Nat.fib (d + 2) ∧ 2 ^ ((d + 1) / 2) ≤ Nat.fib (d + 3) := by
  induction d with
  | zero => simp [Nat.fib_add_two]
  | succ d ih =>
    obtain ⟨A, B⟩ := ih
    refine ⟨by simpa using B, ?_⟩
    have e : (d + 1 + 1) / 2 = d / 2 + 1 := by omega
    rw [e, pow_succ]
    have h4 : Nat.fib (d + 1 + 3) = Nat.fib (d + 2) + Nat.fib (d + 3) := by
      rw [show d + 1 + 3 = (d + 2) + 2 by ring, Nat.fib_add_two]
    have hm : Nat.fib (d + 2) ≤ Nat.fib (d + 3) := Nat.fib_mono (by omega)
    omega
theorem deg_bound {n : ℕ} {h : FibHeap n} (hF : ForestS h (fun _ => 0)) (x : Fin n)
    (hx : h.present x = true) :
    (h.children x).length ≤
      2 * Nat.log 2 (Finset.univ.filter fun y => h.present y = true).card + 1 := by
  set N := (Finset.univ.filter fun y => h.present y = true).card
  set d := (h.children x).length
  have hdn : d ≤ n := by
    have := (hF.nd x).length_le_card
    simpa using this
  have h1 := sub_card_ge hF n x
  rw [show min d n = d from min_eq_left hdn] at h1
  have h2 : (sub h n x).card ≤ N := Finset.card_le_card (sub_present hF n x hx)
  have h3 : 2 ^ (d / 2) ≤ N := (fib_pow d).1.trans (h1.trans h2)
  have h4 : d / 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h3
  omega
end FHX
open scoped ENNReal
open ExactDynamicSSSP.ExpectedUpdate
namespace FHX
variable {n : ℕ}
lemma forest_congr {h h' : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ)
    (hpar : h'.parent = h.parent) (hch : h'.children = h.children) (hmk : h'.marked = h.marked)
    (hpr : h'.present = h.present) : ForestS h' δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpar, hch]; exact hF.pc
  · rw [hch]; exact hF.nd
  · rw [hpar, hpr]; exact hF.pres
  · rw [hmk, hpr, hpar]; exact hF.mrk
  · rw [hpar]; exact hF.rk
  · unfold DegOK; rw [hch, hmk]; exact hF.deg
lemma ord_congr {h h' : FibHeap n} (hO : OrdOK h) (hpar : h'.parent = h.parent)
    (hk : h'.key = h.key) : OrdOK h' := by
  unfold OrdOK; rw [hpar, hk]; exact hO
lemma roots_congr {h h' : FibHeap n} (hR : RootsOK h) (hpar : h'.parent = h.parent)
    (hr : h'.roots = h.roots) (hpr : h'.present = h.present) : RootsOK h' := by
  unfold RootsOK; rw [hpar, hr, hpr]; exact hR
lemma forest_same {h h' : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ) (hs : SameExceptMin h h') :
    ForestS h' δ := forest_congr hF hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.1
lemma ord_same {h h' : FibHeap n} (hO : OrdOK h) (hs : SameExceptMin h h') : OrdOK h' :=
  ord_congr hO hs.2.2.1 hs.1
lemma roots_same {h h' : FibHeap n} (hR : RootsOK h) (hs : SameExceptMin h h') : RootsOK h' :=
  roots_congr hR hs.2.2.1 hs.2.2.2.2.2 hs.2.1
lemma pot_same {h h' : FibHeap n} (hs : SameExceptMin h h') : Pot h' = Pot h := by
  unfold Pot mcount; rw [hs.2.2.2.2.2, hs.2.2.2.2.1]
lemma mcount_le_card (h : FibHeap n) : mcount h ≤ n := by
  unfold mcount
  exact (Finset.card_filter_le _ _).trans (by simp)
lemma forest_cut {h : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ) (x p : Fin n)
    (hxp : h.parent x = some p) (hδ : ∀ c, c ≠ x → δ c = 0) :
    ForestS (h.cut x p) (fun w => if w = p then 1 else 0) := by
  have hcp : (h.cut x p).parent = Function.update h.parent x none := rfl
  have hcc : (h.cut x p).children = Function.update h.children p ((h.children p).erase x) := rfl
  have hcm : (h.cut x p).marked = Function.update h.marked x false := rfl
  have hcpr : (h.cut x p).present = h.present := rfl
  have hxmem : x ∈ h.children p := (hF.pc x p).mp hxp
  have pc' : ∀ y q, (h.cut x p).parent y = some q ↔ y ∈ (h.cut x p).children q := by
    intro y q
    rw [hcp, hcc]
    by_cases hy : y = x
    · subst hy
      simp only [Function.update_self, reduceCtorEq, false_iff]
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; exact (hF.nd q).not_mem_erase
      · rw [Function.update_of_ne hq, ← hF.pc, hxp]; simp [Ne.symm hq]
    · rw [Function.update_of_ne hy]
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self]; rw [List.mem_erase_of_ne hy]; exact hF.pc y q
      · rw [Function.update_of_ne hq]; exact hF.pc y q
  refine ⟨pc', ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hcc]
    by_cases hq : q = p
    · subst hq; simp only [Function.update_self]; exact (hF.nd q).erase x
    · rw [Function.update_of_ne hq]; exact hF.nd q
  · intro y q hyq
    rw [hcp] at hyq
    by_cases hy : y = x
    · subst hy; simp at hyq
    · rw [Function.update_of_ne hy] at hyq; exact hF.pres y q hyq
  · intro y hy
    rw [hcm] at hy
    by_cases hyx : y = x
    · subst hyx; simp at hy
    · rw [Function.update_of_ne hyx] at hy
      rw [hcp, Function.update_of_ne hyx]
      exact hF.mrk y hy
  · obtain ⟨rk, hrk⟩ := hF.rk
    refine ⟨rk, ?_⟩
    intro y q hyq
    rw [hcp] at hyq
    by_cases hy : y = x
    · subst hy; simp at hyq
    · rw [Function.update_of_ne hy] at hyq; exact hrk y q hyq
  · intro q c B hs
    have hcmem : c ∈ (h.cut x p).children q := mem_of_suffix hs
    have hcq := (pc' c q).mpr hcmem
    rw [hcp] at hcq
    have hcx : c ≠ x := by
      intro hc; subst hc; simp at hcq
    rw [Function.update_of_ne hcx] at hcq
    obtain ⟨B', hB', hBB⟩ : ∃ B', (c :: B') <:+ h.children q ∧ B.length ≤ B'.length := by
      rw [hcc] at hs
      by_cases hq : q = p
      · subst hq; simp only [Function.update_self] at hs; exact suffix_erase x c _ _ hs
      · rw [Function.update_of_ne hq] at hs; exact ⟨B, hs, le_refl _⟩
    have hold := hF.deg q c B' hB'
    rw [hδ c hcx] at hold
    rw [hcc, hcm, Function.update_of_ne hcx]
    by_cases hcp' : c = p
    · subst hcp'
      simp only [Function.update_self, if_true]
      have := List.length_erase_of_mem hxmem
      have h1 : 0 < (h.children c).length := List.length_pos_of_mem hxmem
      omega
    · rw [Function.update_of_ne hcp']
      simp only [hcp', if_false]
      omega
lemma ord_cut (h : FibHeap n) (x p : Fin n)
    (hO : ∀ y q, h.parent y = some q → y ≠ x → h.key q ≤ h.key y) : OrdOK (h.cut x p) := by
  intro y q hyq
  have hcp : (h.cut x p).parent = Function.update h.parent x none := rfl
  rw [hcp] at hyq
  by_cases hy : y = x
  · subst hy; simp at hyq
  · rw [Function.update_of_ne hy] at hyq; exact hO y q hyq hy
lemma roots_cut {h : FibHeap n} (hR : RootsOK h) (x p : Fin n) (hxp : h.parent x = some p)
    (hx : h.present x = true) : RootsOK (h.cut x p) := by
  have hcp : (h.cut x p).parent = Function.update h.parent x none := rfl
  have hcr : (h.cut x p).roots = x :: h.roots := rfl
  have hcpr : (h.cut x p).present = h.present := rfl
  unfold RootsOK
  rw [hcp, hcr, hcpr]
  refine ⟨List.nodup_cons.mpr ⟨?_, hR.1⟩, ?_⟩
  · intro hm; have := ((hR.2 x).mp hm).2; rw [hxp] at this; simp at this
  · intro y
    by_cases hy : y = x
    · subst hy; simp [hx]
    · rw [Function.update_of_ne hy, List.mem_cons]; simp only [hy, false_or]; exact hR.2 y
lemma forest_root_single {h : FibHeap n} {y : Fin n}
    (hF : ForestS h (fun w => if w = y then 1 else 0)) (hy : h.parent y = none) :
    ForestS h (fun _ => 0) := by
  refine ⟨hF.pc, hF.nd, hF.pres, hF.mrk, hF.rk, ?_⟩
  intro q c B hs
  have h1 := hF.deg q c B hs
  have hc : c ≠ y := by
    intro hc; subst hc
    have := (hF.pc c q).mpr (mem_of_suffix hs); rw [hy] at this; simp at this
  simp only [hc, if_false] at h1
  exact h1
lemma forest_mark {h : FibHeap n} {y z : Fin n}
    (hF : ForestS h (fun w => if w = y then 1 else 0)) (hyz : h.parent y = some z)
    (hm : h.marked y = false) :
    ForestS ({ h with marked := Function.update h.marked y true } : FibHeap n) (fun _ => 0) := by
  refine ⟨hF.pc, hF.nd, hF.pres, ?_, hF.rk, ?_⟩
  · intro w hw
    simp only at hw ⊢
    by_cases hwy : w = y
    · subst hwy; exact ⟨(hF.pres w z hyz).1, by rw [hyz]; simp⟩
    · rw [Function.update_of_ne hwy] at hw; exact hF.mrk w hw
  · intro q c B hs
    have h1 := hF.deg q c B hs
    simp only at hs ⊢
    by_cases hc : c = y
    · subst hc; simp only [if_true, hm] at h1; simp only [Function.update_self]; simpa using h1
    · simp only [hc, if_false] at h1; rw [Function.update_of_ne hc]; simpa using h1
lemma cascade_spec : ∀ (f : ℕ) (h : FibHeap n) (y : Fin n),
    ForestS h (fun w => if w = y then 1 else 0) → OrdOK h → RootsOK h → mcount h < f →
    ForestS (FibHeap.cascadingCut f h y).1 (fun _ => 0) ∧ OrdOK (FibHeap.cascadingCut f h y).1 ∧
    RootsOK (FibHeap.cascadingCut f h y).1 ∧
    (FibHeap.cascadingCut f h y).1.key = h.key ∧
    (FibHeap.cascadingCut f h y).1.present = h.present ∧
    (FibHeap.cascadingCut f h y).1.minimum = h.minimum ∧
    (∀ w, h.parent w = none → (FibHeap.cascadingCut f h y).1.parent w = none) ∧
    (FibHeap.cascadingCut f h y).1.roots.length = h.roots.length + (FibHeap.cascadingCut f h y).2 ∧
    mcount (FibHeap.cascadingCut f h y).1 + (FibHeap.cascadingCut f h y).2 ≤ mcount h + 1 := by
  intro f
  induction f with
  | zero => intro h y _ _ _ hm; omega
  | succ f ih =>
    intro h y hF hO hR hm
    cases hpy : h.parent y with
    | none =>
      have e : FibHeap.cascadingCut (f + 1) h y = (h, 0) := by
        simp only [FibHeap.cascadingCut, hpy]
      rw [e]
      exact ⟨forest_root_single hF hpy, hO, hR, rfl, rfl, rfl, fun w hw => hw, by simp, by simp⟩
    | some z =>
      by_cases hmy : h.marked y = true
      · have e : FibHeap.cascadingCut (f + 1) h y =
            ((FibHeap.cascadingCut f (h.cut y z) z).1, (FibHeap.cascadingCut f (h.cut y z) z).2 + 1) := by
          simp only [FibHeap.cascadingCut, hpy, hmy, if_true]
        rw [e]
        dsimp only
        have hF' := forest_cut hF y z hpy (fun c hc => by simp [hc])
        have hO' : OrdOK (h.cut y z) := ord_cut h y z (fun w q hwq _ => hO w q hwq)
        have hR' := roots_cut hR y z hpy (hF.pres y z hpy).1
        have hmc := mcount_unmark h y (h.cut y z).marked rfl hmy
        have hmc' : mcount (h.cut y z) + 1 = mcount h := hmc
        have hm' : mcount (h.cut y z) < f := by omega
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (h.cut y z) z hF' hO' hR' hm'
        have hroots : (h.cut y z).roots.length = h.roots.length + 1 := by
          show (y :: h.roots).length = _; simp
        refine ⟨a1, a2, a3, a4, a5, a6, ?_, ?_, ?_⟩
        · intro w hw
          apply a7
          show Function.update h.parent y none w = none
          by_cases hwy : w = y
          · subst hwy; simp
          · rw [Function.update_of_ne hwy]; exact hw
        · rw [a8, hroots]; ring
        · omega
      · have hmy' : h.marked y = false := by simpa using hmy
        have e : FibHeap.cascadingCut (f + 1) h y =
            ({ h with marked := Function.update h.marked y true }, 0) := by
          simp only [FibHeap.cascadingCut, hpy, hmy', Bool.false_eq_true, if_false]
        rw [e]
        refine ⟨forest_mark hF hpy hmy', hO, hR, rfl, rfl, rfl, fun w hw => hw, by simp, ?_⟩
        have := mcount_mark h y
        unfold mcount at this ⊢
        simpa using this
theorem decreaseKey_spec (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞) (hG : Good h)
    (hx : h.present x = true) (hk : k ≤ h.key x) :
    Good (h.decreaseKey x k).1 ∧ (h.decreaseKey x k).1.present = h.present ∧
    (h.decreaseKey x k).1.key = Function.update h.key x k ∧
    (h.decreaseKey x k).2 + Pot (h.decreaseKey x k).1 ≤ Pot h + 10 := by
  obtain ⟨hF, hO, hR, hM⟩ := hG
  set h1 : FibHeap n := { h with key := Function.update h.key x k } with hh1
  have hF1 : ForestS h1 (fun _ => 0) := ⟨hF.pc, hF.nd, hF.pres, hF.mrk, hF.rk, hF.deg⟩
  have hR1 : RootsOK h1 := hR
  have hpot1 : Pot h1 = Pot h := rfl
  obtain ⟨rk, hrk⟩ := hF.rk
  obtain ⟨m, hm⟩ : ∃ m, h.minimum = some m := by
    cases hmm : h.minimum with
    | none => have := hM.2 hmm x; rw [hx] at this; simp at this
    | some m => exact ⟨m, rfl⟩
  obtain ⟨hmp, hmr, hmk⟩ := hM.1 m hm
  have key1_of_ne : ∀ y, y ≠ x → h1.key y = h.key y := fun y hy => Function.update_of_ne hy _ _
  have key1_x : h1.key x = k := Function.update_self _ _ _
  have ordx : ∀ y q, h.parent y = some q → y ≠ x → h1.key q ≤ h1.key y := by
    intro y q hyq hyx
    rw [key1_of_ne y hyx]
    by_cases hqx : q = x
    · subst hqx; rw [key1_x]; exact hk.trans (hO y q hyq)
    · rw [key1_of_ne q hqx]; exact hO y q hyq
  cases hpx : h.parent x with
  | none =>
    have e : h.decreaseKey x k = (h1.offerMin x, 1) := by
      simp only [FibHeap.decreaseKey, hh1, hpx]
    rw [e]
    have hs := offerMin_same h1 x
    have hO1 : OrdOK h1 := by
      intro y q hyq
      have hyx : y ≠ x := by intro hyx; subst hyx; rw [hpx] at hyq; simp at hyq
      exact ordx y q hyq hyx
    refine ⟨⟨forest_same hF1 hs, ord_same hO1 hs, roots_same hR1 hs, ?_⟩, hs.2.1, hs.1, ?_⟩
    · apply minOK_offerMin h1 x hx hpx
      · intro m' hm'
        have hm'' : h.minimum = some m' := hm'
        rw [hm] at hm''; simp only [Option.some.injEq] at hm''; subst hm''
        refine ⟨hmp, hmr, ?_⟩
        intro y hyx hy
        rw [key1_of_ne y hyx]
        by_cases hmx : m = x
        · rw [hmx, key1_x]; exact hk.trans (hmx ▸ hmk y hy)
        · rw [key1_of_ne m hmx]; exact hmk y hy
      · intro hc; have hc' : h.minimum = none := hc; rw [hm] at hc'; simp at hc'
    · rw [pot_same hs, hpot1]; omega
  | some p =>
    have hpx' : p ≠ x := by
      intro hp; subst hp; have := hrk p p hpx; omega
    by_cases hlt : k < h1.key p
    · have e : h.decreaseKey x k =
          ((FibHeap.cascadingCut (n + 1) (h1.cut x p) p).1.offerMin x,
            3 + (FibHeap.cascadingCut (n + 1) (h1.cut x p) p).2) := by
        simp only [FibHeap.decreaseKey, hh1, hpx]
        rw [if_pos hlt]
      rw [e]
      have hF2 := forest_cut hF1 x p hpx (fun _ _ => rfl)
      have hO2 : OrdOK (h1.cut x p) := ord_cut h1 x p ordx
      have hR2 := roots_cut hR1 x p hpx hx
      have hmc2 : mcount (h1.cut x p) ≤ mcount h := by
        unfold mcount
        apply mcount_le_of
        intro w hw
        show h.marked w = true
        change Function.update h.marked x false w = true at hw
        by_cases hwx : w = x
        · subst hwx; simp at hw
        · rwa [Function.update_of_ne hwx] at hw
      have hm2 : mcount (h1.cut x p) < n + 1 := by have := mcount_le_card h; omega
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := cascade_spec (n + 1) (h1.cut x p) p hF2 hO2 hR2 hm2
      set r := FibHeap.cascadingCut (n + 1) (h1.cut x p) p with hr
      have hs := offerMin_same r.1 x
      have hxr : r.1.parent x = none := a7 x (by show Function.update h.parent x none x = none; simp)
      have hmx : m ≠ x := by intro hmx; subst hmx; rw [hmr] at hpx; simp at hpx
      refine ⟨⟨forest_same a1 hs, ord_same a2 hs, roots_same a3 hs, ?_⟩, ?_, ?_, ?_⟩
      · apply minOK_offerMin r.1 x (by rw [a5]; exact hx) hxr
        · intro m' hm'
          rw [a6] at hm'
          have hm'' : h.minimum = some m' := hm'
          rw [hm] at hm''; simp only [Option.some.injEq] at hm''; subst hm''
          refine ⟨by rw [a5]; exact hmp, ?_, ?_⟩
          · apply a7
            show Function.update h.parent x none m = none
            rw [Function.update_of_ne hmx]; exact hmr
          · intro y hyx hy
            rw [a4]
            show h1.key m ≤ h1.key y
            rw [key1_of_ne y hyx, key1_of_ne m hmx]
            rw [a5] at hy
            exact hmk y hy
        · intro hc; rw [a6] at hc; have hc' : h.minimum = none := hc; rw [hm] at hc'; simp at hc'
      · rw [hs.2.1, a5]; rfl
      · rw [hs.1, a4]; rfl
      · rw [pot_same hs]
        unfold Pot at hpot1 ⊢
        have hroots2 : (h1.cut x p).roots.length = h.roots.length + 1 := by
          show (x :: h.roots).length = _; simp
        rw [a8, hroots2]
        omega
    · have e : h.decreaseKey x k = (h1, 2) := by
        simp only [FibHeap.decreaseKey, hh1, hpx]
        rw [if_neg hlt]
      rw [e]
      have hkp : h.key p ≤ k := by rw [key1_of_ne p hpx'] at hlt; exact not_lt.mp hlt
      have hO1 : OrdOK h1 := by
        intro y q hyq
        by_cases hyx : y = x
        · subst hyx; rw [hpx] at hyq; simp only [Option.some.injEq] at hyq; subst hyq
          rw [key1_x, key1_of_ne _ hpx']; exact hkp
        · exact ordx y q hyq hyx
      have hmx : m ≠ x := by intro hmx; subst hmx; rw [hmr] at hpx; simp at hpx
      refine ⟨⟨hF1, hO1, hR1, ?_, ?_⟩, rfl, rfl, ?_⟩
      · intro m' hm'
        have hm'' : h.minimum = some m' := hm'
        rw [hm] at hm''; simp only [Option.some.injEq] at hm''; subst hm''
        refine ⟨hmp, hmr, ?_⟩
        intro y hy
        rw [key1_of_ne m hmx]
        by_cases hyx : y = x
        · subst hyx; rw [key1_x]
          exact (hmk p (hF.pres y p hpx).2).trans hkp
        · rw [key1_of_ne y hyx]; exact hmk y hy
      · intro hc; have hc' : h.minimum = none := hc; rw [hm] at hc'; simp at hc'
      · rw [hpot1]; omega
theorem good_empty : Good (FibHeap.empty : FibHeap n) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨fun _ => 0, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro y p; simp [FibHeap.empty]
  · intro p; simp [FibHeap.empty]
  · intro y p hy; simp [FibHeap.empty] at hy
  · intro y hy; simp [FibHeap.empty] at hy
  · intro y p hy; simp [FibHeap.empty] at hy
  · intro p c B hs; have := mem_of_suffix hs; simp [FibHeap.empty] at this
  · intro y p hy; simp [FibHeap.empty] at hy
  · refine ⟨by simp [FibHeap.empty], ?_⟩
    intro y; simp [FibHeap.empty]
  · refine ⟨?_, ?_⟩
    · intro m hm; simp [FibHeap.empty] at hm
    · intro _ y; simp [FibHeap.empty]
theorem empty_heap (h : FibHeap n) (hG : Good h) (hno : ∀ x, h.present x = false) :
    Pot h = 0 ∧ h.deleteMin = (h, none, 1) := by
  obtain ⟨hF, hO, hR, hM⟩ := hG
  have hmin : h.minimum = none := by
    cases hmm : h.minimum with
    | none => rfl
    | some m => have := (hM.1 m hmm).1; rw [hno m] at this; simp at this
  refine ⟨?_, ?_⟩
  · have hr : h.roots = [] := by
      cases hrr : h.roots with
      | nil => rfl
      | cons a l =>
        have : a ∈ h.roots := by rw [hrr]; simp
        have := ((hR.2 a).mp this).1; rw [hno a] at this; simp at this
    have hmc : mcount h = 0 := by
      unfold mcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      have := (hF.mrk y hy).1; rw [hno y] at this; simp at this
    unfold Pot; rw [hr, hmc]; simp
  · simp only [FibHeap.deleteMin, hmin]
theorem insert_spec (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞) (hG : Good h)
    (hx : h.present x = false) :
    Good (h.insert x k).1 ∧ (h.insert x k).1.present = Function.update h.present x true ∧
    (h.insert x k).1.key = Function.update h.key x k ∧
    (h.insert x k).2 + Pot (h.insert x k).1 ≤ Pot h + 3 := by
  obtain ⟨hF, hO, hR, hM⟩ := hG
  have hpx : h.parent x = none := by
    cases hp : h.parent x with
    | none => rfl
    | some p => have := (hF.pres x p hp).1; rw [hx] at this; simp at this
  have hcx : h.children x = [] := by
    cases hc : h.children x with
    | nil => rfl
    | cons c l =>
      have : c ∈ h.children x := by rw [hc]; simp
      have := (hF.pres c x ((hF.pc c x).mpr this)).2; rw [hx] at this; simp at this
  have hmx : h.marked x = false := by
    cases hm : h.marked x with
    | false => rfl
    | true => have := (hF.mrk x hm).1; rw [hx] at this; simp at this
  have no_child_of_x : ∀ y, h.parent y ≠ some x := by
    intro y hy; have := (hF.pres y x hy).2; rw [hx] at this; simp at this
  set h1 : FibHeap n :=
    { h with key := Function.update h.key x k, present := Function.update h.present x true,
             parent := Function.update h.parent x none, children := Function.update h.children x [],
             marked := Function.update h.marked x false, roots := x :: h.roots } with hh1
  have e : h.insert x k = (h1.offerMin x, 1) := rfl
  rw [e]
  have p1 : h1.parent = h.parent := by
    rw [hh1]; simp only; rw [← hpx, Function.update_eq_self]
  have c1 : h1.children = h.children := by
    rw [hh1]; simp only; rw [← hcx, Function.update_eq_self]
  have m1 : h1.marked = h.marked := by
    rw [hh1]; simp only; rw [← hmx, Function.update_eq_self]
  have pr1 : h1.present = Function.update h.present x true := rfl
  have k1 : h1.key = Function.update h.key x k := rfl
  have r1 : h1.roots = x :: h.roots := rfl
  have hF1 : ForestS h1 (fun _ => 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p1, c1]; exact hF.pc
    · rw [c1]; exact hF.nd
    · intro y q hyq
      rw [p1] at hyq
      rw [pr1]
      obtain ⟨a, b⟩ := hF.pres y q hyq
      constructor
      · by_cases hyx : y = x
        · subst hyx; simp
        · rw [Function.update_of_ne hyx]; exact a
      · by_cases hqx : q = x
        · subst hqx; simp
        · rw [Function.update_of_ne hqx]; exact b
    · intro y hy
      rw [m1] at hy
      rw [pr1, p1]
      have hyx : y ≠ x := by intro hyx; subst hyx; rw [hmx] at hy; simp at hy
      rw [Function.update_of_ne hyx]; exact hF.mrk y hy
    · rw [p1]; exact hF.rk
    · unfold DegOK; rw [c1, m1]; exact hF.deg
  have hO1 : OrdOK h1 := by
    intro y q hyq
    rw [p1] at hyq
    have hyx : y ≠ x := by intro hyx; subst hyx; rw [hpx] at hyq; simp at hyq
    have hqx : q ≠ x := by intro hqx; subst hqx; exact no_child_of_x y hyq
    rw [k1, Function.update_of_ne hyx, Function.update_of_ne hqx]
    exact hO y q hyq
  have hR1 : RootsOK h1 := by
    unfold RootsOK
    rw [r1, pr1, p1]
    refine ⟨List.nodup_cons.mpr ⟨?_, hR.1⟩, ?_⟩
    · intro hm; have := ((hR.2 x).mp hm).1; rw [hx] at this; simp at this
    · intro y
      by_cases hyx : y = x
      · subst hyx; simp [hpx]
      · rw [Function.update_of_ne hyx, List.mem_cons]; simp only [hyx, false_or]; exact hR.2 y
  have hs := offerMin_same h1 x
  refine ⟨⟨forest_same hF1 hs, ord_same hO1 hs, roots_same hR1 hs, ?_⟩, hs.2.1, hs.1, ?_⟩
  · apply minOK_offerMin h1 x (by rw [pr1]; simp) (by rw [p1]; exact hpx)
    · intro m hm
      have hm' : h.minimum = some m := hm
      obtain ⟨hmp, hmr, hmk⟩ := hM.1 m hm'
      have hmx' : m ≠ x := by intro hmx'; subst hmx'; rw [hx] at hmp; simp at hmp
      refine ⟨by rw [pr1, Function.update_of_ne hmx']; exact hmp, by rw [p1]; exact hmr, ?_⟩
      intro y hyx hy
      rw [pr1, Function.update_of_ne hyx] at hy
      rw [k1, Function.update_of_ne hyx, Function.update_of_ne hmx']
      exact hmk y hy
    · intro hm y hyx
      have hm' : h.minimum = none := hm
      rw [pr1, Function.update_of_ne hyx]; exact hM.2 hm' y
  · rw [pot_same hs]
    unfold Pot mcount
    rw [r1, m1]
    simp only [List.length_cons]
    omega
end FHX
open scoped ENNReal
open ExactDynamicSSSP.ExpectedUpdate
namespace FHX
variable {n : ℕ}
section link
variable (g : FibHeap n) (c p : Fin n)
@[simp] lemma link_parent : (g.link c p).parent = Function.update g.parent c (some p) := rfl
@[simp] lemma link_children :
    (g.link c p).children = Function.update g.children p (c :: g.children p) := rfl
@[simp] lemma link_marked : (g.link c p).marked = Function.update g.marked c false := rfl
@[simp] lemma link_key : (g.link c p).key = g.key := rfl
@[simp] lemma link_present : (g.link c p).present = g.present := rfl
@[simp] lemma link_minimum : (g.link c p).minimum = g.minimum := rfl
@[simp] lemma link_roots : (g.link c p).roots = g.roots := rfl
end link
lemma ne_of_child {g : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS g δ) {c p : Fin n}
    (h : c ∈ g.children p) : c ≠ p := by
  obtain ⟨rk, hrk⟩ := hF.rk
  have := hrk c p ((hF.pc c p).mpr h)
  intro e; subst e; omega
lemma not_child_of_root {g : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS g δ) {c p : Fin n}
    (hc : g.parent c = none) : c ∉ g.children p := by
  intro hm; have := (hF.pc c p).mpr hm; rw [hc] at this; simp at this
lemma link_forest {g : FibHeap n} (hF : ForestS g (fun _ => 0)) (hO : OrdOK g) {a b : Fin n}
    (hab : b ≠ a) (hpa : g.present a = true) (hpb : g.present b = true)
    (hra : g.parent a = none) (hrb : g.parent b = none)
    (hdeg : (g.children a).length ≤ (g.children b).length) (hk : g.key a ≤ g.key b) :
    ForestS (g.link b a) (fun _ => 0) ∧ OrdOK (g.link b a) := by
  have hbna : b ∉ g.children a := not_child_of_root hF hrb
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y p
    simp only [link_parent, link_children, Function.update_apply]
    by_cases hy : y = b
    · by_cases hp : p = a
      · simp [hy, hp]
      · simp only [hy, if_true, if_neg hp, Option.some.injEq]
        constructor
        · intro e; exact absurd e.symm hp
        · intro hm; exact absurd hm (not_child_of_root hF hrb)
    · rw [if_neg hy]
      by_cases hp : p = a
      · simp only [hp, if_true, List.mem_cons, hy, false_or]; exact hF.pc y a
      · rw [if_neg hp]; exact hF.pc y p
  · intro p
    simp only [link_children, Function.update_apply]
    split_ifs with hp
    · subst hp; exact List.nodup_cons.mpr ⟨hbna, hF.nd p⟩
    · exact hF.nd p
  · intro y p hyp
    simp only [link_parent, link_present, Function.update_apply] at hyp ⊢
    split_ifs at hyp with hy
    · simp only [Option.some.injEq] at hyp; subst hyp; subst hy; exact ⟨hpb, hpa⟩
    · exact hF.pres y p hyp
  · intro y hy
    simp only [link_marked, link_parent, link_present, Function.update_apply] at hy ⊢
    by_cases hyb : y = b
    · subst hyb; simp at hy
    · rw [if_neg hyb] at hy ⊢; exact hF.mrk y hy
  · obtain ⟨rk, hrk⟩ := hF.rk
    refine ⟨Function.update rk a (max (rk a) (rk b + 1)), ?_⟩
    intro y p hyp
    simp only [link_parent, Function.update_apply] at hyp
    split_ifs at hyp with hy
    · simp only [Option.some.injEq] at hyp
      subst hyp; subst hy
      simp only [Function.update_apply, if_neg hab, if_true]
      omega
    · have h1 := hrk y p hyp
      have hya : y ≠ a := by intro e; subst e; rw [hra] at hyp; simp at hyp
      simp only [Function.update_apply, if_neg hya]
      split_ifs with hpa
      · subst hpa; omega
      · omega
  · intro p c B hs
    simp only [link_children, link_marked, Function.update_apply] at hs ⊢
    by_cases hp : p = a
    · rw [if_pos hp] at hs
      rcases List.suffix_cons_iff.mp hs with h1 | h1
      · simp only [List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [if_neg hab, if_true]
        subst hp; simpa using hdeg
      · subst hp
        have hc := mem_of_suffix h1
        have hca : c ≠ p := ne_of_child hF hc
        have hcb : c ≠ b := by
          intro e; subst e; exact hbna hc
        simp only [if_neg hca, if_neg hcb]
        exact hF.deg p c B h1
    · rw [if_neg hp] at hs
      have hc := mem_of_suffix hs
      have hcp := (hF.pc c p).mpr hc
      have hca : c ≠ a := by intro e; subst e; rw [hra] at hcp; simp at hcp
      have hcb : c ≠ b := by intro e; subst e; rw [hrb] at hcp; simp at hcp
      simp only [if_neg hca, if_neg hcb]
      exact hF.deg p c B hs
  · intro y p hyp
    simp only [link_parent, link_key, Function.update_apply] at hyp ⊢
    split_ifs at hyp with hy
    · simp only [Option.some.injEq] at hyp; subst hyp; subst hy; exact hk
    · exact hO y p hyp
def cnt (t : ℕ → Option (Fin n)) (S : ℕ) : ℕ :=
  ((Finset.range S).filter fun e => (t e).isSome).card
def InTab (t : ℕ → Option (Fin n)) (w : Fin n) : Prop := ∃ e, t e = some w
structure TabOK (g : FibHeap n) (t : ℕ → Option (Fin n)) (S : ℕ) : Prop where
  ent : ∀ d o, t d = some o → (g.children o).length = d ∧ g.present o = true ∧ g.parent o = none
  out : ∀ e, S ≤ e → t e = none
lemma cnt_extend (t : ℕ → Option (Fin n)) (S S' : ℕ) (hout : ∀ e, S ≤ e → t e = none)
    (hS : S ≤ S') : cnt t S' = cnt t S := by
  unfold cnt
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    rw [hout e (by omega)] at h2; simp at h2
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
lemma cnt_update_some (t : ℕ → Option (Fin n)) (S d : ℕ) (r : Fin n) (hd : d < S)
    (htd : t d = none) : cnt (Function.update t d (some r)) S = cnt t S + 1 := by
  unfold cnt
  have : ((Finset.range S).filter fun e => (Function.update t d (some r) e).isSome) =
      insert d ((Finset.range S).filter fun e => (t e).isSome) := by
    ext e
    by_cases he : e = d
    · subst he; simp [hd]
    · simp [Function.update_apply, he]
  rw [this, Finset.card_insert_of_notMem]
  simp [htd]
lemma cnt_update_none (t : ℕ → Option (Fin n)) (S d : ℕ) (o : Fin n) (hd : d < S)
    (htd : t d = some o) : cnt (Function.update t d none) S + 1 = cnt t S := by
  unfold cnt
  have : ((Finset.range S).filter fun e => (Function.update t d none e).isSome) =
      ((Finset.range S).filter fun e => (t e).isSome).erase d := by
    ext e
    by_cases he : e = d
    · subst he; simp
    · simp [Function.update_apply, he]
  rw [this, Finset.card_erase_add_one]
  simp [htd, hd]
lemma inTab_update_none {t : ℕ → Option (Fin n)} {d : ℕ} {w : Fin n}
    (h : InTab (Function.update t d none) w) : InTab t w := by
  obtain ⟨e, he⟩ := h
  by_cases hed : e = d
  · subst hed; simp at he
  · rw [Function.update_apply, if_neg hed] at he; exact ⟨e, he⟩
lemma tab_inj {g : FibHeap n} {t : ℕ → Option (Fin n)} {S : ℕ} (hT : TabOK g t S) {d e : ℕ}
    {o : Fin n} (h1 : t d = some o) (h2 : t e = some o) : d = e := by
  rw [← (hT.ent d o h1).1, ← (hT.ent e o h2).1]
structure TIPost (M0 : Fin n → Bool) (g : FibHeap n) (t : ℕ → Option (Fin n)) (r : Fin n) (S : ℕ)
    (res : FibHeap n × (ℕ → Option (Fin n)) × ℕ × ℕ) : Prop where
  forest : ForestS res.1 (fun _ => 0)
  ord : OrdOK res.1
  mono : ∀ w, res.1.marked w = true → M0 w = true
  key : res.1.key = g.key
  present : res.1.present = g.present
  minimum : res.1.minimum = g.minimum
  tab : TabOK res.1 res.2.1 (max S (res.2.2.1 + 1))
  top : ∃ o, res.2.1 res.2.2.1 = some o
  frame : ∀ w, ¬ InTab t w → w ≠ r → res.1.parent w = g.parent w ∧
    res.1.children w = g.children w ∧ res.1.marked w = g.marked w
  sub : ∀ w, InTab res.2.1 w → InTab t w ∨ w = r
  keep : ∀ w, (InTab t w ∨ w = r) → res.1.parent w = none → InTab res.2.1 w
  count : cnt res.2.1 (max S (res.2.2.1 + 1)) + res.2.2.2 = cnt t S + 1
structure TIPre (M0 : Fin n → Bool) (g : FibHeap n) (t : ℕ → Option (Fin n)) (r : Fin n)
    (d S : ℕ) : Prop where
  forest : ForestS g (fun _ => 0)
  ord : OrdOK g
  mono : ∀ w, g.marked w = true → M0 w = true
  tab : TabOK g t S
  pr : g.present r = true
  rr : g.parent r = none
  dr : (g.children r).length = d
  nr : ∀ e, t e ≠ some r
lemma ti_none (M0 : Fin n → Bool) (g : FibHeap n) (t : ℕ → Option (Fin n)) (r : Fin n) (d S : ℕ)
    (hP : TIPre M0 g t r d S) (htd : t d = none) :
    TIPost M0 g t r S (g, Function.update t d (some r), d, 0) := by
  refine ⟨hP.forest, hP.ord, hP.mono, rfl, rfl, rfl, ⟨?_, ?_⟩, ⟨r, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro e o he
    dsimp only at he ⊢
    by_cases hed : e = d
    · subst hed; simp only [Function.update_self, Option.some.injEq] at he; subst he
      exact ⟨hP.dr, hP.pr, hP.rr⟩
    · rw [Function.update_apply, if_neg hed] at he; exact hP.tab.ent e o he
  · intro e he
    dsimp only at he ⊢
    have hed : e ≠ d := by omega
    rw [Function.update_apply, if_neg hed]; exact hP.tab.out e (by omega)
  · intro w _ _; exact ⟨rfl, rfl, rfl⟩
  · rintro w ⟨e, he⟩
    dsimp only at he
    by_cases hed : e = d
    · subst hed; simp only [Function.update_self, Option.some.injEq] at he; exact Or.inr he.symm
    · rw [Function.update_apply, if_neg hed] at he; exact Or.inl ⟨e, he⟩
  · rintro w (⟨e, he⟩ | rfl) _
    · have hed : e ≠ d := by intro h; subst h; rw [htd] at he; simp at he
      exact ⟨e, by show Function.update t d (some r) e = some w; rw [Function.update_apply, if_neg hed]; exact he⟩
    · exact ⟨d, by simp⟩
  · show cnt (Function.update t d (some r)) (max S (d + 1)) + 0 = cnt t S + 1
    rw [cnt_update_some t _ d r (by omega) htd, cnt_extend t S _ hP.tab.out (le_max_left _ _)]
lemma ti_pre_step (M0 : Fin n → Bool) (g : FibHeap n) (t : ℕ → Option (Fin n)) (r : Fin n)
    (d S : ℕ) (hP : TIPre M0 g t r d S) (o a b : Fin n) (htd : t d = some o)
    (hab : (a = o ∧ b = r) ∨ (a = r ∧ b = o)) (hk : g.key a ≤ g.key b) :
    TIPre M0 (g.link b a) (Function.update t d none) a (d + 1) S := by
  obtain ⟨hdo, hpo, hro⟩ := hP.tab.ent d o htd
  have hor : o ≠ r := by intro e; subst e; exact hP.nr d htd
  have hba : b ≠ a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hor.symm; exact hor]
  have hpa : g.present a = true := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hpo; exact hP.pr]
  have hpb : g.present b = true := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hP.pr; exact hpo]
  have hra : g.parent a = none := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hro; exact hP.rr]
  have hrb : g.parent b = none := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hP.rr; exact hro]
  have hda : (g.children a).length = d := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hdo; exact hP.dr]
  have hdb : (g.children b).length = d := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hP.dr; exact hdo]
  obtain ⟨hF', hO'⟩ := link_forest hP.forest hP.ord hba hpa hpb hra hrb (by omega) hk
  refine ⟨hF', hO', ?_, ⟨?_, ?_⟩, hpa, ?_, ?_, ?_⟩
  · intro w hw
    simp only [link_marked, Function.update_apply] at hw
    by_cases hwb : w = b
    · subst hwb; simp at hw
    · rw [if_neg hwb] at hw; exact hP.mono w hw
  · intro e o' he
    have hed : e ≠ d := by intro h; subst h; simp at he
    rw [Function.update_apply, if_neg hed] at he
    have ho'o : o' ≠ o := by intro h; subst h; exact hed (tab_inj hP.tab he htd)
    have ho'r : o' ≠ r := by intro h; subst h; exact hP.nr e he
    have ho'a : o' ≠ a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have ho'b : o' ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨q1, q2, q3⟩ := hP.tab.ent e o' he
    simp only [link_children, link_present, link_parent, Function.update_apply, if_neg ho'a,
      if_neg ho'b]
    exact ⟨q1, q2, q3⟩
  · intro e he
    rw [Function.update_apply]
    split_ifs
    · rfl
    · exact hP.tab.out e he
  · simp only [link_parent, Function.update_apply, if_neg hba.symm]; exact hra
  · simp only [link_children, Function.update_self, List.length_cons, hda]
  · intro e he
    have hed : e ≠ d := by intro h; subst h; simp at he
    rw [Function.update_apply, if_neg hed] at he
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hed (tab_inj hP.tab he htd)
    · exact hP.nr e he
lemma ti_post_step (M0 : Fin n → Bool) (g : FibHeap n) (t : ℕ → Option (Fin n)) (r : Fin n)
    (d S : ℕ) (hP : TIPre M0 g t r d S) (o a b : Fin n) (htd : t d = some o)
    (hab : (a = o ∧ b = r) ∨ (a = r ∧ b = o))
    (res : FibHeap n × (ℕ → Option (Fin n)) × ℕ × ℕ)
    (hR : TIPost M0 (g.link b a) (Function.update t d none) a S res) :
    TIPost M0 g t r S (res.1, res.2.1, res.2.2.1, res.2.2.2 + 1) := by
  have hor : o ≠ r := by intro e; subst e; exact hP.nr d htd
  have hba : b ≠ a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hor.symm; exact hor]
  have hdS : d < S := by
    by_contra hc; rw [hP.tab.out d (by omega)] at htd; simp at htd
  have hbT : ¬ InTab (Function.update t d none) b := by
    rintro ⟨e, he⟩
    have hed : e ≠ d := by intro h; subst h; simp at he
    rw [Function.update_apply, if_neg hed] at he
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP.nr e he
    · exact hed (tab_inj hP.tab he htd)
  have haT : InTab t a ∨ a = r := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨d, htd⟩
    · exact Or.inr rfl
  refine ⟨hR.forest, hR.ord, hR.mono, hR.key, hR.present, hR.minimum, hR.tab, hR.top, ?_, ?_, ?_, ?_⟩
  · intro w hw hwr
    have hwa : w ≠ a := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro h; subst h; exact hw ⟨d, htd⟩
      · exact hwr
    have hwb : w ≠ b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwr
      · intro h; subst h; exact hw ⟨d, htd⟩
    obtain ⟨f1, f2, f3⟩ := hR.frame w (fun h => hw (inTab_update_none h)) hwa
    simp only [link_parent, link_children, link_marked, Function.update_apply, if_neg hwa,
      if_neg hwb] at f1 f2 f3
    exact ⟨f1, f2, f3⟩
  · intro w hw
    rcases hR.sub w hw with h | h
    · exact Or.inl (inTab_update_none h)
    · subst h; exact haT
  · intro w hw hwn
    by_cases hwb : w = b
    · subst hwb
      have f1 := (hR.frame w hbT hba).1
      rw [hwn] at f1
      simp at f1
    · apply hR.keep w _ hwn
      rcases hw with ⟨e, he⟩ | rfl
      · by_cases hed : e = d
        · subst hed; rw [htd] at he; simp only [Option.some.injEq] at he; subst he
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact absurd rfl hwb
        · exact Or.inl ⟨e, by rw [Function.update_apply, if_neg hed]; exact he⟩
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hwb
        · exact Or.inr rfl
  · have h1 := hR.count
    have h2 := cnt_update_none t S d o hdS htd
    show cnt res.2.1 (max S (res.2.2.1 + 1)) + (res.2.2.2 + 1) = cnt t S + 1
    omega
lemma tableInsert_spec (M0 : Fin n → Bool) : ∀ (f : ℕ) (g : FibHeap n) (t : ℕ → Option (Fin n))
    (r : Fin n) (d S : ℕ), TIPre M0 g t r d S → n + 1 ≤ d + f →
    TIPost M0 g t r S (FibHeap.tableInsert f g t r d) := by
  intro f
  induction f with
  | zero =>
    intro g t r d S hP hf
    have := (hP.forest.nd r).length_le_card
    rw [hP.dr, Fintype.card_fin] at this
    omega
  | succ f ih =>
    intro g t r d S hP hf
    cases htd : t d with
    | none =>
      simp only [FibHeap.tableInsert, htd]
      exact ti_none M0 g t r d S hP htd
    | some o =>
      simp only [FibHeap.tableInsert, htd]
      by_cases hk : g.key o < g.key r
      · simp only [hk, if_true]
        have hab : (o = o ∧ r = r) ∨ (o = r ∧ r = o) := Or.inl ⟨rfl, rfl⟩
        exact ti_post_step M0 g t r d S hP o o r htd hab _
          (ih _ _ _ _ _ (ti_pre_step M0 g t r d S hP o o r htd hab hk.le) (by omega))
      · simp only [hk, if_false]
        have hab : (r = o ∧ o = r) ∨ (r = r ∧ o = o) := Or.inr ⟨rfl, rfl⟩
        exact ti_post_step M0 g t r d S hP o r o htd hab _
          (ih _ _ _ _ _ (ti_pre_step M0 g t r d S hP o r o htd hab (not_lt.mp hk)) (by omega))
end FHX
open scoped ENNReal
open ExactDynamicSSSP.ExpectedUpdate
namespace FHX
variable {n : ℕ}
structure CI (M0 P : Fin n → Bool) (K : Fin n → ℝ≥0∞) (D : ℕ) (g : FibHeap n)
    (t : ℕ → Option (Fin n)) (S : ℕ) (rs : List (Fin n)) : Prop where
  forest : ForestS g (fun _ => 0)
  ord : OrdOK g
  mono : ∀ w, g.marked w = true → M0 w = true
  pres : g.present = P
  key : g.key = K
  minn : g.minimum = none
  tab : TabOK g t S
  rnd : rs.Nodup
  rsok : ∀ r ∈ rs, g.present r = true ∧ g.parent r = none ∧ ¬ InTab t r
  cover : ∀ w, g.present w = true → g.parent w = none → w ∈ rs ∨ InTab t w
  sb : S ≤ D + 1
lemma consolidate_spec (M0 P : Fin n → Bool) (K : Fin n → ℝ≥0∞) (D : ℕ)
    (HD : ∀ g : FibHeap n, ForestS g (fun _ => 0) → g.present = P → ∀ x, g.present x = true →
      (g.children x).length ≤ D) :
    ∀ (rs : List (Fin n)) (g : FibHeap n) (t : ℕ → Option (Fin n)) (S c : ℕ),
    CI M0 P K D g t S rs →
    CI M0 P K D (FibHeap.consolidateRoots (n + 1) rs g t S c).1
      (FibHeap.consolidateRoots (n + 1) rs g t S c).2.1
      (FibHeap.consolidateRoots (n + 1) rs g t S c).2.2.1 [] ∧
    (FibHeap.consolidateRoots (n + 1) rs g t S c).2.2.2 +
      cnt (FibHeap.consolidateRoots (n + 1) rs g t S c).2.1
        (FibHeap.consolidateRoots (n + 1) rs g t S c).2.2.1 = c + cnt t S + 2 * rs.length := by
  intro rs
  induction rs with
  | nil => intro g t S c hC; simp only [FibHeap.consolidateRoots]; exact ⟨hC, by simp⟩
  | cons r rs ih =>
    intro g t S c hC
    obtain ⟨hpr, hrr, hnr⟩ := hC.rsok r (by simp)
    have hP : TIPre M0 g t r (g.children r).length S :=
      ⟨hC.forest, hC.ord, hC.mono, hC.tab, hpr, hrr, rfl, fun e he => hnr ⟨e, he⟩⟩
    have hT := tableInsert_spec M0 (n + 1) g t r _ S hP (by omega)
    have hrs := List.nodup_cons.mp hC.rnd
    have hC' : CI M0 P K D (FibHeap.tableInsert (n + 1) g t r (g.children r).length).1
        (FibHeap.tableInsert (n + 1) g t r (g.children r).length).2.1
        (max S ((FibHeap.tableInsert (n + 1) g t r (g.children r).length).2.2.1 + 1)) rs := by
      refine ⟨hT.forest, hT.ord, hT.mono, hT.present.trans hC.pres, hT.key.trans hC.key,
        hT.minimum.trans hC.minn, hT.tab, hrs.2, ?_, ?_, ?_⟩
      · intro r' hr'
        have hr'r : r' ≠ r := by intro e; subst e; exact hrs.1 hr'
        obtain ⟨q1, q2, q3⟩ := hC.rsok r' (by simp [hr'])
        obtain ⟨f1, -, -⟩ := hT.frame r' q3 hr'r
        refine ⟨by rw [hT.present]; exact q1, f1.trans q2, ?_⟩
        intro hin
        rcases hT.sub r' hin with h | h
        · exact q3 h
        · exact hr'r h
      · intro w hw hwn
        by_cases hw' : InTab t w ∨ w = r
        · exact Or.inr (hT.keep w hw' hwn)
        · obtain ⟨hw1, hw2⟩ := not_or.mp hw'
          obtain ⟨f1, -, -⟩ := hT.frame w hw1 hw2
          rcases hC.cover w (by rw [← hT.present]; exact hw) (f1.symm.trans hwn) with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h hw2
            · exact Or.inl h
          · exact absurd h hw1
      · obtain ⟨o, ho⟩ := hT.top
        have h1 := hT.tab.ent _ o ho
        have hd := HD _ hT.forest (hT.present.trans hC.pres) o h1.2.1
        have := hC.sb
        omega
    obtain ⟨h1, h2⟩ := ih _ _ _ (c + 1 + (FibHeap.tableInsert (n + 1) g t r (g.children r).length).2.2.2) hC'
    have h3 := hT.count
    refine ⟨h1, ?_⟩
    simp only [FibHeap.consolidateRoots, List.length_cons]
    omega
def h1Of (h : FibHeap n) (z : Fin n) : FibHeap n :=
  { h with present := Function.update h.present z false,
           children := Function.update h.children z [],
           parent := fun y => if y ∈ h.children z then none else h.parent y,
           marked := fun y => if y ∈ h.children z then false else h.marked y,
           roots := [], minimum := none }
lemma h1_forest (h : FibHeap n) (z : Fin n) (hF : ForestS h (fun _ => 0)) (hO : OrdOK h)
    (hzr : h.parent z = none) :
    ForestS (h1Of h z) (fun _ => 0) ∧ OrdOK (h1Of h z) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y p
    simp only [h1Of, Function.update_apply]
    by_cases hy : y ∈ h.children z
    · rw [if_pos hy]
      have hyz := (hF.pc y z).mpr hy
      by_cases hp : p = z
      · rw [if_pos hp]; simp
      · rw [if_neg hp]
        constructor
        · intro e; simp at e
        · intro hm; rw [(hF.pc y p).mpr hm] at hyz; exact absurd (Option.some.inj hyz) hp
    · rw [if_neg hy]
      by_cases hp : p = z
      · rw [if_pos hp]
        constructor
        · intro e; exact absurd ((hF.pc y p).mp e) (hp ▸ hy)
        · intro e; simp at e
      · rw [if_neg hp]; exact hF.pc y p
  · intro p
    simp only [h1Of, Function.update_apply]
    split_ifs
    · exact List.nodup_nil
    · exact hF.nd p
  · intro y p hyp
    simp only [h1Of, Function.update_apply] at hyp ⊢
    by_cases hy : y ∈ h.children z
    · rw [if_pos hy] at hyp; simp at hyp
    rw [if_neg hy] at hyp
    obtain ⟨a1, a2⟩ := hF.pres y p hyp
    have hyz : y ≠ z := by intro e; subst e; rw [hzr] at hyp; simp at hyp
    have hpz : p ≠ z := by intro e; subst e; exact hy ((hF.pc y _).mp hyp)
    rw [if_neg hyz, if_neg hpz]; exact ⟨a1, a2⟩
  · intro y hy
    simp only [h1Of, Function.update_apply] at hy ⊢
    by_cases hyk : y ∈ h.children z
    · rw [if_pos hyk] at hy; simp at hy
    rw [if_neg hyk] at hy ⊢
    obtain ⟨a1, a2⟩ := hF.mrk y hy
    have hyz : y ≠ z := by intro e; subst e; exact a2 hzr
    rw [if_neg hyz]; exact ⟨a1, a2⟩
  · obtain ⟨rk, hrk⟩ := hF.rk
    refine ⟨rk, ?_⟩
    intro y p hyp
    simp only [h1Of] at hyp
    by_cases hy : y ∈ h.children z
    · rw [if_pos hy] at hyp; simp at hyp
    rw [if_neg hy] at hyp
    exact hrk y p hyp
  · intro p c B hs
    simp only [h1Of, Function.update_apply] at hs ⊢
    by_cases hp : p = z
    · rw [if_pos hp] at hs; have := hs.length_le; simp at this
    rw [if_neg hp] at hs
    have hc := mem_of_suffix hs
    have hcp := (hF.pc c p).mpr hc
    have hcz : c ≠ z := by intro e; subst e; rw [hzr] at hcp; simp at hcp
    have hck : c ∉ h.children z := by
      intro hm; rw [(hF.pc c z).mpr hm] at hcp; exact hp (Option.some.inj hcp).symm
    rw [if_neg hcz, if_neg hck]; exact hF.deg p c B hs
  · intro y p hyp
    simp only [h1Of] at hyp ⊢
    by_cases hy : y ∈ h.children z
    · rw [if_pos hy] at hyp; simp at hyp
    rw [if_neg hy] at hyp
    exact hO y p hyp
lemma filterMap_range_length (t : ℕ → Option (Fin n)) :
    ∀ S, ((List.range S).filterMap t).length = cnt t S := by
  intro S
  induction S with
  | zero => simp [cnt]
  | succ S ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih]
    cases ht : t S with
    | none => simp [cnt, Finset.range_add_one, Finset.filter_insert, ht]
    | some o => simp [cnt, Finset.range_add_one, Finset.filter_insert, ht, Finset.card_insert_of_notMem]
lemma forest_congr2 {h h' : FibHeap n} {δ : Fin n → ℕ} (hF : ForestS h δ)
    (e1 : h'.parent = h.parent) (e2 : h'.children = h.children) (e3 : h'.present = h.present)
    (e4 : h'.marked = h.marked) : ForestS h' δ :=
  ⟨by rw [e1, e2]; exact hF.pc, by rw [e2]; exact hF.nd, by rw [e1, e3]; exact hF.pres,
    by rw [e1, e3, e4]; exact hF.mrk, by rw [e1]; exact hF.rk,
    by unfold DegOK; rw [e2, e4]; exact hF.deg⟩
lemma ord_congr2 {h h' : FibHeap n} (hO : OrdOK h) (e1 : h'.parent = h.parent)
    (e2 : h'.key = h.key) : OrdOK h' := by
  unfold OrdOK; rw [e1, e2]; exact hO
theorem deleteMin_spec (h : FibHeap n) (hG : Good h) (x : Fin n) (hx : h.present x = true) :
    ∃ z, h.deleteMin.2.1 = some z ∧ h.present z = true ∧
      (∀ y, h.present y = true → h.key z ≤ h.key y) ∧
      Good h.deleteMin.1 ∧ h.deleteMin.1.present = Function.update h.present z false ∧
      h.deleteMin.1.key = h.key ∧
      h.deleteMin.2.2 + Pot h.deleteMin.1 ≤
        Pot h + 20 * (Nat.log 2 (Finset.univ.filter fun y => h.present y = true).card + 1) := by
  obtain ⟨hF, hO, hR, hM⟩ := hG
  obtain ⟨z, hz⟩ : ∃ z, h.minimum = some z := by
    cases hm : h.minimum with
    | none => have := hM.2 hm x; rw [hx] at this; simp at this
    | some z => exact ⟨z, rfl⟩
  obtain ⟨hpz, hrz, hminz⟩ := hM.1 z hz
  set N := (Finset.univ.filter fun y => h.present y = true).card with hN
  set D := 2 * Nat.log 2 N + 1 with hD
  set P := Function.update h.present z false with hP
  set Lst := h.roots.erase z ++ h.children z with hLst
  have HD : ∀ g : FibHeap n, ForestS g (fun _ => 0) → g.present = P → ∀ y,
      g.present y = true → (g.children y).length ≤ D := by
    intro g hg hgP y hy
    refine (deg_bound hg y hy).trans ?_
    have : (Finset.univ.filter fun y => g.present y = true).card ≤ N := by
      apply Finset.card_le_card
      intro w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgP, hP, Function.update_apply]
      intro hw
      by_cases hwz : w = z
      · rw [if_pos hwz] at hw; simp at hw
      · rwa [if_neg hwz] at hw
    have := Nat.log_mono_right (b := 2) this
    omega
  obtain ⟨hF1, hO1⟩ := h1_forest h z hF hO hrz
  have hkz : ∀ y ∈ h.children z, h.parent y = some z := fun y hy => (hF.pc y z).mpr hy
  have hzroot : z ∈ h.roots := (hR.2 z).mpr ⟨hpz, hrz⟩
  have hC0 : CI h.marked P h.key D (h1Of h z) (fun _ => none) 0 Lst := by
    refine ⟨hF1, hO1, ?_, rfl, rfl, rfl, ⟨fun d o hd => by simp at hd, fun e _ => rfl⟩, ?_, ?_,
      ?_, by omega⟩
    · intro w hw
      simp only [h1Of] at hw
      by_cases hwk : w ∈ h.children z
      · rw [if_pos hwk] at hw; simp at hw
      · rwa [if_neg hwk] at hw
    · apply List.Nodup.append (hR.1.erase z) (hF.nd z)
      intro a ha hb
      have h1 := ((hR.2 a).mp (List.mem_of_mem_erase ha)).2
      rw [hkz a hb] at h1; simp at h1
    · intro r hr
      refine ⟨?_, ?_, fun ⟨e, he⟩ => by simp at he⟩
      · show P r = true
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨hrz', hr'⟩ := (hR.1.mem_erase_iff).mp hr
          simp only [hP, Function.update_apply, if_neg hrz']
          exact ((hR.2 r).mp hr').1
        · have hrz' : r ≠ z := by
            intro e; subst e; rw [hkz r hr] at hrz; simp at hrz
          simp only [hP, Function.update_apply, if_neg hrz']
          exact (hF.pres r z (hkz r hr)).1
      · show (if r ∈ h.children z then none else h.parent r) = none
        by_cases hrk : r ∈ h.children z
        · rw [if_pos hrk]
        · rw [if_neg hrk]
          rcases List.mem_append.mp hr with hr | hr
          · exact ((hR.2 r).mp (List.mem_of_mem_erase hr)).2
          · exact absurd hr hrk
    · intro w hw hwn
      left
      change P w = true at hw
      change (if w ∈ h.children z then none else h.parent w) = none at hwn
      have hwz : w ≠ z := by
        intro e; subst e; simp [hP] at hw
      simp only [hP, Function.update_apply, if_neg hwz] at hw
      by_cases hwk : w ∈ h.children z
      · exact List.mem_append_right _ hwk
      · rw [if_neg hwk] at hwn
        exact List.mem_append_left _ (List.mem_erase_of_ne hwz |>.mpr ((hR.2 w).mpr ⟨hw, hwn⟩))
  obtain ⟨hCf, hcnt⟩ :=
    consolidate_spec h.marked P h.key D HD Lst (h1Of h z) (fun _ => none) 0 0 hC0
  set res := FibHeap.consolidateRoots (n + 1) Lst (h1Of h z) (fun _ => none) 0 0 with hres
  set NR := (List.range res.2.2.1).filterMap res.2.1 with hNR
  set h2 := NR.foldl FibHeap.offerMin { res.1 with roots := NR } with hh2
  have hdm : h.deleteMin = (h2, some z, 1 + (h.children z).length + res.2.2.2 + res.2.2.1) := by
    simp only [FibHeap.deleteMin, hz]
    rfl
  rw [hdm]
  have memNR : ∀ w, w ∈ NR ↔ (res.1.present w = true ∧ res.1.parent w = none) := by
    intro w
    simp only [hNR, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨e, -, he⟩
      exact ⟨(hCf.tab.ent e w he).2.1, (hCf.tab.ent e w he).2.2⟩
    · rintro ⟨h1, h2⟩
      rcases hCf.cover w h1 h2 with h3 | ⟨e, he⟩
      · simp at h3
      · refine ⟨e, ?_, he⟩
        by_contra hc
        rw [hCf.tab.out e (by omega)] at he; simp at he
  have nodupNR : NR.Nodup :=
    List.Nodup.filterMap (fun a a' b hb hb' => tab_inj hCf.tab hb hb') List.nodup_range
  have lenNR : NR.length = cnt res.2.1 res.2.2.1 := filterMap_range_length _ _
  have lenNR' : NR.length ≤ res.2.2.1 := by
    have := List.length_filterMap_le res.2.1 (List.range res.2.2.1)
    simpa using this
  obtain ⟨hsame, hmin1, hmin2⟩ := fold_offerMin NR { res.1 with roots := NR } (fun _ => False)
    (by intro m hm; exact absurd (hCf.minn ▸ hm : (none : Option (Fin n)) = some m) (by simp))
    (by intro _ y hy; exact hy)
  obtain ⟨e_key, e_pres, e_par, e_ch, e_mk, e_roots⟩ := hsame
  have e_key' : h2.key = h.key := e_key.trans hCf.key
  have e_pres' : h2.present = P := e_pres.trans hCf.pres
  have hF2 : ForestS h2 (fun _ => 0) := forest_congr2 hCf.forest e_par e_ch e_pres e_mk
  have hO2 : OrdOK h2 := ord_congr2 hCf.ord e_par e_key
  have hroot : ∀ y, h2.present y = true → ∃ r, r ∈ NR ∧ h.key r ≤ h.key y := by
    intro y hy
    obtain ⟨r, hr1, hr2, hr3⟩ := root_below hF2 hO2 y hy
    refine ⟨r, (memNR r).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← e_pres]; exact hr1
    · rw [← e_par]; exact hr2
    · rw [← e_key']; exact hr3
  have hgood : Good h2 := by
    refine ⟨hF2, hO2, ⟨by rw [e_roots]; exact nodupNR, ?_⟩, ?_, ?_⟩
    · intro y; rw [e_roots, e_pres, e_par]; exact memNR y
    · intro m hm
      obtain ⟨q1, q2⟩ := hmin1 m hm
      have hmNR : m ∈ NR := by simpa using q1
      obtain ⟨m1, m2⟩ := (memNR m).mp hmNR
      refine ⟨by rw [e_pres]; exact m1, by rw [e_par]; exact m2, ?_⟩
      intro y hy
      obtain ⟨r, hr, hry⟩ := hroot y hy
      have := q2 r (Or.inr hr)
      rw [e_key']
      exact (show h.key m ≤ h.key r by
        have hk : ({ res.1 with roots := NR } : FibHeap n).key = h.key := hCf.key
        rw [hk] at this; exact this).trans hry
    · intro hm y
      by_contra hy
      obtain ⟨r, hr, -⟩ := hroot y (by simpa using hy)
      exact hmin2 hm r (Or.inr hr)
  refine ⟨z, rfl, hpz, hminz, hgood, e_pres', e_key', ?_⟩
  have hk : (h.children z).length ≤ D := deg_bound hF z hpz
  have hS := hCf.sb
  have hmc : mcount h2 ≤ mcount h := by
    unfold mcount
    apply mcount_le_of
    intro w hw
    rw [e_mk] at hw
    exact hCf.mono w hw
  have hlen : Lst.length = h.roots.length - 1 + (h.children z).length := by
    rw [hLst, List.length_append, List.length_erase_of_mem hzroot]
  have hR1 : 1 ≤ h.roots.length := List.length_pos_of_mem hzroot
  have hc0 : cnt (fun _ => (none : Option (Fin n))) 0 = 0 := by simp [cnt]
  have hP2 : Pot h2 = 2 * NR.length + 3 * mcount h2 := by
    unfold Pot; rw [e_roots]
  show 1 + (h.children z).length + res.2.2.2 + res.2.2.1 + Pot h2 ≤ Pot h + 20 * (Nat.log 2 N + 1)
  rw [hP2]
  unfold Pot
  rw [hc0] at hcnt
  omega
end FHX
open scoped ENNReal NNReal

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution :
    ∃ (Good : (n : ℕ) → FibHeap n → Prop) (Φ : (n : ℕ) → FibHeap n → ℕ),
      (∀ n, Good n FibHeap.empty) ∧
      (∀ n (h : FibHeap n), Good n h → (∀ x, h.present x = false) →
        Φ n h = 0 ∧ h.deleteMin = (h, none, 1)) ∧
      (∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = false →
        Good n (h.insert x k).1 ∧ (h.insert x k).1.present = Function.update h.present x true ∧
        (h.insert x k).1.key = Function.update h.key x k ∧
        (h.insert x k).2 + Φ n (h.insert x k).1 ≤ Φ n h + 3) ∧
      (∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = true → k ≤ h.key x →
        Good n (h.decreaseKey x k).1 ∧ (h.decreaseKey x k).1.present = h.present ∧
        (h.decreaseKey x k).1.key = Function.update h.key x k ∧
        (h.decreaseKey x k).2 + Φ n (h.decreaseKey x k).1 ≤ Φ n h + 10) ∧
      (∀ n (h : FibHeap n) (x : Fin n), Good n h → h.present x = true →
        ∃ z, h.deleteMin.2.1 = some z ∧ h.present z = true ∧
          (∀ y, h.present y = true → h.key z ≤ h.key y) ∧
          Good n h.deleteMin.1 ∧ h.deleteMin.1.present = Function.update h.present z false ∧
          h.deleteMin.1.key = h.key ∧
          h.deleteMin.2.2 + Φ n h.deleteMin.1 ≤
            Φ n h + 20 * (Nat.log 2 (Finset.univ.filter fun y => h.present y = true).card + 1)) := by
  refine ⟨fun n h => FHX.Good h, fun n h => FHX.Pot h, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact FHX.good_empty
  · intro n h hG hno; exact FHX.empty_heap h hG hno
  · intro n h x k hG hx; exact FHX.insert_spec h x k hG hx
  · intro n h x k hG hx hk; exact FHX.decreaseKey_spec h x k hG hx hk
  · intro n h x hG hx; exact FHX.deleteMin_spec h hG x hx
