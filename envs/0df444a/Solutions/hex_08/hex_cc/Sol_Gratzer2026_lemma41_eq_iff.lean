-- Prove2me | solution 1 for Gratzer2026.lemma41_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:54:41.023669+00:00
-- url     : https://prove2.me/submissions/bea286a7-5eb9-4f3b-bf0b-6b966d4063d4

import Theorems.hex_0b.hex_35.Thm_Gratzer2026_main_le
import Theorems.hex_83.hex_42.Thm_Gratzer2026_eq42
import Theorems.hex_19.hex_ab.Thm_Gratzer2026_block_convex
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

open Classical
noncomputable section
namespace Insert
variable {A : Type*} [Lattice A]

lemma extC {c d : LatticeCon A} (h : ∀ x y, c.r x y ↔ d.r x y) : c = d := by
  have e : c.r = d.r := funext fun a => funext fun b => propext (h a b)
  cases c; cases d; congr; exact Setoid.ext fun a b => by rw [e]

instance finiteC [Finite A] : Finite (LatticeCon A) :=
  Finite.of_injective (fun c : LatticeCon A => c.r) fun _ _ h =>
    extC fun x y => Iff.of_eq (congrFun (congrFun h x) y)

lemma above {x y : A} (h : ¬ y ≤ x) : x < x ⊔ y :=
  lt_of_le_not_ge le_sup_left (fun e => h (le_sup_right.trans e))

def allC (A : Type*) [Lattice A] : LatticeCon A where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  sup := fun _ _ => trivial
  inf := fun _ _ => trivial

variable {a b : A}

def glue (a b : A) (hu : ∀ z, a < z → b ≤ z) (hd : ∀ z, z < b → z ≤ a)
    (ab : a ≤ b) (p : LatticeCon A) : LatticeCon A where
  r x y := ∀ Q : A → Prop, (∀ u v, p.r u v → (Q u ↔ Q v)) → (Q a ↔ Q b) → (Q x ↔ Q y)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h Q e f => (h Q e f).symm,
    fun h k Q e f => (h Q e f).trans (k Q e f)⟩
  sup := by
    intro x y z w h k Q e f
    have aux (t : A) : Q (a ⊔ t) ↔ Q (b ⊔ t) := by
      by_cases ht : t ≤ a
      · rwa [sup_eq_left.mpr ht,sup_eq_left.mpr (ht.trans ab)]
      · rw [le_antisymm (sup_le_sup_right ab t) (sup_le (hu _ (above ht)) le_sup_right)]
    exact (h (fun u => Q (u ⊔ z)) (fun _ _ r => e _ _ (p.sup r (p.refl z))) (aux z)).trans
      (k (fun u => Q (y ⊔ u)) (fun _ _ r => e _ _ (p.sup (p.refl y) r)) (by simpa [sup_comm] using aux y))
  inf := by
    intro x y z w h k Q e f
    have aux (t : A) : Q (a ⊓ t) ↔ Q (b ⊓ t) := by
      by_cases ht : b ≤ t
      · rwa [inf_eq_left.mpr (ab.trans ht),inf_eq_left.mpr ht]
      · rw [le_antisymm (inf_le_inf_right t ab) (le_inf (hd _ (inf_lt_left.mpr ht)) inf_le_right)]
    exact (h (fun u => Q (u ⊓ z)) (fun _ _ r => e _ _ (p.inf r (p.refl z))) (aux z)).trans
      (k (fun u => Q (y ⊓ u)) (fun _ _ r => e _ _ (p.inf (p.refl y) r)) (by simpa [inf_comm] using aux y))

lemma endpoint (hu : ∀ z, a < z → b ≤ z) (hd : ∀ z, z < b → z ≤ a)
    (ab : a ≤ b) {p : LatticeCon A} (ne : ¬ p.r a b) (z : A) :
    (p.r a z → z ≤ a) ∧ (p.r b z → b ≤ z) := by
  constructor
  · intro r
    by_contra h
    have t : p.r a (a ⊔ z) := by simpa using p.sup (p.refl a) r
    exact ne (block_convex p ab (hu _ (above h)) t)
  · intro r
    by_contra h
    have t : p.r b (b ⊓ z) := by simpa using p.inf (p.refl b) r
    have w := block_convex p (hd _ (inf_lt_left.mpr h)) ab (p.symm t)
    exact ne (p.symm (p.trans t w))

lemma strict [Finite A] (hu : ∀ z, a < z → b ≤ z) (hd : ∀ z, z < b → z ≤ a)
    (ab : a ≤ b) (t : A) (ta : ¬ t ≤ a) (bt : ¬ b ≤ t) :
    Nat.card {p : LatticeCon A // ¬ p.r a b} < Nat.card {p : LatticeCon A // p.r a b} := by
  let f : {p : LatticeCon A // ¬ p.r a b} → {p : LatticeCon A // p.r a b} := fun p =>
    ⟨glue a b hu hd ab p.val, fun _ _ e => e⟩
  have both (p : LatticeCon A) (x y : A) (r : p.r x y) (z : A) : p.r z x ↔ p.r z y :=
    ⟨fun h => p.trans h r,fun h => p.trans h (p.symm r)⟩
  have aux (p : LatticeCon A) (x y : A) (r : (glue a b hu hd ab p).r x y) :
      p.r x y ∨ (p.r a x ∨ p.r b x) := by
    by_cases h : p.r a x ∨ p.r b x
    · exact Or.inr h
    exact Or.inl ((r (p.r x) (fun u v e => both p u v e x)
      ⟨fun e => (h (.inl (p.symm e))).elim,fun e => (h (.inr (p.symm e))).elim⟩).mp (p.refl x))
  have cluster (p : LatticeCon A) (x y : A) (r : (glue a b hu hd ab p).r x y) :
      (p.r a x ∨ p.r b x) ↔ (p.r a y ∨ p.r b y) :=
    r (fun z => p.r a z ∨ p.r b z) (fun u v e => or_congr (both p u v e a) (both p u v e b))
      ⟨fun _ => .inr (p.refl _),fun _ => .inl (p.refl _)⟩
  have reflect (p q : {p : LatticeCon A // ¬ p.r a b}) (e : f p = f q) (x y : A)
      (r : p.val.r x y) : q.val.r x y := by
    have w : (f p).val.r x y := fun _ k _ => k x y r
    rw [e] at w
    rcases aux q.val x y w with h|h
    · exact h
    have k := (cluster q.val x y w).mp h
    have block (u v : A) (h : q.val.r a u) (k : q.val.r b v) (r : p.val.r u v) : False := by
      have lo := (endpoint hu hd ab q.property u).1 h
      have hi := (endpoint hu hd ab q.property v).2 k
      exact p.property (p.val.trans (p.val.symm (block_convex p.val lo (ab.trans hi) r))
        (block_convex p.val (lo.trans ab) hi r))
    rcases h with h|h <;> rcases k with k|k
    · exact q.val.trans (q.val.symm h) k
    · exact (block x y h k r).elim
    · exact (block y x k h (p.val.symm r)).elim
    · exact q.val.trans (q.val.symm h) k
  let _ := Fintype.ofFinite (LatticeCon A)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · exact fun p q e => Subtype.ext (extC fun x y => ⟨reflect p q e x y,reflect q p e.symm x y⟩)
  · intro hs
    obtain ⟨p,e⟩ := hs ⟨allC A,trivial⟩
    have r : (f p).val.r a t := by rw [e]; trivial
    rcases (cluster p.val a t r).mp (.inl (p.val.refl _)) with h|h
    · exact ta ((endpoint hu hd ab p.property t).1 h)
    · exact bt ((endpoint hu hd ab p.property t).2 h)

variable [Finite A] (T : Sublattice A) (c : A) (ht : (T : Set A) = {c}ᶜ)
include ht

omit [Finite A] in
lemma mem (x : A) : x ∈ T ↔ x ≠ c := by change x ∈ (T : Set A) ↔ _; rw [ht]; rfl

lemma lower (h : ∃ x, x < c) : ∃ a : T, a.val ⋖ c ∧ ∀ z, z < c → z ≤ a.val := by
  obtain ⟨a,ha,hm⟩ := (Set.toFinite {x | x < c}).exists_maximal h
  have ha' : a < c := ha
  refine ⟨⟨a,(mem T c ht a).mpr ha'.ne⟩,⟨ha',fun z hz he => hz.not_ge (hm he hz.le)⟩,?_⟩
  intro z hz
  have ne := (mem T c ht _).mp (T.sup_mem ((mem T c ht a).mpr ha'.ne) ((mem T c ht z).mpr hz.ne))
  exact le_sup_right.trans (hm (lt_of_le_of_ne (sup_le ha'.le hz.le) ne) le_sup_left)

lemma cardStep (ne : (T : Set A).Nonempty) :
    cd A = cd T ↔ numCon A = numCon T * 2 := by
  let _ : Nonempty T := ne.to_subtype
  have pos : 0 < Nat.card T := Nat.card_pos
  have sz : Nat.card T + 1 = Nat.card A := by
    have e := Nat.card_congr (Equiv.sumCompl (fun x : A => x = c))
    rw [Nat.card_sum] at e
    have one : Nat.card {x : A // x = c} = 1 := by simp
    rw [one,add_comm] at e
    change Nat.card (T : Set A) + 1 = _
    rw [ht]; exact e
  unfold cd
  have ex : Nat.card A - 1 = Nat.card T - 1 + 1 := by omega
  rw [ex,pow_succ,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (2 : ℚ),← mul_assoc,
    mul_left_inj' (by positivity)]
  norm_cast

lemma lowerCount (comp : ∀ x, c ≤ x ∨ x ≤ c) (h : ∃ x, x < c) :
    numCon T * 2 ≤ numCon A := by
  obtain ⟨a,hac,low⟩ := lower T c ht h
  let f (x : A) : T := if e : x = c then a else ⟨x,(mem T c ht x).mpr e⟩
  have fc : f c = a := by simp [f]
  have fix (x : T) : f x.val = x := by simp [f,(mem T c ht _).mp x.property]
  have mono (x y : A) (le : x ≤ y) : f x ≤ f y := by
    by_cases hx : x = c
    · subst x; rw [fc]
      by_cases hy : y = c
      · rw [hy,fc]
      · simp only [f,dif_neg hy]; exact hac.lt.le.trans le
    · simp only [f,dif_neg hx]
      split
      · rename_i hy; exact low x (lt_of_le_of_ne (le.trans hy.le) hx)
      · exact le
  have ops (x y : A) : (f (x ⊓ y) = f x ⊓ f y) ∧ (f (x ⊔ y) = f x ⊔ f y) := by
    by_cases e : x ≤ y
    · simp [inf_eq_left.mpr e,sup_eq_right.mpr e,inf_eq_left.mpr (mono _ _ e),sup_eq_right.mpr (mono _ _ e)]
    by_cases k : y ≤ x
    · simp [inf_eq_right.mpr k,sup_eq_left.mpr k,inf_eq_right.mpr (mono _ _ k),sup_eq_left.mpr (mono _ _ k)]
    have hx : x ≠ c := by rintro rfl; exact (comp y).elim e k
    have hy : y ≠ c := by rintro rfl; exact (comp x).elim k e
    let u : T := ⟨x,(mem T c ht x).mpr hx⟩
    let v : T := ⟨y,(mem T c ht y).mpr hy⟩
    change f (u ⊓ v : T).val = f u.val ⊓ f v.val ∧ f (u ⊔ v : T).val = f u.val ⊔ f v.val
    rw [fix,fix,fix,fix]; exact ⟨rfl,rfl⟩
  have cut (x y : A) : c ≤ x ⊔ y ↔ c ≤ x ∨ c ≤ y := by
    refine ⟨fun e => ?_,fun e => e.elim le_sup_of_le_left le_sup_of_le_right⟩
    by_contra! bad
    have hx := lt_of_le_not_ge ((comp x).resolve_left bad.1) bad.1
    have hy := lt_of_le_not_ge ((comp y).resolve_left bad.2) bad.2
    exact hac.lt.not_ge (e.trans (sup_le (low _ hx) (low _ hy)))
  let lift (p : LatticeCon T) (s : Prop) : LatticeCon A := {
    r := fun x y => p.r (f x) (f y) ∧ (s → (c ≤ x ↔ c ≤ y))
    iseqv := ⟨fun _ => ⟨p.refl _,fun _ => Iff.rfl⟩,fun e => ⟨p.symm e.1,fun w => (e.2 w).symm⟩,
      fun e d => ⟨p.trans e.1 d.1,fun w => (e.2 w).trans (d.2 w)⟩⟩
    inf := by
      intro x y z w e d
      rw [(ops _ _).1,(ops _ _).1]
      exact ⟨p.inf e.1 d.1,fun h => by rw [le_inf_iff,le_inf_iff,e.2 h,d.2 h]⟩
    sup := by
      intro x y z w e d
      rw [(ops _ _).2,(ops _ _).2]
      exact ⟨p.sup e.1 d.1,fun h => by rw [cut,cut,e.2 h,d.2 h]⟩ }
  have recover (p : LatticeCon T) (s : Prop) (x y : T) (e : p.r x y) (q : LatticeCon T)
      (t : Prop) (w : lift p s = lift q t) : q.r x y := by
    have part (u v : T) (r : p.r u v) (k : c ≤ u.val ↔ c ≤ v.val) : q.r u v := by
      have h : (lift p s).r u.val v.val := ⟨by rwa [fix,fix],fun _ => k⟩
      rw [w] at h
      simpa only [fix] using (show q.r (f u.val) (f v.val) from h.1)
    have across (u v : T) (r : p.r u v) (lo : ¬ c ≤ u.val) (hi : c ≤ v.val) : q.r u v := by
      have ua : u ≤ a := low _ (lt_of_le_not_ge ((comp _).resolve_left lo) lo)
      have av : a ≤ v := hac.lt.le.trans hi
      have ru := block_convex p ua av r
      have ra := p.trans (p.symm ru) r
      have g : (lift p s).r c v.val := ⟨by rwa [fc,fix],fun _ => iff_of_true le_rfl hi⟩
      rw [w] at g
      exact q.trans (part u a ru (iff_of_false lo hac.lt.not_ge))
        (by simpa only [fc,fix] using (show q.r (f c) (f v.val) from g.1))
    by_cases hx : c ≤ x.val <;> by_cases hy : c ≤ y.val
    · exact part x y e (iff_of_true hx hy)
    · exact q.symm (across y x (p.symm e) hy hx)
    · exact across x y e hx hy
    · exact part x y e (iff_of_false hx hy)
  have test (p : LatticeCon T) (s : Prop) : (lift p s).r a.val c ↔ ¬ s :=
    ⟨fun e hs => hac.lt.not_ge ((e.2 hs).mpr le_rfl),fun hn =>
      ⟨by rw [fix,fc],fun h => (hn h).elim⟩⟩
  have inj : Function.Injective (fun u : LatticeCon T × Prop => lift u.1 u.2) := by
    rintro ⟨p,s⟩ ⟨q,t⟩ (w : lift p s = lift q t)
    exact Prod.ext (extC fun x y => ⟨fun e => recover p s x y e q t w,
      fun e => recover q t x y e p s w.symm⟩) (propext (not_iff_not.mp (by rw [← test p,← test q,w])))
  simpa [numCon,Nat.card_prod] using Nat.card_le_card_of_injective _ inj

lemma subdivide {a b : T} (hac : a.val ⋖ c) (hcb : c ⋖ b.val)
    (low : ∀ z, z < c → z ≤ a.val) (high : ∀ z, c < z → b.val ≤ z)
    (eq : numCon A = numCon T * 2) : ∀ z : T, a < z → b ≤ z := by
  intro z haz
  by_contra bad
  have nz : ¬ z.val ≤ c := fun e => haz.not_ge (low _ (lt_of_le_of_ne e ((mem T c ht _).mp z.property)))
  have cz : c ⊓ z.val = a.val := le_antisymm
    (low _ (inf_lt_left.mpr (fun e => bad (high _ (lt_of_le_of_ne e ((mem T c ht _).mp z.property).symm)))))
    (le_inf hac.lt.le haz.le)
  let t : T := ⟨c ⊔ z.val,(mem T c ht _).mpr (above nz).ne'⟩
  let res (p : LatticeCon A) : LatticeCon T := {
    r := fun x y => p.r x.val y.val
    iseqv := ⟨fun _ => p.refl _,fun e => p.symm e,fun e f => p.trans e f⟩
    inf := fun e f => p.inf e f
    sup := fun e f => p.sup e f }
  let code (p : LatticeCon A) := (res p,p.r c b.val)
  have ax (p : LatticeCon A) : p.r c a.val ↔ (res p).r t z := by
    change p.r c a.val ↔ p.r (c ⊔ z.val) z.val
    constructor
    · intro r; simpa only [sup_eq_right.mpr (show a.val ≤ z.val from haz.le)] using p.sup r (p.refl z.val)
    · intro r; simpa [cz] using p.inf (p.refl c) r
  have block (p : LatticeCon A) (v : T) : p.r c v.val ↔
      ((res p).r t z ∧ (res p).r a v) ∨ (p.r c b.val ∧ (res p).r b v) := by
    rw [← ax]
    refine ⟨fun e => ?_,fun e => e.elim (fun h => p.trans h.1 h.2) (fun h => p.trans h.1 h.2)⟩
    by_cases cv : c ≤ v.val
    · have r := block_convex p hcb.lt.le (high _ (lt_of_le_of_ne cv ((mem T c ht _).mp v.property).symm)) e
      exact .inr ⟨r,p.trans (p.symm r) e⟩
    · have r : p.r (c ⊓ v.val) c := by simpa using p.inf (p.refl c) (p.symm e)
      have w := block_convex p (low _ (inf_lt_left.mpr cv)) hac.lt.le r
      have s := p.trans (p.symm r) w
      exact .inl ⟨s,p.trans (p.symm s) e⟩
  have inj : Function.Injective code := by
    intro p q e
    obtain ⟨r,s⟩ : res p = res q ∧ p.r c b.val = q.r c b.val := Prod.mk.inj e
    have same (v : T) : p.r c v.val ↔ q.r c v.val := by rw [block p v,block q v,r,s]
    apply extC
    intro u v
    by_cases hu : u = c <;> by_cases hv : v = c
    · subst u; subst v; exact iff_of_true (p.refl _) (q.refl _)
    · subst u; exact same ⟨v,(mem T c ht v).mpr hv⟩
    · subst v; have k := same ⟨u,(mem T c ht u).mpr hu⟩
      exact ⟨fun h => q.symm (k.mp (p.symm h)),fun h => p.symm (k.mpr (q.symm h))⟩
    · exact Setoid.ext_iff.mp (congrArg LatticeCon.toSetoid r)
        ⟨u,(mem T c ht u).mpr hu⟩ ⟨v,(mem T c ht v).mpr hv⟩
  let _ := Fintype.ofFinite (LatticeCon A)
  let _ := Fintype.ofFinite (LatticeCon T)
  have hcard : Fintype.card (LatticeCon A) = Fintype.card (LatticeCon T × Prop) := by
    simpa [numCon,Nat.card_eq_fintype_card] using eq
  obtain ⟨p,e⟩ := (Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,hcard⟩ |>.2 (allC T,False)
  obtain ⟨r,s⟩ : res p = allC T ∧ p.r c b.val = False := Prod.mk.inj e
  have w : (res p).r a b := by rw [r]; trivial
  have k := block_convex p hac.lt.le hcb.lt.le w
  exact (show ¬ p.r c b.val by rw [s]; simp) (p.trans (p.symm k) w)

omit ht in
def flip (p : LatticeCon A) : LatticeCon Aᵒᵈ where
  toSetoid := p.toSetoid
  sup := p.inf
  inf := p.sup

omit ht [Finite A] in
lemma dual (B : Type*) [Lattice B] : numCon Bᵒᵈ = numCon B :=
  Nat.card_congr (show LatticeCon Bᵒᵈ ≃ LatticeCon B from ⟨flip,flip,fun _ => rfl,fun _ => rfl⟩)
end Insert
open Insert

theorem solution {L : Type*} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ) (hne : (T : Set L).Nonempty) :
    cd L = cd T ↔ ∀ y : L, c ≤ y ∨ y ≤ c := by
  let U : Sublattice Lᵒᵈ := { carrier := (T : Set L), supClosed' := T.infClosed', infClosed' := T.supClosed' }
  have dualStep : numCon L = numCon T * 2 ↔ numCon Lᵒᵈ = numCon U * 2 := by
    change _ ↔ numCon Lᵒᵈ = numCon (↥T)ᵒᵈ * 2
    rw [dual,dual]
  constructor
  · intro e y
    by_contra! bad
    have eq := (cardStep T c hT hne).mp e
    obtain ⟨a,hac,lo⟩ := lower T c hT ⟨c ⊓ y,inf_lt_left.mpr bad.1⟩
    obtain ⟨b,hbc,hi⟩ := lower (A := Lᵒᵈ) U c hT ⟨OrderDual.toDual (c ⊔ y),above bad.2⟩
    have hcb : c ⋖ (b.val : L) := hbc.ofDual
    have up := subdivide T c hT (a := a) (b := b) hac hcb lo hi eq
    have down : ∀ z : T, z < b → z ≤ a :=
      subdivide U c hT (a := b) (b := a) hbc hac.toDual hi lo (dualStep.mp eq)
    have form := eq42 T c hT a b hac hcb up down
    let t : T := ⟨y,(mem T c hT y).mpr (fun h => bad.1 h.ge)⟩
    have lt := strict up down (hac.lt.le.trans (show c ≤ b.val from hcb.lt.le)) t
      (fun h => bad.2 (le_trans h hac.lt.le)) (fun h => bad.1 (le_trans hcb.lt.le h))
    have sum : Nat.card {p : LatticeCon T // p.r a b} + Nat.card {p : LatticeCon T // ¬ p.r a b} = numCon T := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (fun p : LatticeCon T => p.r a b))
    omega
  · intro comp
    apply le_antisymm (main_le T hne)
    have h : numCon T * 2 ≤ numCon L := by
      obtain ⟨x,hx⟩ := hne
      have ne := (mem T c hT x).mp hx
      rcases comp x with h|h
      · have e := lowerCount U c hT (fun y => (comp y).symm) ⟨x,(show c < x from lt_of_le_of_ne h ne.symm)⟩
        change numCon (↥T)ᵒᵈ * 2 ≤ numCon Lᵒᵈ at e
        rwa [dual,dual] at e
      · exact lowerCount T c hT comp ⟨x,lt_of_le_of_ne h ne⟩
    have pos : 0 < Nat.card T := by let _ : Nonempty T := hne.to_subtype; exact Nat.card_pos
    have sz : Nat.card T + 1 = Nat.card L := by
      have e := Nat.card_congr (Equiv.sumCompl (fun x : L => x = c))
      rw [Nat.card_sum] at e
      have one : Nat.card {x : L // x = c} = 1 := by simp
      rw [one,add_comm] at e
      change Nat.card (T : Set L) + 1 = _
      rw [hT]; exact e
    unfold cd
    rw [show Nat.card L - 1 = Nat.card T - 1 + 1 by omega,pow_succ,
      div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (2 : ℚ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
