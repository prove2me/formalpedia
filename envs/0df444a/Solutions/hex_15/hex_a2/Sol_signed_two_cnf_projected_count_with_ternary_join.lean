-- Prove2me | solution 1 for signed_two_cnf_projected_count_with_ternary_join
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:34:15.790877+00:00
-- url     : https://prove2.me/submissions/6218110a-8608-4faf-ae95-902bf6423cce

import Definitions.hex_29.hex_0a.Def_B66P0801

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

open SignedTwoCNF

 theorem tautological_clauseSat {V : Type} (c : Clause V) (x : V → Bool)
    (h : tautological c) : clauseSat x c := by
  rcases h with ⟨a, hp, hn⟩
  by_cases hx : x a = true
  · exact ⟨positive a, hp, by simp [litSat, positive, hx]⟩
  · exact ⟨negative a, hn, by simp [litSat, negative, hx]⟩

/-- Discarding tautological clauses does not change the satisfying assignments. -/
theorem cleanFormula_iff_sat {V : Type} (F : Formula V) (x : V → Bool) :
    sat x (cleanFormula F) ↔ sat x F := by
  classical
  constructor
  · intro h c hc
    by_cases ht : tautological c
    · exact tautological_clauseSat c x ht
    · apply h c
      simp [cleanFormula, Finset.mem_filter, hc, ht]
  · intro h c hc
    exact h c (Finset.mem_of_mem_filter _ hc)

namespace SignedTwoCNF

variable {V : Type}

/-- Removing both signs of an eliminated variable leaves a clause not mentioning it. -/
theorem eraseAux_auxFree [DecidableEq V] (a : V) (c : Clause V) :
    auxFree a (eraseAux a c) := by
  classical
  simp [auxFree,eraseAux]

/-- A resolvent contains neither sign of its eliminated variable. -/
theorem resolvent_auxFree [DecidableEq V] (a : V) (p n : Clause V) :
    auxFree a (resolvent a p n) := by
  classical
  simp [resolvent,auxFree,eraseAux]

/-- Binary resolvents are determined by the binary clauses of the cleaned formula. -/
theorem binaryResolvents_eq_of_binaryPart_eq [DecidableEq V]
    {F G : Formula V}
    (h : binaryPart (cleanFormula F) = binaryPart (cleanFormula G)) (a : V) :
    binaryResolvents a F = binaryResolvents a G := by
  simp [binaryResolvents, h]

private theorem mem_clean {F : Formula V} {c : Clause V} :
    c∈cleanFormula F ↔ c∈F ∧ ¬tautological c := by
  classical
  simp [cleanFormula]

private theorem mem_eliminate [DecidableEq V] (a : V) (F : Formula V) (c : Clause V) :
    c∈eliminate a F ↔
      (c∈cleanFormula F ∧ auxFree a c) ∨
      ∃ p n, p∈cleanFormula F ∧ posParent a p ∧
        n∈cleanFormula F ∧ negParent a n ∧ c=resolvent a p n := by
  classical
  simp only [eliminate,Finset.mem_union,Finset.mem_filter,decide_eq_true_eq,Finset.mem_image,
    Prod.exists,Finset.mem_product]
  exact or_congr Iff.rfl (by
    constructor
    · rintro ⟨p,n,⟨⟨ph,pp⟩,⟨nh,np⟩⟩,e⟩
      exact ⟨p,n,ph,pp,nh,np,e.symm⟩
    · rintro ⟨p,n,ph,pp,nh,np,e⟩
      exact ⟨p,n,⟨⟨ph,pp⟩,⟨nh,np⟩⟩,e.symm⟩)

private theorem auxFree_ne (a : V) (c : Clause V) (h : auxFree a c)
    (l : Lit V) (hl : l∈c) : l.1≠a := by
  rintro e
  rcases l with ⟨v,b⟩
  change v=a at e
  subst v
  cases b
  · exact h.2 hl
  · exact h.1 hl

private def changeAt [DecidableEq V] (x : V→Bool) (a : V) (b : Bool) : V→Bool :=
  fun v => if v=a then b else x v

private theorem sat_free [DecidableEq V] (a : V) (x : V→Bool) (b : Bool) (c : Clause V)
    (h : auxFree a c) : clauseSat (changeAt x a b) c ↔ clauseSat x c := by
  unfold clauseSat
  apply exists_congr
  intro l
  exact and_congr_right (fun hl => by simp [litSat,changeAt,auxFree_ne a c h l hl])

private theorem sat_erase_subset [DecidableEq V] (x : V→Bool) (a : V) (c : Clause V) :
    clauseSat x (eraseAux a c) → clauseSat x c := by
  classical
  rintro ⟨l,hl,hs⟩
  refine ⟨l,?_,hs⟩
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)

private theorem sat_without_pivot [DecidableEq V] (x : V→Bool) (a : V) (c : Clause V)
    (hp : positive a ∉ c ∨ ¬litSat x (positive a)) (hn : negative a ∉ c ∨ ¬litSat x (negative a))
    (h : clauseSat x c) : clauseSat x (eraseAux a c) := by
  classical
  obtain ⟨l,hl,hs⟩ := h
  have ne1 : l≠positive a := by intro e; subst l; exact hp.elim (fun H => H hl) (fun H => H hs)
  have ne2 : l≠negative a := by intro e; subst l; exact hn.elim (fun H => H hl) (fun H => H hs)
  exact ⟨l,by simp [eraseAux,ne1,ne2,hl],hs⟩

private theorem sat_resolvent [DecidableEq V] (x : V→Bool) (a : V) (p n : Clause V) :
    clauseSat x (resolvent a p n) ↔ clauseSat x (eraseAux a p) ∨ clauseSat x (eraseAux a n) := by
  classical
  simp only [clauseSat,resolvent,Finset.mem_union,or_and_right,exists_or]

theorem exact_elimination [DecidableEq V] (x : V→Bool) (a : V) (F : Formula V) :
    sat x (eliminate a F) ↔ ∃ b : Bool,sat (changeAt x a b) F := by
  classical
  constructor
  · intro H
    let forceTrue := ∃ p∈cleanFormula F,posParent a p ∧ ¬clauseSat x (eraseAux a p)
    let b := decide forceTrue
    refine ⟨b,(cleanFormula_iff_sat _ _).1 ?_⟩
    intro c hc
    have clean := (mem_clean.mp hc).2
    by_cases hp : positive a∈c
    · have hn : negative a∉c := fun hn => clean ⟨a,hp,hn⟩
      by_cases er : clauseSat x (eraseAux a c)
      · exact sat_erase_subset _ _ _ ((sat_free a x b _ (eraseAux_auxFree a c)).2 er)
      · exact ⟨positive a,hp,by simp [litSat,changeAt,positive,b,show forceTrue from ⟨c,hc,⟨hp,hn⟩,er⟩]⟩
    · by_cases hn : negative a∈c
      · by_cases er : clauseSat x (eraseAux a c)
        · exact sat_erase_subset _ _ _ ((sat_free a x b _ (eraseAux_auxFree a c)).2 er)
        · have nf : ¬forceTrue := by
            rintro ⟨p,ph,pp,ep⟩
            have hh := H (resolvent a p c) ((mem_eliminate a F _).2 (.inr ⟨p,c,ph,pp,hc,⟨hn,hp⟩,rfl⟩))
            exact (sat_resolvent x a p c).1 hh |>.elim ep er
          exact ⟨negative a,hn,by simp [litSat,changeAt,negative,b,nf]⟩
      · apply (sat_free a x b c ⟨hp,hn⟩).2
        exact H c ((mem_eliminate a F c).2 (.inl ⟨hc,hp,hn⟩))
  · rintro ⟨b,H⟩ c hc
    have G := (cleanFormula_iff_sat _ _).2 H
    rcases (mem_eliminate a F c).1 hc with ⟨mem,free⟩ | ⟨p,n,ph,pp,nh,np,rfl⟩
    · exact (sat_free a x b c free).1 (G c mem)
    · apply (sat_resolvent x a p n).2
      cases b
      · apply Or.inl
        apply (sat_free a x false _ (eraseAux_auxFree a p)).1
        apply sat_without_pivot _ _ _ (.inr ?_) (.inl pp.2) (G p ph)
        simp [litSat,changeAt,positive]
      · apply Or.inr
        apply (sat_free a x true _ (eraseAux_auxFree a n)).1
        apply sat_without_pivot _ _ _ (.inl np.2) (.inr ?_) (G n nh)
        simp [litSat,changeAt,negative]

def isTwo (F : Formula V) : Prop := ∀ c∈F,c.card≤2

private theorem erase_card [DecidableEq V] (a : V) (c : Clause V) (hp : posParent a c) :
    (eraseAux a c).card+1=c.card := by
  classical
  have no : negative a∉c.erase (positive a) := fun h => hp.2 (Finset.mem_of_mem_erase h)
  unfold eraseAux
  rw [Finset.erase_eq_of_notMem no]
  exact Finset.card_erase_add_one hp.1

private theorem erase_card_neg [DecidableEq V] (a : V) (c : Clause V) (hn : negParent a c) :
    (eraseAux a c).card+1=c.card := by
  classical
  unfold eraseAux
  rw [Finset.erase_eq_of_notMem hn.2]
  exact Finset.card_erase_add_one hn.1

theorem eliminate_two [DecidableEq V] (a : V) (F : Formula V) (H : isTwo F) : isTwo (eliminate a F) := by
  classical
  intro c hc
  rcases (mem_eliminate a F c).1 hc with ⟨mem,_⟩ | ⟨p,n,ph,pp,nh,np,rfl⟩
  · exact H c (mem_clean.mp mem).1
  · have P := erase_card a p pp
    have N := erase_card_neg a n np
    have Hp := H p (mem_clean.mp ph).1
    have Hn := H n (mem_clean.mp nh).1
    have U := Finset.card_union_le (eraseAux a p) (eraseAux a n)
    unfold resolvent
    omega

theorem eliminate_binary_depends_only_on_binary [DecidableEq V] (a : V) {F G : Formula V}
    (F2 : isTwo F) (G2 : isTwo G) (same : binaryPart (cleanFormula F)=binaryPart (cleanFormula G)) :
    binaryPart (cleanFormula (eliminate a F))=binaryPart (cleanFormula (eliminate a G)) := by
  classical
  have bin (E : Formula V) (c : Clause V) :
      c∈binaryPart E ↔ c∈E ∧ c.card=2 := by simp [binaryPart]
  have step (X Y : Formula V) (H : isTwo X) (D : binaryPart (cleanFormula X)=binaryPart (cleanFormula Y))
      (c : Clause V) (mem : c∈eliminate a X) (two : c.card=2) : c∈eliminate a Y := by
    have binImp (p : Clause V) (ph : p∈cleanFormula X) (pc : p.card=2) : p∈cleanFormula Y := by
      exact ((bin _ _).1 (D ▸ (bin (cleanFormula X) p).2 ⟨ph,pc⟩)).1
    apply (mem_eliminate a Y c).2
    rcases (mem_eliminate a X c).1 mem with ⟨mem,free⟩ | ⟨p,n,ph,pp,nh,np,e⟩
    · exact .inl ⟨binImp c mem two,free⟩
    · have P := erase_card a p pp
      have N := erase_card_neg a n np
      have Hp := H p (mem_clean.mp ph).1
      have Hn := H n (mem_clean.mp nh).1
      have U := Finset.card_union_le (eraseAux a p) (eraseAux a n)
      rw [e] at two
      unfold resolvent at two
      exact .inr ⟨p,n,binImp p ph (by omega),pp,binImp n nh (by omega),np,e⟩
  ext c
  repeat rw [bin,mem_clean]
  exact ⟨fun ⟨⟨h,hn⟩,ht⟩ => ⟨⟨step F G F2 same c h ht,hn⟩,ht⟩,
    fun ⟨⟨h,hn⟩,ht⟩ => ⟨⟨step G F G2 same.symm c h ht,hn⟩,ht⟩⟩

end SignedTwoCNF

open scoped BigOperators
noncomputable section

/-!
A three-state coordinate has a bottom element and two incomparable signed
values.  `TriProd h` is the finite product of `h` such coordinates.
-/

namespace TernaryJoin

def below : SignState → SignState → Prop
  | .none, _ => True
  | a, b => a = b

def compatible : SignState → SignState → Prop
  | .pos, .neg => False
  | .neg, .pos => False
  | _, _ => True

def signedJoin : SignState → SignState → SignState
  | .none, b => b
  | a, .none => a
  | a, _ => a

def prodBelow : {h : Nat} → TriProd h → TriProd h → Prop
  | 0, _, _ => True
  | n + 1, a, b => below a.1 b.1 ∧ prodBelow a.2 b.2

def prodCompatible : {h : Nat} → TriProd h → TriProd h → Prop
  | 0, _, _ => True
  | n + 1, a, b => compatible a.1 b.1 ∧ prodCompatible a.2 b.2

def prodJoin : {h : Nat} → TriProd h → TriProd h → TriProd h
  | 0, _, _ => ()
  | n + 1, a, b => (signedJoin a.1 b.1, prodJoin a.2 b.2)
theorem signedJoin_below {a b s : SignState} (hab : compatible a b) :
    below (signedJoin a b) s ↔ below a s ∧ below b s := by
  cases a <;> cases b <;> cases s <;>
    simp [compatible, signedJoin, below] at *

theorem prodJoin_below {h : Nat} (a b s : TriProd h)
    (hab : prodCompatible a b) :
    prodBelow (prodJoin a b) s ↔ prodBelow a s ∧ prodBelow b s := by
  induction h with
  | zero => simp [prodBelow]
  | succ h ih =>
      rcases a with ⟨ah, atail⟩
      rcases b with ⟨bh, bt⟩
      rcases s with ⟨sh, st⟩
      simp only [prodCompatible] at hab
      simp only [prodJoin, prodBelow]
      rw [signedJoin_below hab.1,ih atail bt st hab.2]
      tauto


def naiveJoin {h : Nat} (f g : Table h) : Table h := by
  classical
  exact fun s => ∑ a : TriProd h, ∑ b : TriProd h,
    if prodCompatible a b ∧ prodJoin a b = s then f a * g b else 0

/- The inverse is the inverse of the declared recursive transform. -/
theorem mobius_zeta (h : Nat) (f : Table h) : mobius (zeta f) = f := by
  induction h with
  | zero => funext s; cases s; rfl
  | succ h ih =>
      funext s
      rcases s with ⟨s₀, st⟩
      cases s₀ <;> simp [zeta, mobius, ih]

private theorem state_univ : (Finset.univ : Finset SignState)={.none,.pos,.neg} := by
  rfl

private theorem belowCompatible {h : Nat} (a b s : TriProd h) (ha : prodBelow a s) (hb : prodBelow b s) :
    prodCompatible a b := by
  induction h with
  | zero => trivial
  | succ h ih =>
    rcases a with ⟨ac,at'⟩
    rcases b with ⟨bc,bt⟩
    rcases s with ⟨sc,st⟩
    simp only [prodCompatible,prodBelow] at *
    exact ⟨by cases ac <;> cases bc <;> cases sc <;> simp_all [compatible,below],
      ih at' bt st ha.2 hb.2⟩

private def lowerSum {h : Nat} (f : Table h) (s : TriProd h) : ℤ := by
  classical
  exact ∑ a : TriProd h,if prodBelow a s then f a else 0

theorem zeta_spec {h : Nat} (f : Table h) (s : TriProd h) : zeta f s=lowerSum f s := by
  classical
  induction h with
  | zero => cases s; simp [zeta,prodBelow,lowerSum]
  | succ h ih =>
    rcases s with ⟨sc,st⟩
    unfold lowerSum at *
    rw [Fintype.sum_prod_type]
    simp only [state_univ,Finset.sum_insert (by decide : SignState.none ∉ ({.pos,.neg}:Finset SignState)),
      Finset.sum_insert (by decide : SignState.pos ∉ ({.neg}:Finset SignState)),Finset.sum_singleton]
    cases sc <;> simp [zeta,prodBelow,below,ih] <;> ring

private theorem zeta_join {h : Nat} (f g : Table h) (t : TriProd h) :
    zeta (naiveJoin f g) t=zeta f t*zeta g t := by
  classical
  simp only [zeta_spec,lowerSum,naiveJoin,Finset.sum_mul_sum]
  have ex (s a b : TriProd h) :
      (if prodBelow a t ∧ prodBelow b t ∧ prodCompatible a b ∧ prodJoin a b=s
        then f a*g b else 0) =
      if prodBelow s t ∧ prodCompatible a b ∧ prodJoin a b=s then f a*g b else 0 := by
    by_cases c : prodCompatible a b <;> by_cases e : prodJoin a b=s
    · subst s
      simp [c,prodJoin_below a b t c]
    · simp [c,e]
    · simp [c,e]
    · simp [c,e]
  calc
    _ = ∑ s : TriProd h,∑ a : TriProd h,∑ b : TriProd h,
        if prodBelow s t ∧ prodCompatible a b ∧ prodJoin a b=s then f a*g b else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hst : prodBelow s t <;> simp [hst]
    _ = ∑ a : TriProd h,∑ b : TriProd h,∑ s : TriProd h,
        if prodBelow a t ∧ prodBelow b t ∧ prodCompatible a b ∧ prodJoin a b=s
        then f a*g b else 0 := by
          simp_rw [ex]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases aa : prodBelow a t
      · by_cases bb : prodBelow b t
        · have ab := belowCompatible a b t aa bb
          rw [Finset.sum_eq_single (prodJoin a b)]
          · simp [aa,bb,ab]
          · intro s _ e
            simp [aa,bb,ab,Ne.symm e]
          · simp
        · simp [aa,bb]
      · simp [aa]

theorem exact_fast_join {h : Nat} (f g : Table h) : fastJoin f g=naiveJoin f g := by
  unfold fastJoin
  have E : (fun t => zeta f t*zeta g t)=zeta (naiveJoin f g) := funext (fun t => (zeta_join f g t).symm)
  rw [E,mobius_zeta]

theorem passOps_bound (h : Nat) : passOps h ≤ 2 * h * 3 ^ h := by
  induction h with
  | zero => simp [passOps]
  | succ h ih =>
      simp only [passOps, pow_succ]
      calc
        3 * passOps h + 2 * 3 ^ h
            ≤ 3 * (2 * h * 3 ^ h) + 2 * 3 ^ h := by omega
        _ = 6*h*3^h+2*3^h := by ring
        _ ≤ 6*h*3^h+6*3^h := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _
        _ = 2 * (h + 1) * (3 ^ h * 3) := by ring

/- Two forward passes, one inverse pass and one product per slot. -/
theorem joinOps_bound (h : Nat) : joinOps h ≤ (6*h+1)*3^h := by
  have hp := passOps_bound h
  simp only [joinOps]
  nlinarith

end TernaryJoin

open scoped BigOperators

namespace ProjectedHistogram

/-- The index type enumerates distinct projected assignments, not choices of
existential witnesses. `none` means that the branch was discarded. -/
noncomputable def tally {A S : Type} [Fintype A] (f : A → Option S) (s : S) : ℤ := by
  classical
  exact ∑ a, if f a=some s then 1 else 0

/-- A deterministic bag transition may merge states or discard them, while
keeping one contribution per original assignment. -/
theorem tally_push {A S T : Type} [Fintype A] [Fintype S]
    (f : A→Option S) (step : S→Option T) (t : T) :
    tally (fun a => (f a).bind step) t = pushTable (tally f) step t := by
  classical
  unfold tally pushTable
  have E : (∑ s, if step s=some t then (∑ a, if f a=some s then 1 else 0) else (0:ℤ)) =
      ∑ s, ∑ a, if step s=some t ∧ f a=some s then (1:ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : step s=some t <;> simp [h]
  rw [E,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  cases h : f a with
  | none => simp [h]
  | some s =>
    simp only [h,Option.bind,Option.some.injEq]
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

/-- The two values of a forgotten projected variable index disjoint sets of
assignments, so their contributions may be added without double counting. -/
theorem tally_forget_projected {A B S : Type} [Fintype A] [Fintype B]
    (f : A→Option S) (g : B→Option S) (s : S) :
    tally (Sum.elim f g) s = tally f s + tally g s := by
  classical
  unfold tally
  rw [Fintype.sum_sum_type]
  rfl

private theorem tally_cartesian {A B S T : Type} [Fintype A] [Fintype B]
    (f : A→Option S) (g : B→Option T) (s : S) (t : T) :
    tally (fun p : A×B => (f p.1).bind fun u => (g p.2).map (u,·)) (s,t) =
      tally f s * tally g t := by
  classical
  unfold tally
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  cases h : f a <;> cases h' : g b <;> simp [h,h']
  rename_i u v
  by_cases hs : u=s <;> by_cases ht : v=t <;> simp [hs,ht]

noncomputable def joinLabel {h : ℕ} (u v : TernaryJoin.TriProd h) : Option (TernaryJoin.TriProd h) := by
  classical
  exact if TernaryJoin.prodCompatible u v then some (TernaryJoin.prodJoin u v) else none

/-- Child assignments are paired only on their disjoint forgotten-variable
sets. Joining their compatible ternary labels counts projected assignments. -/
theorem tally_join {h : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (f : A→Option (TernaryJoin.TriProd h)) (g : B→Option (TernaryJoin.TriProd h))
    (s : TernaryJoin.TriProd h) :
    TernaryJoin.fastJoin (tally f) (tally g) s = tally (fun p : A×B =>
      (f p.1).bind fun u => (g p.2).bind (joinLabel u)) s := by
  classical
  let compat (p : TernaryJoin.TriProd h × TernaryJoin.TriProd h) := joinLabel p.1 p.2
  let paired (p : A×B) := (f p.1).bind fun u => (g p.2).map (u,·)
  have E : (fun p : A×B => (f p.1).bind fun u => (g p.2).bind (joinLabel u)) =
      fun p => (paired p).bind compat := by
    funext p
    cases H : f p.1 <;> cases H' : g p.2 <;> simp [paired,compat,H,H']
  rw [E,tally_push, TernaryJoin.exact_fast_join]
  unfold TernaryJoin.naiveJoin pushTable
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases C : TernaryJoin.prodCompatible u v
  · simp [compat,joinLabel,C,paired,tally_cartesian]
  · simp [compat,joinLabel,C]

/-- Every table entry and every partial sum of entries has the same budget as
the underlying set of projected assignments. -/
theorem tally_subset_bound {A S : Type} [Fintype A] (f : A→Option S) (states : Finset S) :
    (∑ s∈states, tally f s) ≤ (Fintype.card A:ℤ) := by
  classical
  unfold tally
  rw [Finset.sum_comm]
  have E : (∑ _a : A, (1:ℤ))=(Fintype.card A:ℤ) := by simp
  rw [←E]
  apply Finset.sum_le_sum
  intro a _
  cases h : f a with
  | none => simp [h]
  | some s =>
    by_cases hs : s∈states
    · rw [Finset.sum_eq_single_of_mem s hs]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro b hb
        have ne : s≠b := fun e => hs (e ▸ hb)
        simp [ne]

end ProjectedHistogram

namespace SignedTwoCNF

open TernaryJoin

section Finite
variable {V : Type} [Fintype V] [DecidableEq V]

def noUnitConflict (F : Formula V) : Prop :=
  ∀ a, ¬ ({positive a}∈F ∧ {negative a}∈F)

/-- Reject explicit empty clauses and conflicting opposite units. Other
unsatisfiable residuals may still be represented, and will be rejected when
the remaining auxiliaries are eliminated. -/
def residualKey (F : Formula V) : Option (V → SignState) := by
  classical
  exact if (∅ : Clause V)∉F ∧ noUnitConflict F then some (signOf F) else none

def unitsFor (s : V→SignState) : Formula V :=
  (Finset.univ.filter fun a => s a ≠ .none).image
    fun a => ({(a, decide (s a = .pos))} : Clause V)

private theorem selected_unit {F : Formula V} {a : V} {b : Bool}
    (noConflict : noUnitConflict F) :
    ({(a,b)} : Clause V) ∈ unitsFor (signOf F) ↔ ({(a,b)} : Clause V) ∈ F := by
  have U : ({(a,b)} : Clause V) ∈ unitsFor (signOf F) ↔
      signOf F a ≠ .none ∧ decide (signOf F a = .pos)=b := by
    unfold unitsFor
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.singleton_inj,Prod.mk.injEq]
    constructor
    · rintro ⟨i,h,hi,hb⟩
      subst i
      exact ⟨h,hb⟩
    · exact fun ⟨h,e⟩ => ⟨a,h,rfl,e⟩
  rw [U]
  by_cases p : {positive a} ∈ F
  · have n : {negative a} ∉ F := fun hn => noConflict a ⟨p,hn⟩
    rw [signOf,if_pos p]
    change ({(a,true)} : Clause V) ∈ F at p
    change ({(a,false)} : Clause V) ∉ F at n
    cases b <;> simp [p,n]
  · by_cases n : {negative a} ∈ F
    · rw [signOf,if_neg p,if_pos n]
      change ({(a,true)} : Clause V) ∉ F at p
      change ({(a,false)} : Clause V) ∈ F at n
      cases b <;> simp [p,n]
    · rw [signOf,if_neg p,if_neg n]
      change ({(a,true)} : Clause V) ∉ F at p
      change ({(a,false)} : Clause V) ∉ F at n
      cases b <;> simp [p,n]

private theorem units_card {s : V→SignState} {c : Clause V} (h : c∈unitsFor s) : c.card=1 := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.1 h
  exact Finset.card_singleton _

/-- Every surviving residual is literally reconstructed from its binary
skeleton and one three-valued label per auxiliary variable. -/
theorem residual_reconstruct {F : Formula V} (two : isTwo F) {s : V→SignState}
    (key : residualKey F=some s) : binaryPart F ∪ unitsFor s=F := by
  classical
  by_cases good : (∅ : Clause V)∉F ∧ noUnitConflict F
  · have E : signOf F=s := by simpa [residualKey,good] using key
    subst s
    ext c
    constructor
    · intro h
      rcases Finset.mem_union.1 h with bin|un
      · exact (Finset.mem_filter.1 bin).1
      · obtain ⟨l,rfl⟩ := Finset.card_eq_one.1 (units_card un)
        exact (selected_unit good.2).1 un
    · intro h
      have w := two c h
      by_cases size : c.card=2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h,by simp [size]⟩)
      · have ne : c.card≠0 := fun z => good.1 ((Finset.card_eq_zero.1 z) ▸ h)
        obtain ⟨l,rfl⟩ := Finset.card_eq_one.1 (show c.card=1 by omega)
        exact Finset.mem_union_right _ ((selected_unit good.2).2 h)
  · simp [residualKey,good] at key

/-- Every discarded residual is indeed unsatisfiable. -/
theorem rejected_residual_unsat {F : Formula V} (rejected : residualKey F=none) (x : V→Bool) :
    ¬ sat x F := by
  classical
  intro h
  have noEmpty : (∅ : Clause V)∉F := by
    intro m
    obtain ⟨_,l,_⟩ := h ∅ m
    exact Finset.notMem_empty _ l
  have noConflict : noUnitConflict F := by
    intro a both
    obtain ⟨_,l,hl⟩ := h _ both.1
    obtain ⟨_,r,hr⟩ := h _ both.2
    rw [Finset.mem_singleton.1 l] at hl
    rw [Finset.mem_singleton.1 r] at hr
    cases hx : x a <;> simp [litSat,positive,negative,hx] at hl hr
  simp [residualKey,noEmpty,noConflict] at rejected

end Finite

/-- The stored bag state consists of Boolean projected values and a signed
unit condition per auxiliary. The rotation of original versus auxiliary
variables contributes no additional state dimension. -/
theorem residual_bag_card (r u h : ℕ) (size : r+u≤h) :
    Fintype.card ((Fin r→Bool) × (Fin u→SignState))=2^r*3^u ∧ 2^r*3^u≤3^h := by
  refine ⟨?_,?_⟩
  · have S : Fintype.card SignState=3 := by decide
    simp [Fintype.card_prod,Fintype.card_fun,S]
  calc
    2^r*3^u ≤ 3^r*3^u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(r+u) := (pow_add _ _ _).symm
    _ ≤ 3^h := Nat.pow_le_pow_right (by decide) size

end SignedTwoCNF

namespace SignedTwoCNF

variable {V : Type} [DecidableEq V]

namespace Decomposition

theorem bag_in_seen (t : Decomposition V) : bag t⊆seen t := by
  induction t with
  | leaf => rfl
  | introduce a t ih => exact Finset.insert_subset_insert a ih
  | clause c t ih => exact ih
  | forget a t ih => exact (Finset.erase_subset _ _).trans ih
  | join t u ih _ => exact ih.trans Finset.subset_union_left

theorem formula_fits (t : Decomposition V) (H : valid t) (c : Clause V) (hc : c∈formula t) :
    clauseFits c (seen t) := by
  induction t with
  | leaf => simp [formula] at hc
  | introduce a t ih =>
    intro l hl
    apply Finset.mem_insert_of_mem
    exact ih H.1 hc l hl
  | clause d t ih =>
    rcases Finset.mem_insert.1 hc with e|e
    · subst c
      exact fun l hl=>bag_in_seen t (H.2.2 l hl)
    · exact ih H.1 e
  | forget a t ih => exact ih H.1 hc
  | join t u ih iu =>
    intro l hl
    rcases Finset.mem_union.1 hc with A|B
    · exact Finset.mem_union_left _ (ih H.1 A l hl)
    · exact Finset.mem_union_right _ (iu H.2.1 B l hl)

private theorem sat_congr_in {F : Formula V} {W : Finset V} {x y : V→Bool}
    (fits : ∀ c∈F, clauseFits c W) (eq : ∀ a∈W, x a=y a) : sat x F↔sat y F := by
  constructor
  · intro H c hc
    obtain ⟨l,hl,hx⟩ := H c hc
    exact ⟨l,hl,(eq l.1 (fits c hc l hl)).symm.trans hx⟩
  · intro H c hc
    obtain ⟨l,hl,hx⟩ := H c hc
    exact ⟨l,hl,(eq l.1 (fits c hc l hl)).trans hx⟩

private theorem substitute_exact (orig x y z : V→Bool) (c : Clause V)
    (origMatch : ∀ l∈c, orig l.1=true → y l.1=x l.1)
    (auxMatch : ∀ l∈c, orig l.1=false → y l.1=z l.1) :
    sat z (substitute orig x c) ↔ clauseSat y c := by
  classical
  unfold substitute
  by_cases P : ∃ l∈c, orig l.1=true ∧ x l.1=l.2
  · rw [if_pos P]
    obtain ⟨l,atL,o,satX⟩ := P
    exact ⟨fun _=>⟨l,atL,(origMatch l atL o).trans satX⟩,fun _ c hc=>by simp at hc⟩
  · rw [if_neg P]
    constructor
    · intro H
      obtain ⟨l,atL,S⟩ := H _ (Finset.mem_singleton_self _)
      have ⟨L,o⟩ := Finset.mem_filter.1 atL
      exact ⟨l,L,(auxMatch l L o).trans S⟩
    · rintro ⟨l,L,S⟩ d hd
      obtain rfl := Finset.mem_singleton.1 hd
      have aux : orig l.1=false := by
        by_cases origL : orig l.1=true
        · exact False.elim (P ⟨l,L,origL,(origMatch l L origL).symm.trans S⟩)
        · exact Bool.eq_false_of_not_eq_true origL
      exact ⟨l,Finset.mem_filter.2 ⟨L,aux⟩,(auxMatch l L aux).symm.trans S⟩

/-- Raw residual for a fixed projected assignment. The DP may coalesce
assignments with equal residual keys; this function specifies each trajectory. -/
def residual (orig x : V→Bool) : Decomposition V→Formula V
  | .leaf => ∅
  | .introduce _ t => residual orig x t
  | .clause c t => substitute orig x c ∪ residual orig x t
  | .forget a t => if orig a then residual orig x t else eliminate a (residual orig x t)
  | .join t u => residual orig x t ∪ residual orig x u

private theorem sat_union (x : V→Bool) (F G : Formula V) : sat x (F∪G) ↔ sat x F ∧ sat x G := by
  constructor
  · exact fun H=>⟨fun c hc=>H c (Finset.mem_union_left _ hc), fun c hc=>H c (Finset.mem_union_right _ hc)⟩
  · rintro ⟨HF,HG⟩ c hc
    exact (Finset.mem_union.1 hc).elim (HF c) (HG c)

private theorem sat_insert (x : V→Bool) (c : Clause V) (F : Formula V) :
    sat x (insert c F) ↔ clauseSat x c ∧ sat x F := by
  simp [sat,Finset.forall_mem_insert]

def agrees {V : Type} (W : Finset V) (orig : V→Bool) (isOrig : Bool) (y x : V→Bool) : Prop :=
  ∀ v∈W, orig v=isOrig → y v=x v

/-- The residual is satisfiable with an auxiliary boundary assignment exactly
when that assignment and the given projected values extend to this subtree. -/
theorem exact_residual (orig x : V→Bool) (t : Decomposition V) (well : valid t) (z : V→Bool) :
    sat z (residual orig x t) ↔
    ∃ y, sat y (formula t) ∧ agrees (seen t) orig true y x ∧ agrees (bag t) orig false y z := by
  classical
  induction t generalizing z with
  | leaf =>
    simp [residual,formula,agrees,seen,bag,sat]
  | introduce a t ih =>
    have ⟨sub,fresh⟩ := well
    change sat z (residual orig x t) ↔
      ∃ y, sat y (formula t) ∧ agrees (insert a (seen t)) orig true y x ∧
        agrees (insert a (bag t)) orig false y z
    rw [ih sub]
    constructor
    · rintro ⟨y,Y,X,Z⟩
      let yy := changeAt y a (if orig a then x a else z a)
      have eq (v : V) (M : v∈seen t) : yy v=y v := by
        have D : v≠a := fun h=>fresh (h ▸ M)
        simp [yy,changeAt,D]
      refine ⟨yy,(sat_congr_in (formula_fits t sub) eq).2 Y,?_,?_⟩
      · intro v M O
        rcases Finset.mem_insert.1 M with e|M
        · subst v; simp [yy,changeAt,O]
        · exact (eq v M).trans (X v M O)
      · intro v M O
        rcases Finset.mem_insert.1 M with e|M
        · subst v; simp [yy,changeAt,O]
        · exact (eq v (bag_in_seen t M)).trans (Z v M O)
    · rintro ⟨y,Y,H,O⟩
      exact ⟨y,Y,(fun v M e=>H v (Finset.mem_insert_of_mem M) e),
        (fun v M e=>O v (Finset.mem_insert_of_mem M) e)⟩
  | clause c t ih =>
    have ⟨sub,_,fit⟩ := well
    change sat z (substitute orig x c ∪ residual orig x t) ↔
      ∃ y, sat y (insert c (formula t)) ∧ agrees (seen t) orig true y x ∧
        agrees (bag t) orig false y z
    rw [sat_union,ih sub]
    constructor
    · rintro ⟨L,y,Y,X,Z⟩
      have E := substitute_exact orig x y z c (fun l hl=>X l.1 (bag_in_seen t (fit l hl)))
        (fun l hl=>Z l.1 (fit l hl))
      exact ⟨y,(sat_insert _ _ _).2 ⟨E.1 L,Y⟩,X,Z⟩
    · rintro ⟨y,Y,X,Z⟩
      have ⟨S,R⟩ := (sat_insert _ _ _).1 Y
      have E := substitute_exact orig x y z c (fun l hl=>X l.1 (bag_in_seen t (fit l hl)))
        (fun l hl=>Z l.1 (fit l hl))
      exact ⟨E.2 S,y,R,X,Z⟩
  | forget a t ih =>
    have ⟨sub,_⟩ := well
    change sat z (if orig a then residual orig x t else eliminate a (residual orig x t)) ↔
      ∃ y, sat y (formula t) ∧ agrees (seen t) orig true y x ∧
        agrees ((bag t).erase a) orig false y z
    by_cases O : orig a=true
    · rw [if_pos O,ih sub]
      constructor
      · rintro ⟨y,Y,X,Z⟩
        exact ⟨y,Y,X,fun v M e=>Z v (Finset.mem_of_mem_erase M) e⟩
      · rintro ⟨y,Y,X,Z⟩
        refine ⟨y,Y,X,fun v M e=>Z v (Finset.mem_erase.2 ⟨?_,M⟩) e⟩
        intro h; subst v; simp [O] at e
    · rw [if_neg O,exact_elimination]
      constructor
      · rintro ⟨b,S⟩
        obtain ⟨y,Y,X,Z⟩ := (ih sub _).1 S
        refine ⟨y,Y,X,?_⟩
        intro v M e
        have ⟨ne,old⟩ := Finset.mem_erase.1 M
        simpa [changeAt,ne] using Z v old e
      · rintro ⟨y,Y,X,Z⟩
        refine ⟨y a,(ih sub _).2 ⟨y,Y,X,?_⟩⟩
        intro v M e
        by_cases h : v=a
        · subst v; simp [changeAt]
        · simpa [changeAt,h] using Z v (Finset.mem_erase.2 ⟨h,M⟩) e
  | join t u iht ihu =>
    have ⟨ht,hu,B,J⟩ := well
    change sat z (residual orig x t ∪ residual orig x u) ↔
      ∃ y, sat y (formula t∪formula u) ∧ agrees (seen t∪seen u) orig true y x ∧
        agrees (bag t) orig false y z
    rw [sat_union,iht ht,ihu hu]
    constructor
    · rintro ⟨⟨v,Hv,X,Z⟩,w,Hw,A,C⟩
      let y : V→Bool := fun a=>if a∈seen t then v a else w a
      have L (a : V) (h : a∈seen t) : y a=v a := if_pos h
      have R (a : V) (h : a∈seen u) : y a=w a := by
        by_cases e : a∈seen t
        · rw [L _ e]
          cases O : orig a
          · have b : a∈bag t := J ▸ Finset.mem_inter.2 ⟨e,h⟩
            exact (Z a b O).trans ((C a (B ▸ b) O).symm)
          · exact (X a e O).trans (A a h O).symm
        · exact if_neg e
      refine ⟨y,(sat_union _ _ _).2 ⟨(sat_congr_in (formula_fits t ht) L).2 Hv,
        (sat_congr_in (formula_fits u hu) R).2 Hw⟩,?_,?_⟩
      · intro a M o
        rcases Finset.mem_union.1 M with e|e
        · exact (L a e).trans (X a e o)
        · exact (R a e).trans (A a e o)
      · intro a M o
        exact (L a (bag_in_seen t M)).trans (Z a M o)
    · rintro ⟨y,H,M,A⟩
      obtain ⟨L,R⟩ := (sat_union _ _ _).1 H
      exact ⟨⟨y,L,fun a m=>M a (Finset.mem_union_left _ m),A⟩,
        ⟨y,R,fun a m=>M a (Finset.mem_union_right _ m),fun a m=>A a (B.symm ▸ m)⟩⟩

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

variable {V : Type} [DecidableEq V]

private theorem mem_substitute_subset (orig x : V→Bool) {c d : Clause V}
    (H : d∈substitute orig x c) : d⊆c ∧ ∀ l∈d, orig l.1=false := by
  classical
  unfold substitute at H
  split at H
  · simp at H
  · obtain rfl := Finset.mem_singleton.1 H
    exact ⟨Finset.filter_subset _ _,fun _ L=>(Finset.mem_filter.1 L).2⟩

private theorem eliminate_vars (a : V) (F : Formula V) (W : Finset V)
    (H : ∀ c∈F,clauseFits c W) : ∀ c∈eliminate a F,clauseFits c (W.erase a) := by
  classical
  intro c M l L
  rcases (mem_eliminate a F c).1 M with ⟨k,f⟩|⟨p,n,P,_,N,_,rfl⟩
  · exact Finset.mem_erase.2 ⟨auxFree_ne a c f l L,H c (mem_clean.1 k).1 l L⟩
  · have ne := auxFree_ne a (resolvent a p n) (resolvent_auxFree a p n) l L
    apply Finset.mem_erase.2
    refine ⟨ne,?_⟩
    rcases Finset.mem_union.1 L with hp|hn
    · exact H p (mem_clean.1 P).1 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    · exact H n (mem_clean.1 N).1 l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn))

/-- Every residual is a signed two-CNF over auxiliary variables of the
current bag only. Both facts hold before the rejecting/keying step. -/
theorem residual_shape (orig x : V→Bool) (t : Decomposition V) (H : valid t) :
    isTwo (residual orig x t) ∧
    ∀ c∈residual orig x t, clauseFits c ((bag t).filter fun i=>orig i=false) := by
  classical
  induction t with
  | leaf => simp [isTwo,residual]
  | introduce a t ih =>
    have ⟨two,fit⟩ := ih H.1
    exact ⟨two,fun c hc l hl=>by
      have ⟨M,O⟩ := Finset.mem_filter.1 (fit c hc l hl)
      exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem M,O⟩⟩
  | clause d t ih =>
    have ⟨two,fit⟩ := ih H.1
    constructor
    · intro c hc
      rcases Finset.mem_union.1 hc with A|B
      · exact (Finset.card_le_card (mem_substitute_subset orig x A).1).trans H.2.1
      · exact two c B
    · intro c hc l hl
      rcases Finset.mem_union.1 hc with A|B
      · have ⟨sub,tag⟩ := mem_substitute_subset orig x A
        exact Finset.mem_filter.2 ⟨H.2.2 l (sub hl),tag l hl⟩
      · exact fit c B l hl
  | forget a t ih =>
    have ⟨two,fit⟩ := ih H.1
    by_cases O : orig a=true
    · simp only [residual,O,if_true]
      refine ⟨two,fun c hc l hl=>?_⟩
      have ⟨M,N⟩ := Finset.mem_filter.1 (fit c hc l hl)
      have ne : l.1≠a := fun E=>by rw [E,O] at N; contradiction
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨ne,M⟩,N⟩
    · simp only [residual,if_neg O]
      refine ⟨eliminate_two a _ two,fun c hc l hl=>?_⟩
      have ⟨ne,old⟩ := Finset.mem_erase.1 (eliminate_vars a _ _ fit c hc l hl)
      have ⟨M,N⟩ := Finset.mem_filter.1 old
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨ne,M⟩,N⟩
  | join t u ih ju =>
    have ⟨twoT,fitT⟩ := ih H.1
    have ⟨twoU,fitU⟩ := ju H.2.1
    have eq := H.2.2.1
    refine ⟨fun c hc=>(Finset.mem_union.1 hc).elim (twoT c) (twoU c),?_⟩
    intro c hc
    rcases Finset.mem_union.1 hc with A|B
    · exact fitT c A
    · simpa only [bag,eq] using fitU c B

private theorem binary_clean_union (F G : Formula V) :
    binaryPart (cleanFormula (F∪G))=binaryPart (cleanFormula F)∪binaryPart (cleanFormula G) := by
  classical
  ext c
  simp only [binaryPart,Finset.mem_filter,mem_clean,Finset.mem_union,decide_eq_true_eq]
  tauto

private theorem new_binary_depends_only_on_clause (orig x y : V→Bool) (c : Clause V) (H : c.card≤2) :
    binaryPart (cleanFormula (substitute orig x c))=binaryPart (cleanFormula (substitute orig y c)) := by
  classical
  by_cases none : ∀ l∈c,orig l.1=false
  · have E (v : V→Bool) : substitute orig v c={c} := by
      have P : ¬∃ l∈c,orig l.1=true ∧ v l.1=l.2 := by
        rintro ⟨l,L,O,_⟩
        rw [none l L] at O
        contradiction
      unfold substitute
      rw [if_neg P]
      congr 1
      ext l
      exact ⟨fun L=>(Finset.mem_filter.1 L).1,fun L=>Finset.mem_filter.2 ⟨L,none l L⟩⟩
    rw [E x,E y]
  · push Not at none
    obtain ⟨l,L,O⟩ := none
    have E (v : V→Bool) : binaryPart (cleanFormula (substitute orig v c))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro d D
      have ⟨W,two⟩ := Finset.mem_filter.1 D
      have ⟨sub,flag⟩ := mem_substitute_subset orig v (mem_clean.1 W).1
      have B : d.card=2 := of_decide_eq_true two
      have strict : d ⊂ c := Finset.ssubset_iff_subset_ne.2 ⟨sub,fun e=>O (flag l (e.symm ▸ L))⟩
      have C := Finset.card_lt_card strict
      omega
    rw [E x,E y]

/-- Quadratic (proper binary) clauses have a single skeleton per bag;
only the empty-clause bit and the signed unit key can depend on originals. -/
theorem residual_binary_invariant (orig x y : V→Bool) (t : Decomposition V) (H : valid t) :
    binaryPart (cleanFormula (residual orig x t))=binaryPart (cleanFormula (residual orig y t)) := by
  classical
  induction t with
  | leaf => rfl
  | introduce a t ih => exact ih H.1
  | clause c t ih =>
    simp only [residual,binary_clean_union]
    rw [new_binary_depends_only_on_clause orig x y c H.2.1,ih H.1]
  | forget a t ih =>
    by_cases O : orig a=true
    · simpa only [residual,O,if_true] using ih H.1
    · simp only [residual,if_neg O]
      exact eliminate_binary_depends_only_on_binary a (residual_shape orig x t H.1).1
        (residual_shape orig y t H.1).1 (ih H.1)
  | join t u ih ju =>
    simp only [residual,binary_clean_union]
    rw [ih H.1,ju H.2.1]

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem clean_idempotent (F : Formula V) : cleanFormula (cleanFormula F)=cleanFormula F := by
  ext c
  simp only [mem_clean]
  tauto

private theorem clean_union (F G : Formula V) : cleanFormula (F∪G)=cleanFormula F∪cleanFormula G := by
  ext c
  simp only [mem_clean,Finset.mem_union]
  tauto

private theorem eliminate_clean (a : V) (F : Formula V) : eliminate a (cleanFormula F)=eliminate a F := by
  unfold eliminate
  rw [clean_idempotent]

private theorem tiny_not_taut {c : Clause V} (w : c.card≤1) : ¬ tautological c := by
  rintro ⟨p,L,R⟩
  have H : ({positive p,negative p} : Clause V) ⊆ c := by
    intro k K
    rcases Finset.mem_insert.1 K with e|e
    · exact e.symm ▸ L
    · exact (Finset.mem_singleton.1 e).symm ▸ R
  have C := Finset.card_le_card H
  rw [Finset.card_pair (show positive p≠negative p by simp [positive,negative])] at C
  omega

private theorem rejected {F : Formula V} : residualKey F=none ↔
    (∅ : Clause V)∈F ∨ ∃ a, ({positive a}:Clause V)∈F ∧ ({negative a}:Clause V)∈F := by
  classical
  unfold residualKey noUnitConflict
  by_cases e : (∅ : Clause V)∈F
  · simp [e]
  · simp [e]

private theorem reject_union_l {F G : Formula V} (h : residualKey F=none) : residualKey (F∪G)=none := by
  rw [rejected] at h ⊢
  rcases h with e|⟨a,p,n⟩
  · exact .inl (Finset.mem_union_left _ e)
  · exact .inr ⟨a,Finset.mem_union_left _ p,Finset.mem_union_left _ n⟩

private theorem reject_eliminate (a : V) {F : Formula V} (h : residualKey F=none) : residualKey (eliminate a F)=none := by
  classical
  have keep (p : Clause V) (hp : p∈F) (small : p.card≤1) (af : auxFree a p) : p∈eliminate a F :=
    (mem_eliminate a F p).2 (.inl ⟨mem_clean.2 ⟨hp,tiny_not_taut small⟩,af⟩)
  rw [rejected] at h ⊢
  rcases h with e|⟨v,p,n⟩
  · exact .inl (keep ∅ e (by simp) (by simp [auxFree]))
  · by_cases E : v=a
    · subst v
      have res : resolvent a ({positive a}:Clause V) {negative a}=∅ := by
        simp [resolvent,eraseAux,positive,negative]
      apply Or.inl
      apply (mem_eliminate a F ∅).2
      exact .inr ⟨{positive a},{negative a}, mem_clean.2 ⟨p,tiny_not_taut (by simp)⟩,
        by simp [posParent,positive,negative],mem_clean.2 ⟨n,tiny_not_taut (by simp)⟩,
        by simp [negParent,positive,negative],res.symm⟩
    · exact .inr ⟨v,keep _ p (by simp) (by simp [auxFree,positive,negative,E,Ne.symm E]),
        keep _ n (by simp) (by simp [auxFree,positive,negative,E,Ne.symm E])⟩

/-- The rejection marker is absorbing even across existential
elimination: an empty clause survives, or opposite units meet to create one. -/
theorem rejected_stays_rejected (a : V) {F : Formula V}
    (h : residualKey (cleanFormula F)=none) : residualKey (cleanFormula (eliminate a F))=none := by
  rw [←eliminate_clean a F]
  have E := reject_eliminate a h
  rw [rejected] at E ⊢
  rcases E with e|⟨v,p,n⟩
  · exact .inl (mem_clean.2 ⟨e,tiny_not_taut (by simp)⟩)
  · exact .inr ⟨v,mem_clean.2 ⟨p,tiny_not_taut (by simp)⟩,mem_clean.2 ⟨n,tiny_not_taut (by simp)⟩⟩

/-- If a live residual key is equal in two histories sharing the bag's
binary skeleton, local transitions have literally the same formula input. -/
theorem live_residual_unique {F G : Formula V} {r : V→TernaryJoin.SignState}
    (f : isTwo F) (g : isTwo G) (skel : binaryPart (cleanFormula F)=binaryPart (cleanFormula G))
    (l : residualKey (cleanFormula F)=some r) (r' : residualKey (cleanFormula G)=some r) :
    cleanFormula F=cleanFormula G := by
  have a := residual_reconstruct (fun c h=>f c (mem_clean.1 h).1) l
  have b := residual_reconstruct (fun c h=>g c (mem_clean.1 h).1) r'
  rw [←a,←b,skel]

namespace Decomposition

/-- Local residuals read only the projected variables that occur in the
subtree. This is the exact variable-dependency contract for histogram keys. -/
theorem residual_agrees_on_seen (orig x y : V→Bool) (t : Decomposition V)
    (H : valid t) (A : agrees (seen t) orig true x y) : residual orig x t=residual orig y t := by
  classical
  induction t with
  | leaf => rfl
  | introduce a t ih => exact ih H.1 (fun i M=>A i (Finset.mem_insert_of_mem M))
  | clause c t ih =>
    simp only [residual,ih H.1 A]
    congr 1
    unfold substitute
    have E : (∃ l∈c,orig l.1=true ∧ x l.1=l.2) ↔ (∃ l∈c,orig l.1=true ∧ y l.1=l.2) := by
      apply exists_congr
      intro l
      constructor <;> rintro ⟨M,O,E⟩
      · exact ⟨M,O,(A l.1 (bag_in_seen t (H.2.2 l M)) O).symm.trans E⟩
      · exact ⟨M,O,(A l.1 (bag_in_seen t (H.2.2 l M)) O).trans E⟩
    simp only [E]
  | forget a t ih => simp [residual,ih H.1 A]
  | join t u ih iu =>
    simp only [residual,ih H.1 (fun i M=>A i (Finset.mem_union_left _ M)),
      iu H.2.1 (fun i M=>A i (Finset.mem_union_right _ M))]

/-- The root has no auxiliary variables, so rejecting its unit key is
exactly failure to extend the original assignment. -/
theorem empty_bag_extendible_iff (orig x : V→Bool) (t : Decomposition V) (well : valid t)
    (root : bag t=∅) :
    residualKey (cleanFormula (residual orig x t))≠none ↔
      ∃ y, sat y (formula t) ∧ agrees (seen t) orig true y x := by
  classical
  let z : V→Bool := fun _=>false
  have A := exact_residual orig x t well z
  have R (y : V→Bool) : agrees (bag t) orig false y z := by
    intro v h
    rw [root] at h
    simp at h
  simp only [R,and_true] at A
  rw [←A,←cleanFormula_iff_sat]
  constructor
  · intro ok c mem
    have C := (residual_shape orig x t well).2 c (mem_clean.1 mem).1
    have E : c=∅ := Finset.eq_empty_iff_forall_notMem.2 (fun l L=>by
      have O := C l L
      simp [root] at O)
    subst c
    exact False.elim (ok (rejected.2 (.inl mem)))
  · exact fun satIt E=>rejected_residual_unsat E z satIt

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF

open TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem live_key_facts {F : Formula V} {s : V→SignState}
    (H : residualKey F=some s) : (∅ : Clause V)∉F ∧
      ∀ i, (({positive i}:Clause V)∈F ↔ s i=.pos) ∧ (({negative i}:Clause V)∈F ↔ s i=.neg) := by
  classical
  by_cases e : (∅ : Clause V)∉F ∧ noUnitConflict F
  · have equal : signOf F=s := by simpa [residualKey,e] using H
    subst s
    refine ⟨e.1,?_⟩
    intro i
    by_cases p : ({positive i}:Clause V)∈F
    · have n : ({negative i}:Clause V)∉F := fun N=>e.2 i ⟨p,N⟩
      rw [signOf,if_pos p]
      simp [p,n]
    · by_cases n : ({negative i}:Clause V)∈F
      · rw [signOf,if_neg p,if_pos n]
        simp [p,n]
      · rw [signOf,if_neg p,if_neg n]
        simp [p,n]
  · simp [residualKey,e] at H

noncomputable def combineKeys (left right : Option (V→SignState)) : Option (V→SignState) := by
  classical
  exact left.bind fun p=>right.bind fun n=>
    if ∀ i, compatible (p i) (n i) then some (fun i=>signedJoin (p i) (n i)) else none

/-- At a join, the only state-dependent conflict is a pair of opposite
units; consistent results are exactly the coordinatewise ternary join. -/
theorem join_residual_keys (F G : Formula V) :
    residualKey (F∪G)=combineKeys (residualKey F) (residualKey G) := by
  classical
  cases hF : residualKey F with
  | none => simp [combineKeys,reject_union_l hF]
  | some l =>
    cases hG : residualKey G with
    | none =>
      have H : residualKey (F∪G)=none := by rw [Finset.union_comm]; exact reject_union_l hG
      simp [H,combineKeys]
    | some r =>
      obtain ⟨eF,Ft⟩ := live_key_facts hF
      obtain ⟨eG,Gt⟩ := live_key_facts hG
      have noE : (∅ : Clause V)∉F∪G := fun E=>(Finset.mem_union.1 E).elim eF eG
      have C : noUnitConflict (F∪G) ↔ ∀ i, compatible (l i) (r i) := by
        unfold noUnitConflict
        apply forall_congr'
        intro i
        obtain ⟨pF,nF⟩ := Ft i
        obtain ⟨pG,nG⟩ := Gt i
        rw [Finset.mem_union,Finset.mem_union,pF,nF,pG,nG]
        cases l i <;> cases r i <;> simp [compatible]
      by_cases ok : ∀ i, compatible (l i) (r i)
      · have H : signOf (F∪G) = fun i => signedJoin (l i) (r i) := by
          funext i
          have B := ok i
          obtain ⟨pF,nF⟩ := Ft i
          obtain ⟨pG,nG⟩ := Gt i
          simp only [signOf,Finset.mem_union,pF,nF,pG,nG]
          cases hl : l i <;> cases hr : r i <;>
            simp [hl,hr,compatible] at B <;> simp [hl,hr,signedJoin]
        simp [residualKey,noE,C.2 ok,combineKeys,ok,H]
      · have n : ¬noUnitConflict (F∪G) := fun h=>ok (C.1 h)
        simp [residualKey,n,combineKeys,ok]

end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

def rawKey (orig x : V→Bool) (t : Decomposition V) : Option (V→SignState) :=
  residualKey (cleanFormula (residual orig x t))

def bagKey (orig x : V→Bool) (t : Decomposition V) : Option (BoundaryUnits orig t) :=
  (rawKey orig x t).map (fun k i=>k i.val)

private theorem aux_card_sum (orig : V→Bool) (S : Finset V) :
    (originalVars orig S).card+(auxiliaryVars orig S).card=S.card := by
  have E := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i=>orig i=true)
  simpa [originalVars,auxiliaryVars,Bool.not_eq_true] using E

/-- The address space of the actual stored dense table does not contain
any exterior variable or per-witness coordinate. -/
theorem boundary_state_count (orig : V→Bool) (t : Decomposition V) :
    Fintype.card (BoundaryValues orig t × BoundaryUnits orig t)≤3^(bag t).card := by
  have S : Fintype.card SignState=3 := by decide
  have H := residual_bag_card (originalVars orig (bag t)).card (auxiliaryVars orig (bag t)).card
    (bag t).card (aux_card_sum orig (bag t)).le
  simpa [Fintype.card_prod,Fintype.card_fun,S] using H.2

/-- Restricting a unit key to the bag does not lose any actual constraint. -/
theorem decode_bagKey (orig x : V→Bool) (t : Decomposition V) (well : valid t) :
    (bagKey orig x t).map decodeKey=rawKey orig x t := by
  unfold bagKey
  cases H : rawKey orig x t with
  | none => rfl
  | some k =>
    change some (decodeKey (fun i=>k i.val))=some k
    congr 1
    funext i
    by_cases inBag : i∈auxiliaryVars orig (bag t)
    · simp [decodeKey,inBag]
    · have facts := (live_key_facts H).2 i
      have nn (b : Bool) : ({(i,b)} : Clause V)∉cleanFormula (residual orig x t) := by
        intro mem
        exact inBag ((residual_shape orig x t well).2 _ (mem_clean.1 mem).1 (i,b) (Finset.mem_singleton_self _))
      have pos : k i≠.pos := fun p=>nn true (facts.1.2 p)
      have neg : k i≠.neg := fun n=>nn false (facts.2.2 n)
      have E : k i=.none := by cases L : k i <;> simp_all
      simp [decodeKey,inBag,E]

private def combineAssignment {orig : V→Bool} {t : Decomposition V}
    (b : BoundaryValues orig t) (x : InteriorValues orig t) : V→Bool :=
  fun i=>if h:i∈originalVars orig (bag t) then b ⟨i,h⟩
    else if h:i∈originalVars orig (seen t \ bag t) then x ⟨i,h⟩ else false

def bagTable (orig : V→Bool) (t : Decomposition V) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) : ℤ :=
  ProjectedHistogram.tally (fun x : InteriorValues orig t=>bagKey orig (combineAssignment b x) t) s

private def binarySkeleton (orig : V→Bool) (t : Decomposition V) : Formula V :=
  binaryPart (cleanFormula (residual orig (fun _=>false) t))

/-- The exact formula input needed by a local transition is obtainable from
its bag-local unit key and the one precomputed binary skeleton. -/
theorem formula_from_key (orig x : V→Bool) (t : Decomposition V) (well : valid t)
    (s : BoundaryUnits orig t) (K : bagKey orig x t=some s) :
    binarySkeleton orig t ∪ unitsFor (decodeKey s)=cleanFormula (residual orig x t) := by
  have R : rawKey orig x t=some (decodeKey s) := by rw [←decode_bagKey orig x t well,K]; rfl
  have T := residual_reconstruct (fun c hc=>(residual_shape orig x t well).1 c (mem_clean.1 hc).1) R
  simpa only [binarySkeleton,←residual_binary_invariant orig x (fun _=>false) t well] using T

noncomputable def exactExtensionCount (orig : V→Bool) (t : Decomposition V)
    (b : BoundaryValues orig t) : ℤ := by
  classical
  exact ∑ x : InteriorValues orig t,
    if (∃ y, sat y (formula t) ∧ agrees (seen t) orig true y (combineAssignment b x)) then 1 else 0

/-- The unique state at a root with empty bag counts each extendible
projection once. This statement compares the count with the existential
formula directly, not with a count of auxiliary witnesses. -/
theorem root_bag_table_exact (orig : V→Bool) (t : Decomposition V) (well : valid t)
    (root : bag t=∅) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) :
    bagTable orig t b s = exactExtensionCount orig t b := by
  classical
  unfold bagTable ProjectedHistogram.tally exactExtensionCount
  apply Finset.sum_congr rfl
  intro x _
  let f := combineAssignment b x
  have E : bagKey orig f t=some s ↔ rawKey orig f t≠none := by
    unfold bagKey
    cases R : rawKey orig f t with
    | none => simp
    | some k =>
      simp only [Option.map_some,Option.some.injEq,reduceCtorEq,ne_eq,not_false_eq_true,iff_true]
      funext i
      have M := (Finset.mem_filter.1 i.2).1
      exact False.elim (Finset.notMem_empty i.val ((congrArg (fun c : Finset V => i.val∈c) root) ▸ M))
  have Z := E.trans (empty_bag_extendible_iff orig f t well root)
  split
  · rename_i h
    rw [if_pos (Z.1 h)]
  · rename_i h
    rw [if_neg (fun e=>h (Z.2 e))]

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

variable {V : Type} [DecidableEq V]

private def variableSplit {A B C : Finset V} {S : Type} (U : C=A∪B) (D : Disjoint A B) :
    (↥C→S) ≃ (↥A→S)×(↥B→S) where
  toFun f := (restrictAssign (U ▸ Finset.subset_union_left) f,restrictAssign (U ▸ Finset.subset_union_right) f)
  invFun p i := if h:i.val∈A then p.1 ⟨i.val,h⟩ else p.2 ⟨i.val,by
    have H : i.val∈A∪B := (congrArg (fun C : Finset V=>i.val∈C) U) ▸ i.2
    exact (Finset.mem_union.1 H).resolve_left h⟩
  left_inv f := by
    funext i
    by_cases h : i.val∈A
    · simp [h,restrictAssign]
    · simp [h,restrictAssign]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.2,restrictAssign]
    · funext i
      have n : i.val∉A := fun h=>(Finset.disjoint_left.1 D) h i.2
      simp [n,restrictAssign]

private abbrev InteriorSet (orig : V→Bool) (t : Decomposition V) := originalVars orig (seen t \ bag t)

private theorem interior_join_eq (orig : V→Bool) (t u : Decomposition V) (same : bag t=bag u) :
    InteriorSet orig (.join t u)=InteriorSet orig t∪InteriorSet orig u := by
  ext i
  simp only [InteriorSet,originalVars,seen,bag,←same,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union]
  tauto

private theorem interior_join_disjoint (orig : V→Bool) (t u : Decomposition V)
    (overlap : seen t∩seen u=bag t) :
    Disjoint (InteriorSet orig t) (InteriorSet orig u) := by
  apply Finset.disjoint_left.2
  intro i it iu
  have M := Finset.mem_sdiff.1 (Finset.mem_filter.1 it).1
  have N := Finset.mem_sdiff.1 (Finset.mem_filter.1 iu).1
  have H := Finset.mem_inter.2 ⟨M.1,N.1⟩
  exact M.2 (overlap ▸ H)

/-- Join assignment bijection: no witness multiplicity or assignment to a
shared forgotten variable is present in the product. -/
def interiorJoin (orig : V→Bool) (t u : Decomposition V) (same : bag t=bag u)
    (overlap : seen t∩seen u=bag t) :
    InteriorValues orig (.join t u) ≃ InteriorValues orig t×InteriorValues orig u :=
  variableSplit (interior_join_eq orig t u same) (interior_join_disjoint orig t u overlap)

private theorem sum_relabel {A B : Type} [Fintype A] [Fintype B] {S : Type}
    (e : A≃B) (f : A→Option S) (g : B→Option S) (h : ∀ a,f a=g (e a)) (s : S) :
    ProjectedHistogram.tally f s=ProjectedHistogram.tally g s := by
  classical
  unfold ProjectedHistogram.tally
  apply Fintype.sum_equiv e
  intro a
  simp only [h a]

end Decomposition
end SignedTwoCNF

namespace TernaryJoin

theorem functionAsTuple_compatible (n : ℕ) (a b : Fin n→SignState) :
    prodCompatible (functionAsTuple n a) (functionAsTuple n b) ↔ ∀ i, compatible (a i) (b i) := by
  induction n with
  | zero => simp [prodCompatible,Fin.forall_fin_zero]
  | succ n ih =>
    simp only [functionAsTuple,Equiv.trans_apply,Equiv.prodCongr_apply,Fin.consEquiv_symm_apply,
      Prod.map,Equiv.refl_apply,prodCompatible,Fin.tail,ih,Fin.forall_fin_succ]

theorem functionAsTuple_join (n : ℕ) (a b : Fin n→SignState) :
    functionAsTuple n (fun j=>signedJoin (a j) (b j))=
      prodJoin (functionAsTuple n a) (functionAsTuple n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [functionAsTuple,Equiv.trans_apply,Equiv.prodCongr_apply,Fin.consEquiv_symm_apply,
      Prod.map,Equiv.refl_apply,prodJoin,Fin.tail,ih]
    exact congrArg (Prod.mk (signedJoin (a 0) (b 0))) (ih (Fin.tail a) (Fin.tail b))

end TernaryJoin

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin

variable {V : Type} [DecidableEq V]

theorem tupleOrder_compatible {orig : V→Bool} {t : Decomposition V} (a b : BoundaryUnits orig t) :
    prodCompatible (tupleOrder orig t a) (tupleOrder orig t b) ↔ ∀ i, compatible (a i) (b i) := by
  simp only [tupleOrder, Equiv.trans_apply, functionAsTuple_compatible]
  constructor
  · intro h i
    simpa using h ((Finset.equivFin (auxiliaryVars orig (bag t))) i)
  · intro h i
    exact h ((Finset.equivFin (auxiliaryVars orig (bag t))).symm i)

theorem tupleOrder_union {orig : V→Bool} {t : Decomposition V} (a b : BoundaryUnits orig t) :
    tupleOrder orig t (fun j=>signedJoin (a j) (b j))=
      prodJoin (tupleOrder orig t a) (tupleOrder orig t b) := by
  simp only [tupleOrder,Equiv.trans_apply]
  exact functionAsTuple_join _ _ _

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin ProjectedHistogram

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem equalDomains_apply {A B : Finset V} {H : Type} (eq : A=B) (f : ↥A→H) (v : ↥B) :
    equalDomains eq f v = f ⟨v.val,eq.symm ▸ v.2⟩ := by rfl

private theorem option_tally_equiv {A S T : Type} [Fintype A] (e : S≃T) (fn : A→Option S) (s : S) :
    tally (fun x=>(fn x).map e) (e s)=tally fn s := by
  classical
  unfold tally
  apply Finset.sum_congr rfl
  intro x _
  cases h : fn x <;> simp [h]
private theorem combine_off {orig : V→Bool} {t : Decomposition V} (b : BoundaryValues orig t)
    (x : InteriorValues orig t) (v : V) (notBoundary : v∉originalVars orig (bag t))
    (inInterior : v∈InteriorSet orig t) : combineAssignment b x v=x ⟨v,inInterior⟩ := by
  unfold combineAssignment
  rw [dif_neg notBoundary,dif_pos inInterior]


private theorem parent_agrees_left (orig : V→Bool) (t u : Decomposition V)
    (same : bag t=bag u) (over : seen t∩seen u=bag t)
    (b : BoundaryValues orig t) (x : InteriorValues orig (.join t u)) :
    agrees (seen t) orig true (combineAssignment (t:=.join t u) b x)
      (combineAssignment b (interiorJoin orig t u same over x).1) := by
  intro v M O
  by_cases H : v∈bag t
  · have m : v∈originalVars orig (bag t) := Finset.mem_filter.2 ⟨H,O⟩
    simp [combineAssignment,bag,m]
  · have e : v∉originalVars orig (bag t) := fun w=>H ((Finset.mem_filter.1 w).1)
    have a : v∈InteriorSet orig t := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨M,H⟩,O⟩
    have p : v∈InteriorSet orig (.join t u) := (interior_join_eq orig t u same).symm ▸ Finset.mem_union_left _ a
    rw [combine_off (t:=.join t u) b x v e p,combine_off (t:=t) b _ v e a]
    rfl

private theorem parent_agrees_right (orig : V→Bool) (t u : Decomposition V)
    (same : bag t=bag u) (over : seen t∩seen u=bag t)
    (b : BoundaryValues orig t) (x : InteriorValues orig (.join t u)) :
    agrees (seen u) orig true (combineAssignment (t:=.join t u) b x)
      (combineAssignment (alignOriginal same b) (interiorJoin orig t u same over x).2) := by
  intro v M O
  by_cases H : v∈bag u
  · have e : v∈originalVars orig (bag u) := Finset.mem_filter.2 ⟨H,O⟩
    have a : v∈originalVars orig (bag t) := (congrArg (originalVars orig) same).symm ▸ e
    simp [combineAssignment,bag,a,e,alignOriginal,equalDomains_apply]
  · have e : v∉originalVars orig (bag u) := fun w=>H ((Finset.mem_filter.1 w).1)
    have a : v∉originalVars orig (bag t) := fun w=>e ((congrArg (originalVars orig) same) ▸ w)
    have i : v∈InteriorSet orig u := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨M,H⟩,O⟩
    have p : v∈InteriorSet orig (.join t u) := (interior_join_eq orig t u same).symm ▸ Finset.mem_union_right _ i
    rw [combine_off (t:=.join t u) b x v a p,combine_off (t:=u) (alignOriginal same b) _ v e i]
    rfl

private theorem rawKey_join (orig x : V→Bool) (t u : Decomposition V) :
    rawKey orig x (.join t u)=combineKeys (rawKey orig x t) (rawKey orig x u) := by
  simp only [rawKey,residual,clean_union,join_residual_keys]

private theorem absent_label (orig x : V→Bool) (t : Decomposition V) (ok : valid t)
    {k : V→SignState} (H : rawKey orig x t=some k) {i : V} (e : i∉auxiliaryVars orig (bag t)) : k i=.none := by
  have Z := decode_bagKey orig x t ok
  simp [bagKey,H] at Z
  have a := congrFun Z i
  simpa [decodeKey,e] using a.symm

private theorem bagTuple_join (orig x : V→Bool) (t u : Decomposition V)
    (vT : valid t) (vU : valid u) (same : bag t=bag u) :
    (bagKey orig x (.join t u)).map (tupleOrder orig t) =
      ((bagKey orig x t).map (tupleOrder orig t)).bind fun l=>
        ((bagKey orig x u).map (alignTuple orig same)).bind (joinLabel l) := by
  classical
  simp only [bagKey,rawKey_join]
  cases L : rawKey orig x t with
  | none => simp [combineKeys] <;> rfl
  | some a =>
    cases R : rawKey orig x u with
    | none => simp [combineKeys] <;> rfl
    | some b =>
      let left : BoundaryUnits orig t := fun i=>a i.val
      let right : BoundaryUnits orig t := fun i=>b i.val
      have E : alignTuple orig same (fun (i : ↥(auxiliaryVars orig (bag u)))=>b i.val)=tupleOrder orig t right := by
        unfold alignTuple
        rw [Equiv.trans_apply]
        congr 1
      have C : (∀ i,compatible (a i) (b i)) ↔ prodCompatible (tupleOrder orig t left) (tupleOrder orig t right) := by
        rw [tupleOrder_compatible]
        constructor
        · exact fun H i=>H i.val
        · intro H i
          by_cases h : i∈auxiliaryVars orig (bag t)
          · exact H ⟨i,h⟩
          · have h' : i∉auxiliaryVars orig (bag u) := fun e=>h ((congrArg (auxiliaryVars orig) same).symm ▸ e)
            simp [absent_label orig x t vT L h,absent_label orig x u vU R h',compatible]
      by_cases O : ∀ i,compatible (a i) (b i)
      · have good := C.1 O
        simp [combineKeys,O,E,joinLabel,good,←tupleOrder_union,left,right] <;> rfl
      · have bad : ¬prodCompatible (tupleOrder orig t left) (tupleOrder orig t right) := fun h=>O (C.2 h)
        simp [left] at bad
        simp [combineKeys,O,E,joinLabel,bad,left] <;> rfl

/-- The exact update at a join is the fast ternary convolution on the
observed bag table, with no dependence on the number of auxiliary witnesses. -/
theorem bagTable_join (orig : V→Bool) (t u : Decomposition V) (well : valid (.join t u))
    (b : BoundaryValues orig t) (s : BoundaryUnits orig t) :
    let same := well.2.2.1
    bagTable orig (.join t u) b s = fastJoin
      (fun l=>bagTable orig t b ((tupleOrder orig t).symm l))
      (fun r=>bagTable orig u (alignOriginal same b) ((alignTuple orig same).symm r))
      (tupleOrder orig t s) := by
  classical
  dsimp only
  obtain ⟨vT,vU,same,over⟩ := well
  let A (x : InteriorValues orig t) := (bagKey orig (combineAssignment b x) t).map (tupleOrder orig t)
  let B (x : InteriorValues orig u) :=
    (bagKey orig (combineAssignment (alignOriginal same b) x) u).map (alignTuple orig same)
  let paired (p : InteriorValues orig t×InteriorValues orig u) := (A p.1).bind fun a=>(B p.2).bind (joinLabel a)
  have Aeq (k) : tally A k=bagTable orig t b ((tupleOrder orig t).symm k) := by
    simpa only [A,bagTable,Equiv.apply_symm_apply] using
      option_tally_equiv (tupleOrder orig t) (fun x : InteriorValues orig t=>bagKey orig (combineAssignment b x) t)
        ((tupleOrder orig t).symm k)
  have Beq (k) : tally B k=bagTable orig u (alignOriginal same b) ((alignTuple orig same).symm k) := by
    simpa only [B,bagTable,Equiv.apply_symm_apply] using
      option_tally_equiv (alignTuple orig same) (fun x : InteriorValues orig u=>
        bagKey orig (combineAssignment (alignOriginal same b) x) u) ((alignTuple orig same).symm k)
  let e := interiorJoin orig t u same over
  have P (x : InteriorValues orig (.join t u)) :
      (bagKey orig (combineAssignment (t:=.join t u) b x) (.join t u)).map (tupleOrder orig t)=paired (e x) := by
    rw [bagTuple_join orig _ _ _ vT vU same]
    have L := residual_agrees_on_seen _ _ _ t vT (parent_agrees_left orig t u same over b x)
    have R := residual_agrees_on_seen _ _ _ u vU (parent_agrees_right orig t u same over b x)
    simpa [paired,A,B,bagKey,rawKey,e,L,R]
  calc
    _ = tally (fun x : InteriorValues orig (.join t u) =>
        (bagKey orig (combineAssignment (t:=.join t u) b x) (.join t u)).map (tupleOrder orig t)) (tupleOrder orig t s) :=
      (option_tally_equiv (tupleOrder orig t) _ s).symm
    _ = tally paired (tupleOrder orig t s) := sum_relabel e _ _ P _
    _ = fastJoin (tally A) (tally B) (tupleOrder orig t s) := (tally_join A B _).symm
    _ = _ := by rw [funext Aeq,funext Beq]

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

private def compressed (orig : V→Bool) (u : Decomposition V) (F : Formula V) :
    Option (BoundaryUnits orig u) := (residualKey (cleanFormula F)).map (fun k i=>k i.val)

private def uncompressed (orig : V→Bool) (u : Decomposition V) (s : BoundaryUnits orig u) :
    Formula V := binarySkeleton orig u∪unitsFor (decodeKey s)

private theorem raw_if_absent {orig x : V→Bool} {t : Decomposition V} (m : bagKey orig x t=none) :
    rawKey orig x t=none := by
  have e := m
  unfold bagKey at e
  cases H : rawKey orig x t <;> simp_all

private theorem raw_if_present {orig x : V→Bool} {t : Decomposition V} {s : BoundaryUnits orig t}
    (ok : valid t) (m : bagKey orig x t=some s) : rawKey orig x t=some (decodeKey s) := by
  rw [←decode_bagKey orig x t ok,m]
  rfl

private theorem common_interiors_push (orig : V→Bool) {u t : Decomposition V}
    (b : BoundaryValues orig u) (c : BoundaryValues orig t) (I : InteriorSet orig u=InteriorSet orig t)
    (next : BoundaryUnits orig t→Option (BoundaryUnits orig u))
    (correct : ∀ x : InteriorValues orig u,
      bagKey orig (combineAssignment b x) u =
        (bagKey orig (combineAssignment c (equalDomains I x)) t).bind next)
    (s : BoundaryUnits orig u) : bagTable orig u b s = pushTable (bagTable orig t c) next s := by
  unfold bagTable
  rw [←tally_push]
  exact sum_relabel (equalDomains I) _ _ correct s

private theorem combine_on {orig : V→Bool} {t : Decomposition V} (b : BoundaryValues orig t)
    (x : InteriorValues orig t) {v : V} (inBoundary : v∈originalVars orig (bag t)) :
    combineAssignment b x v=b ⟨v,inBoundary⟩ := by
  unfold combineAssignment
  rw [dif_pos inBoundary]

private theorem substitute_congr_on (orig x y : V→Bool) (c : Clause V)
    (A : ∀ l∈c, orig l.1=true → x l.1=y l.1) : substitute orig x c=substitute orig y c := by
  have E : (∃ l∈c,orig l.1=true ∧ x l.1=l.2) ↔ (∃ l∈c,orig l.1=true ∧ y l.1=l.2) := by
    apply exists_congr
    intro l
    constructor <;> rintro ⟨M,O,S⟩
    · exact ⟨M,O,(A l M O).symm.trans S⟩
    · exact ⟨M,O,(A l M O).trans S⟩
  simp only [substitute,E]

noncomputable def clauseStep (orig : V→Bool) (t : Decomposition V) (c : Clause V)
    (b : BoundaryValues orig t) (s : BoundaryUnits orig t) : Option (BoundaryUnits orig (.clause c t)) :=
  compressed orig (.clause c t) (substitute orig (valueAtBoundary b) c ∪ uncompressed orig t s)

/-- Adding a clause reads its original bits from the bag and scatters
counts to the deterministic next unit key. -/
theorem bagTable_clause (orig : V→Bool) (c : Clause V) (t : Decomposition V)
    (well : valid (.clause c t)) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) :
    bagTable orig (.clause c t) b s = pushTable (bagTable orig t b) (clauseStep orig t c b) s := by
  classical
  apply common_interiors_push orig (u:=.clause c t) (t:=t) b b rfl (clauseStep orig t c b) _ s
  intro i
  let x := combineAssignment b i
  change compressed orig (.clause c t) (substitute orig x c ∪ residual orig x t) =
    (bagKey orig x t).bind (clauseStep orig t c b)
  have w : substitute orig x c=substitute orig (valueAtBoundary b) c := by
    apply substitute_congr_on
    intro l L O
    have M : l.1∈originalVars orig (bag t) := Finset.mem_filter.2 ⟨well.2.2 l L,O⟩
    rw [show x l.1=b ⟨l.1,M⟩ from combine_on (t:=t) b i M]
    unfold valueAtBoundary
    rw [dif_pos M]
  cases D : bagKey orig x t with
  | none =>
    have E : residualKey (cleanFormula (substitute orig x c∪residual orig x t))=none := by
      rw [clean_union,Finset.union_comm]
      exact reject_union_l (raw_if_absent D)
    rw [compressed,E]
    rfl
  | some r =>
    have S : uncompressed orig t r=cleanFormula (residual orig x t) := formula_from_key orig x t well.1 r D
    simp only [Option.bind,clauseStep,S,compressed,clean_union,clean_idempotent,w]

private theorem interior_introduce (orig : V→Bool) (a : V) (t : Decomposition V) (fresh : a∉seen t) :
    InteriorSet orig (.introduce a t)=InteriorSet orig t := by
  have earlier : a∉bag t := fun m=>fresh (bag_in_seen t m)
  ext v
  by_cases E : v=a
  · subst v
    simp [originalVars,seen,bag,fresh,earlier]
  · simp [originalVars,seen,bag,E]

/-- Introducing a variable reindexes the original values or appends an
unset auxiliary digit. It does not create forgotten assignments. -/
theorem bagTable_introduce (orig : V→Bool) (a : V) (t : Decomposition V)
    (well : valid (.introduce a t)) (b : BoundaryValues orig (.introduce a t))
    (s : BoundaryUnits orig (.introduce a t)) :
    bagTable orig (.introduce a t) b s = pushTable (bagTable orig t (introBoundary b))
      (introduceStep orig a t) s := by
  classical
  let I := interior_introduce orig a t well.2
  apply common_interiors_push orig b (introBoundary b) I (introduceStep orig a t) _ s
  intro j
  let x := combineAssignment b j
  let y := combineAssignment (introBoundary b) (equalDomains I j)
  have E : residual orig x t=residual orig y t := by
    apply residual_agrees_on_seen orig x y t well.1
    intro v M O
    have ne : v≠a := fun h=>well.2 (h ▸ M)
    by_cases p : v∈bag t
    · have T : v∈originalVars orig (bag t) := Finset.mem_filter.2 ⟨p,O⟩
      have U : v∈originalVars orig (bag (.introduce a t)) := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem p,O⟩
      unfold x y
      rw [combine_on b j U,combine_on (introBoundary b) _ T]
      rfl
    · have T : v∉originalVars orig (bag t) := fun H=>p (Finset.mem_filter.1 H).1
      have U : v∉originalVars orig (bag (.introduce a t)) := fun H=>p ((Finset.mem_insert.1 (Finset.mem_filter.1 H).1).resolve_left ne)
      have z : v∈InteriorSet orig t := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨M,p⟩,O⟩
      have w : v∈InteriorSet orig (.introduce a t) := I.symm ▸ z
      unfold x y
      rw [combine_off (t:=.introduce a t) b j v U w,combine_off (t:=t) (introBoundary b) _ v T z]
      rw [equalDomains_apply]
  change (rawKey orig x (.introduce a t)).map _ = (bagKey orig y t).bind _
  have raw : rawKey orig x (.introduce a t)=rawKey orig y t := by simp only [rawKey,residual,E]
  rw [raw]
  cases H : bagKey orig y t with
  | none => rw [raw_if_absent H]; rfl
  | some r => rw [raw_if_present well.1 H]; rfl

private theorem interior_forget_aux {orig : V→Bool} (a : V) (t : Decomposition V) (O : orig a=false) :
    InteriorSet orig (.forget a t)=InteriorSet orig t := by
  ext v
  by_cases eq : v=a
  · subst v
    simp [originalVars,seen,bag,O]
  · simp [originalVars,seen,bag,eq]

private def assignPair {A B : Finset V} (f : ↥A→Bool) (g : ↥B→Bool) : V→Bool :=
  fun v=>if h:v∈A then f ⟨v,h⟩ else if h:v∈B then g ⟨v,h⟩ else false

private theorem assignPair_same {A B C D : Finset V} (ac : A=C) (bd : B=D)
    (f : ↥A→Bool) (g : ↥B→Bool) : assignPair f g = assignPair (equalDomains ac f) (equalDomains bd g) := by
  subst C
  subst D
  rfl

def forgetAuxStep (orig : V→Bool) (a : V) (t : Decomposition V)
    (s : BoundaryUnits orig t) : Option (BoundaryUnits orig (.forget a t)) :=
  compressed orig (.forget a t) (eliminate a (uncompressed orig t s))

/-- Existential elimination is one deterministic transition per old state. -/
theorem bagTable_forget_aux (orig : V→Bool) (a : V) (t : Decomposition V)
    (well : valid (.forget a t)) (O : orig a=false) (b : BoundaryValues orig (.forget a t))
    (s : BoundaryUnits orig (.forget a t)) :
    bagTable orig (.forget a t) b s = pushTable
      (bagTable orig t (equalDomains (original_forget_aux a t O) b)) (forgetAuxStep orig a t) s := by
  classical
  let B := original_forget_aux a t O
  let I := interior_forget_aux a t O
  apply common_interiors_push orig b (equalDomains B b) I (forgetAuxStep orig a t) _ s
  intro j
  let x := combineAssignment b j
  let y := combineAssignment (equalDomains B b) (equalDomains I j)
  have xy : x=y := assignPair_same B I b j
  change compressed orig (.forget a t) (if orig a then residual orig x t else eliminate a (residual orig x t)) =
    (bagKey orig y t).bind (forgetAuxStep orig a t)
  rw [←xy]
  simp only [O,Bool.false_eq_true,if_false]
  cases E : bagKey orig x t with
  | none =>
    have K := rejected_stays_rejected a (raw_if_absent E)
    rw [compressed,K]
    rfl
  | some z =>
    have R : uncompressed orig t z=cleanFormula (residual orig x t) := formula_from_key orig x t well.1 z E
    simp only [Option.bind,forgetAuxStep,R,eliminate_clean]

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open TernaryJoin ProjectedHistogram

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem interior_forget_orig {orig : V→Bool} (a : V) (t : Decomposition V)
    (atBag : a∈bag t) (O : orig a=true) : InteriorSet orig (.forget a t)={a}∪InteriorSet orig t := by
  ext v
  by_cases eq : v=a
  · subst v
    have A := bag_in_seen t atBag
    simp [originalVars,seen,bag,A,O]
  · simp [originalVars,seen,bag,eq]

private theorem interior_no_pivot (orig : V→Bool) (t : Decomposition V) {a : V} (atBag : a∈bag t) :
    Disjoint ({a}:Finset V) (InteriorSet orig t) := by
  apply Finset.disjoint_left.2
  intro i S I
  have e := Finset.mem_singleton.1 S
  subst i
  exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 I).1).2 atBag

private def singletonValues (a : V) : ((({a}:Finset V):Type)→Bool) ≃ Bool where
  toFun f := f ⟨a,Finset.mem_singleton_self _⟩
  invFun b := fun _=>b
  left_inv f := by
    funext v
    exact congrArg f (Subtype.ext (Finset.mem_singleton.1 v.2).symm)
  right_inv _ := rfl

private def splitForgotten (orig : V→Bool) (a : V) (t : Decomposition V)
    (atBag : a∈bag t) (O : orig a=true) : InteriorValues orig (.forget a t) ≃ Bool×InteriorValues orig t :=
  (variableSplit (interior_forget_orig a t atBag O) (interior_no_pivot orig t atBag)).trans
    (Equiv.prodCongr (singletonValues a) (Equiv.refl _))

private theorem forget_agrees {orig : V→Bool} {a : V} {t : Decomposition V}
    (atBag : a∈bag t) (O : orig a=true) (b : BoundaryValues orig (.forget a t))
    (x : InteriorValues orig (.forget a t)) :
    let pair := splitForgotten orig a t atBag O x
    agrees (seen t) orig true (combineAssignment b x) (combineAssignment (olderBoundary b pair.1) pair.2) := by
  dsimp only
  intro v M P
  by_cases same : v=a
  · subst v
    have h : a∉originalVars orig (bag (.forget a t)) := by simp [originalVars,bag]
    have old : a∈originalVars orig (bag t) := Finset.mem_filter.2 ⟨atBag,O⟩
    have new : a∈InteriorSet orig (.forget a t) := by
      rw [interior_forget_orig a t atBag O]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    rw [combine_off b x a h new,combine_on (olderBoundary b _) _ old]
    simp [olderBoundary]
    rfl
  · by_cases inBag : v∈bag t
    · have old : v∈originalVars orig (bag t) := Finset.mem_filter.2 ⟨inBag,P⟩
      have new : v∈originalVars orig (bag (.forget a t)) := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨same,inBag⟩,P⟩
      rw [combine_on b x new,combine_on (olderBoundary b _) _ old]
      simp [olderBoundary,same]
    · have old : v∉originalVars orig (bag t) := fun m=>inBag (Finset.mem_filter.1 m).1
      have new : v∉originalVars orig (bag (.forget a t)) := fun m=>inBag (Finset.mem_of_mem_erase (Finset.mem_filter.1 m).1)
      have q : v∈InteriorSet orig t := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨M,inBag⟩,P⟩
      have r : v∈InteriorSet orig (.forget a t) := by
        rw [interior_forget_orig a t atBag O]; exact Finset.mem_union_right _ q
      rw [combine_off b x v new r,combine_off (olderBoundary b _) _ v old q]
      rfl

/-- Projection counts add only across the two disjoint original assignments
introduced into the interior by forgetting this variable. -/
theorem bagTable_forget_orig (orig : V→Bool) (a : V) (t : Decomposition V)
    (well : valid (.forget a t)) (O : orig a=true) (b : BoundaryValues orig (.forget a t))
    (s : BoundaryUnits orig (.forget a t)) :
    let oldUnit := equalDomains (auxiliary_forget_orig a t O) s
    bagTable orig (.forget a t) b s = bagTable orig t (olderBoundary b false) oldUnit +
      bagTable orig t (olderBoundary b true) oldUnit := by
  classical
  dsimp only
  let f (x : InteriorValues orig (.forget a t)) := bagKey orig (combineAssignment b x) (.forget a t)
  let g (p : Bool×InteriorValues orig t) := bagKey orig (combineAssignment (olderBoundary b p.1) p.2) t
  let e := equalDomains (H:=SignState) (auxiliary_forget_orig a t O)
  let v := splitForgotten orig a t well.2 O
  have E (x : InteriorValues orig (.forget a t)) : (f x).map e=g (v x) := by
    have R := residual_agrees_on_seen orig _ _ t well.1 (forget_agrees well.2 O b x)
    simp only [f,g,bagKey,rawKey,residual,O,if_true,R,Option.map_map]
    congr 1
  calc
    _ = tally (fun x=>(f x).map e) (e s) := (option_tally_equiv e f s).symm
    _ = tally g (e s) := sum_relabel v _ _ E _
    _ = _ := by
      unfold bagTable
      simp only [tally]
      rw [Fintype.sum_prod_type]
      simp [g,e,Fintype.sum_bool,add_comm]

end Decomposition
end SignedTwoCNF

namespace TernaryJoin

open scoped BigOperators

private def total {h : Nat} (f : Table h) : ℤ := ∑ i, f i

private theorem total_slice {h : Nat} (f : Table (h+1)) (c : SignState)
    (nonneg : ∀ s,0≤f s) : total (fun s : TriProd h=>f (c,s))≤total f := by
  unfold total
  rw [Fintype.sum_prod_type]
  apply Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun s _=>nonneg (a,s))) (Finset.mem_univ c)

private theorem lowerSum_bound {h : Nat} (f : Table h) (nonneg : ∀ s,0≤f s) (s : TriProd h) :
    0≤zeta f s ∧ zeta f s≤total f := by
  classical
  rw [zeta_spec]
  unfold lowerSum total
  constructor
  · exact Finset.sum_nonneg (by intro i _; split <;> simp_all)
  · exact Finset.sum_le_sum (by intro i _; split <;> simp_all)

private theorem forward_total {h : Nat} (K : ℤ) (f : Table h)
    (nonneg : ∀ i,0≤f i) (mass : total f≤K) : forwardTrace K f := by
  classical
  induction h with
  | zero =>
    intro i
    exact ⟨nonneg i,(Finset.single_le_sum (fun a _=>nonneg a) (Finset.mem_univ i)).trans mass⟩
  | succ h ih =>
    have WI : Within K f := fun i=>⟨nonneg i,
        (Finset.single_le_sum (fun a _=>nonneg a) (Finset.mem_univ i)).trans mass⟩
    refine ⟨WI,fun i=>⟨(lowerSum_bound f nonneg i).1,(lowerSum_bound f nonneg i).2.trans mass⟩,?_⟩
    intro c
    exact ih (fun i=>f (c,i)) (fun i=>nonneg (c,i)) ((total_slice f c nonneg).trans mass)

private theorem inverse_from_count {h : Nat} (K : ℤ) (f : Table h)
    (nonneg : ∀ i,0≤f i) (mass : total f≤K) : inverseTrace K (zeta f) := by
  classical
  induction h with
  | zero =>
    exact fun i=>⟨(lowerSum_bound f nonneg i).1,(lowerSum_bound f nonneg i).2.trans mass⟩
  | succ h ih =>
    have WZ : Within K (zeta f) := fun i=>⟨(lowerSum_bound f nonneg i).1,(lowerSum_bound f nonneg i).2.trans mass⟩
    have W : Within K (mobius (zeta f)) := by
      rw [mobius_zeta]
      intro i
      exact ⟨nonneg i,(Finset.single_le_sum (fun a _=>nonneg a) (Finset.mem_univ i)).trans mass⟩
    refine ⟨WZ,W,?_⟩
    intro c
    have eq : inverseSlice (zeta f) c=zeta (fun i=>f (c,i)) := by
      funext i
      cases c <;> simp [inverseSlice,zeta]
    rw [eq]
    exact ih (fun i=>f (c,i)) (fun i=>nonneg (c,i)) ((total_slice f c nonneg).trans mass)

end TernaryJoin

namespace ProjectedHistogram

open TernaryJoin

variable {A B : Type} [Fintype A] [Fintype B]

private theorem tally_nonneg {S : Type} [DecidableEq S] (f : A→Option S) (s : S) : 0≤tally f s := by
  unfold tally
  exact Finset.sum_nonneg (by intro a _; split <;> decide)

/-- Join intermediates are bounded by the number of pairs of independent
forgotten assignments. Both forward passes may use this common bound when
that product bounds both individual assignment spaces. -/
theorem full_join_trace {h : Nat} (f : A→Option (TriProd h)) (g : B→Option (TriProd h))
    (nonemptyA : 1≤Fintype.card A) (nonemptyB : 1≤Fintype.card B) :
    let K : ℤ := (Fintype.card A:ℤ)*(Fintype.card B:ℤ)
    forwardTrace K (tally f) ∧ forwardTrace K (tally g) ∧
      inverseTrace K (fun s=>zeta (tally f) s * zeta (tally g) s) := by
  classical
  dsimp only
  have KA : (Fintype.card A:ℤ)≤(Fintype.card A:ℤ)*(Fintype.card B:ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (Fintype.card A) nonemptyB
  have KB : (Fintype.card B:ℤ)≤(Fintype.card A:ℤ)*(Fintype.card B:ℤ) := by
    rw [mul_comm]
    exact_mod_cast Nat.le_mul_of_pos_right (Fintype.card B) nonemptyA
  refine ⟨forward_total _ _ (tally_nonneg f) ((tally_subset_bound f Finset.univ).trans KA),
    forward_total _ _ (tally_nonneg g) ((tally_subset_bound g Finset.univ).trans KB),?_⟩
  let k (p : A×B) := (f p.1).bind fun a=>(g p.2).bind (joinLabel a)
  have E : naiveJoin (tally f) (tally g)=tally k := by
    rw [←exact_fast_join]
    funext s
    exact tally_join f g s
  have Z : (fun s=>zeta (tally f) s*zeta (tally g) s)=zeta (tally k) := by
    funext s
    rw [←E,zeta_join]
  rw [Z]
  apply inverse_from_count _ _ (tally_nonneg k)
  simpa only [total,Fintype.card_prod,Nat.cast_mul] using tally_subset_bound k Finset.univ

end ProjectedHistogram

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem binary_normalized (F : Formula V) :
    binaryPart (cleanFormula (binaryPart (cleanFormula F)))=binaryPart (cleanFormula F) := by
  classical
  ext c
  simp only [binaryPart,Finset.mem_filter,mem_clean]
  tauto

private theorem binary_isTwo (F : Formula V) : isTwo (binaryPart F) := by
  intro c C
  have e : c.card=2 := of_decide_eq_true (Finset.mem_filter.1 C).2
  omega

private theorem skeleton_forget (orig : V→Bool) (a : V) (t : Decomposition V) (ok : valid t) :
    updateSkeleton orig a (binarySkeleton orig t)=binarySkeleton orig (.forget a t) := by
  classical
  unfold updateSkeleton
  by_cases O : orig a=true
  · simp [binarySkeleton,residual,O]
  · simp only [binarySkeleton,residual,if_neg O]
    exact (eliminate_binary_depends_only_on_binary a (residual_shape orig (fun _=>false) t ok).1
      (binary_isTwo _) (binary_normalized _).symm).symm

private theorem unitsInside_exact {orig : V→Bool} {t : Decomposition V} (s : BoundaryUnits orig t) :
    unitsInside s=unitsFor (decodeKey s) := by
  classical
  ext c
  simp only [unitsInside,unitsFor,Finset.mem_image,Finset.mem_filter,Finset.mem_attach,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,n,rfl⟩
    exact ⟨a.val,by simpa [decodeKey,a.2] using n,by simp [decodeKey,a.2]⟩
  · rintro ⟨a,n,h⟩
    have m : a∈auxiliaryVars orig (bag t) := by
      by_contra z
      exact n (dif_neg z)
    exact ⟨⟨a,m⟩,by simpa [decodeKey,m] using n,by simpa [decodeKey,m] using h⟩

private theorem localKey_exact (orig : V→Bool) (t : Decomposition V) (F : Formula V)
    (shape : ∀ c∈F,clauseFits c (auxiliaryVars orig (bag t))) :
    localKey orig t F=compressed orig t F := by
  classical
  have E : (∀ a∈auxiliaryVars orig (bag t),¬({positive a}∈cleanFormula F ∧ {negative a}∈cleanFormula F))
      ↔ noUnitConflict (cleanFormula F) := by
    constructor
    · intro h a both
      have M := shape {positive a} (mem_clean.1 both.1).1 (positive a) (Finset.mem_singleton_self _)
      exact h a M both
    · exact fun h a _=>h a
  simp only [localKey,compressed,residualKey,E]
  split <;> rfl

private theorem skeleton_units_fit (orig : V→Bool) (t : Decomposition V) (ok : valid t)
    (s : BoundaryUnits orig t) :
    ∀ d∈binarySkeleton orig t∪unitsInside s,clauseFits d (auxiliaryVars orig (bag t)) := by
  intro d D l M
  rcases Finset.mem_union.1 D with B|U
  · exact (residual_shape orig (fun _=>false) t ok).2 d (mem_clean.1 (Finset.mem_filter.1 B).1).1 l M
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 U
    obtain rfl := Finset.mem_singleton.1 M
    exact a.2

private theorem local_clause_eq (orig : V→Bool) (c : Clause V) (t : Decomposition V)
    (ok : valid (.clause c t)) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) :
    evalClauseStep orig t c (binarySkeleton orig t) b s=clauseStep orig t c b s := by
  unfold evalClauseStep
  rw [localKey_exact]
  · rw [unitsInside_exact]
    rfl
  · intro d D l L
    rcases Finset.mem_union.1 D with N|U
    · have R := mem_substitute_subset orig (valueAtBoundary b) N
      exact Finset.mem_filter.2 ⟨ok.2.2 l (R.1 L),R.2 l L⟩
    · exact skeleton_units_fit orig t ok.1 s d U l L

private theorem local_forget_eq (orig : V→Bool) (a : V) (t : Decomposition V) (ok : valid t)
    (s : BoundaryUnits orig t) :
    evalForgetStep orig a t (binarySkeleton orig t) s=forgetAuxStep orig a t s := by
  unfold evalForgetStep
  rw [localKey_exact]
  · rw [unitsInside_exact]
    rfl
  · intro d D l L
    have H := eliminate_vars a _ _ (skeleton_units_fit orig t ok s) d D l L
    have M := Finset.mem_filter.1 (Finset.mem_of_mem_erase H)
    exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 H).1,M.1⟩,M.2⟩

private theorem evaluate_correct (orig : V→Bool) (t : Decomposition V) (ok : valid t) :
    (evaluate orig t ok).skeleton=binarySkeleton orig t ∧ (evaluate orig t ok).entries=bagTable orig t := by
  classical
  induction t with
  | leaf =>
    refine ⟨rfl,?_⟩
    funext b s
    change 1=bagTable orig .leaf b s
    symm
    rw [root_bag_table_exact orig .leaf ok rfl b s]
    have emptyFor all : sat all (formula (Decomposition.leaf : Decomposition V)) := by simp [sat,formula]
    have A (x : InteriorValues orig (.leaf : Decomposition V)) :
        ∃ y,sat y (formula (Decomposition.leaf : Decomposition V)) ∧ agrees (seen .leaf) orig true y (combineAssignment b x) :=
      ⟨fun _=>false,emptyFor _,by simp [seen,agrees]⟩
    have H : Fintype.card (InteriorValues orig (.leaf : Decomposition V))=1 := by
      have E : originalVars orig (seen (.leaf : Decomposition V) \ bag .leaf)=∅ := by
        simp [originalVars,seen,bag]
      rw [Fintype.card_fun,Fintype.card_coe,E]
      simp
    simp [exactExtensionCount,A,H]
  | introduce a t ih =>
    obtain ⟨S,T⟩ := ih ok.1
    simp only [evaluate,S,T]
    exact ⟨rfl,by funext b s; exact (bagTable_introduce orig a t ok b s).symm⟩
  | clause c t ih =>
    obtain ⟨S,T⟩ := ih ok.1
    simp only [evaluate,S,T]
    constructor
    · simp only [binarySkeleton,residual,binary_clean_union]
    · funext b s
      rw [funext (local_clause_eq orig c t ok b)]
      exact (bagTable_clause orig c t ok b s).symm
  | forget a t ih =>
    obtain ⟨S,T⟩ := ih ok.1
    simp only [evaluate,S,T]
    refine ⟨skeleton_forget orig a t ok.1,?_⟩
    funext b s
    by_cases O : orig a=true
    · simpa only [dif_pos O] using (bagTable_forget_orig orig a t ok O b s).symm
    · rw [dif_neg O,funext (local_forget_eq orig a t ok.1)]
      exact
        (bagTable_forget_aux orig a t ok (Bool.eq_false_of_not_eq_true O) b s).symm
  | join t u ih ik =>
    obtain ⟨S,T⟩ := ih ok.1
    obtain ⟨U,W⟩ := ik ok.2.1
    simp only [evaluate,S,T,U,W]
    refine ⟨by simp only [binarySkeleton,residual,binary_clean_union],?_⟩
    funext b s
    exact (bagTable_join orig t u ok b s).symm

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem bag_le_width (t : Decomposition V) : (bag t).card≤bagWidth t := by
  induction t with
  | leaf => simp [bag,bagWidth]
  | introduce a t ih => exact le_max_left _ _
  | clause c t ih => exact ih
  | forget a t ih => exact le_max_left _ _
  | join t u ih ju => exact ih.trans (le_max_left _ _)

private theorem slots_bound (orig : V→Bool) (t : Decomposition V) (h : Nat)
    (size : (bag t).card≤h) : slots orig t≤3^h :=
  (residual_bag_card _ _ _ (by unfold signCount; rw [aux_card_sum]; exact size)).2

private theorem aux_le_width (orig : V→Bool) (t : Decomposition V) (h : Nat)
    (size : (bag t).card≤h) : signCount orig t≤h :=
  (Finset.card_filter_le _ _).trans size

private theorem join_charge (orig : V→Bool) (t : Decomposition V) (h : Nat) (size : (bag t).card≤h) :
    valueCount orig t*joinOps (signCount orig t)≤(6*h+1)*3^h := by
  have C := Nat.mul_le_mul_left (valueCount orig t) (joinOps_bound (signCount orig t))
  have D := Nat.mul_le_mul (show 6*signCount orig t+1≤6*h+1 by have X := aux_le_width orig t h size; omega)
    (slots_bound orig t h size)
  unfold slots at D
  have E : valueCount orig t*((6*signCount orig t+1)*3^signCount orig t)=
      (6*signCount orig t+1)*(valueCount orig t*3^signCount orig t) := by ring
  exact C.trans (E.symm ▸ D)

private theorem intro_charge (orig : V→Bool) (a : V) (t : Decomposition V) (h : Nat)
    (size : (bag (.introduce a t)).card≤h) : valueCount orig (.introduce a t)*3^signCount orig t≤3^h := by
  apply le_trans _ (slots_bound orig (.introduce a t) h size)
  unfold slots
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
  exact Finset.card_le_card (fun i m=>by
    obtain ⟨M,O⟩ := Finset.mem_filter.1 m
    exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem M,O⟩)

private theorem arithmeticWork_bound (orig : V→Bool) (t : Decomposition V) (h : Nat) (width : bagWidth t≤h) :
    arithmeticWork orig t≤nodeCount t*((6*h+1)*3^h) := by
  have weak : 3^h≤(6*h+1)*3^h := by
    simpa only [one_mul] using Nat.mul_le_mul_right (3^h) (show 1≤6*h+1 by omega)
  induction t with
  | leaf => simp [arithmeticWork]
  | introduce a t ih =>
    have T := ih ((le_max_right _ _).trans width)
    have N := (intro_charge orig a t h ((bag_le_width (.introduce a t)).trans width)).trans weak
    simpa [arithmeticWork,nodeCount,Nat.add_mul] using Nat.add_le_add T N
  | clause c t ih =>
    have T := ih width
    have N := (slots_bound orig t h ((bag_le_width t).trans width)).trans weak
    simpa [arithmeticWork,nodeCount,Nat.add_mul] using Nat.add_le_add T N
  | forget a t ih =>
    have w : bagWidth t≤h := (le_max_right _ _).trans width
    have N := (slots_bound orig t h ((bag_le_width t).trans w)).trans weak
    simpa [arithmeticWork,nodeCount,Nat.add_mul] using Nat.add_le_add (ih w) N
  | join t u ih ju =>
    have w : bagWidth t≤h := (le_max_left _ _).trans width
    have w' : bagWidth u≤h := (le_max_right _ _).trans width
    have N := join_charge orig t h ((bag_le_width t).trans w)
    simpa [arithmeticWork,nodeCount,Nat.add_mul] using Nat.add_le_add (Nat.add_le_add (ih w) (ju w')) N

private theorem interiorCount (orig : V→Bool) (t : Decomposition V) :
    Fintype.card (InteriorValues orig t)=2^(InteriorSet orig t).card := by
  simp only [InteriorValues,InteriorSet,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]

private theorem interior_le (orig : V→Bool) (t : Decomposition V) :
    (InteriorSet orig t).card≤projectionSize orig :=
  Finset.card_le_card (fun a M=>Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 M).2⟩)

private theorem table_counts_fit (orig : V→Bool) (t : Decomposition V) (ok : valid t)
    (b : BoundaryValues orig t) (k : Finset (BoundaryUnits orig t)) :
    0≤∑ j∈k, (evaluate orig t ok).entries b j ∧ ∑ j∈k, (evaluate orig t ok).entries b j≤(2:ℤ)^projectionSize orig := by
  classical
  rw [(evaluate_correct orig t ok).2]
  let f (x : InteriorValues orig t) := bagKey orig (combineAssignment b x) t
  refine ⟨Finset.sum_nonneg (fun a _=>tally_nonneg f a),?_⟩
  have E := tally_subset_bound f k
  apply E.trans
  rw [interiorCount,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by decide) (interior_le orig t)

private theorem forwardTrace_mono {h : Nat} {K L : ℤ} (f : Table h) (H : K≤L) :
    forwardTrace K f → forwardTrace L f := by
  induction h with
  | zero => exact fun M i=>⟨(M i).1,(M i).2.trans H⟩
  | succ h ih =>
    rintro ⟨I,O,R⟩
    exact ⟨fun i=>⟨(I i).1,(I i).2.trans H⟩,fun i=>⟨(O i).1,(O i).2.trans H⟩,fun c=>ih _ (R c)⟩

private theorem inverseTrace_mono {h : Nat} {K L : ℤ} (f : Table h) (H : K≤L) :
    inverseTrace K f → inverseTrace L f := by
  induction h with
  | zero => exact fun M i=>⟨(M i).1,(M i).2.trans H⟩
  | succ h ih =>
    rintro ⟨I,O,R⟩
    exact ⟨fun i=>⟨(I i).1,(I i).2.trans H⟩,fun i=>⟨(O i).1,(O i).2.trans H⟩,fun c=>ih _ (R c)⟩

private theorem evaluated_join_fits (orig : V→Bool) (t u : Decomposition V) (ok : valid (.join t u))
    (b : BoundaryValues orig t) : joinFits orig t u ok b ((2:ℤ)^projectionSize orig) := by
  classical
  let f (x : InteriorValues orig t) := (bagKey orig (combineAssignment b x) t).map (tupleOrder orig t)
  let g (x : InteriorValues orig u) := (bagKey orig (combineAssignment (alignOriginal ok.2.2.1 b) x) u).map
    (alignTuple orig ok.2.2.1)
  have A : (fun p=>(evaluate orig t ok.1).entries b ((tupleOrder orig t).symm p))=tally f := by
    funext p
    rw [(evaluate_correct orig t ok.1).2]
    simpa only [f,bagTable,Equiv.apply_symm_apply] using
      (option_tally_equiv (tupleOrder orig t) (fun x : InteriorValues orig t=>bagKey orig (combineAssignment b x) t)
        ((tupleOrder orig t).symm p)).symm
  have B : (fun p=>(evaluate orig u ok.2.1).entries (alignOriginal ok.2.2.1 b) ((alignTuple orig ok.2.2.1).symm p))=tally g := by
    funext p
    rw [(evaluate_correct orig u ok.2.1).2]
    simpa only [g,bagTable,Equiv.apply_symm_apply] using
      (option_tally_equiv (alignTuple orig ok.2.2.1) (fun x : InteriorValues orig u=>
        bagKey orig (combineAssignment (alignOriginal ok.2.2.1 b) x) u) ((alignTuple orig ok.2.2.1).symm p)).symm
  have N : (Fintype.card (InteriorValues orig t):ℤ)*(Fintype.card (InteriorValues orig u):ℤ)≤(2:ℤ)^projectionSize orig := by
    rw [interiorCount,interiorCount,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    apply pow_le_pow_right₀ (by decide)
    have U := interior_le orig (.join t u)
    rwa [interior_join_eq orig t u ok.2.2.1,Finset.card_union_of_disjoint (interior_join_disjoint orig t u ok.2.2.2)] at U
  have pos (v : Decomposition V) : 1≤Fintype.card (InteriorValues orig v) := by
    rw [interiorCount]
    exact Nat.two_pow_pos _
  have ⟨P,Q,R⟩ := full_join_trace f g (pos t) (pos u)
  unfold joinFits
  rw [A,B]
  exact ⟨forwardTrace_mono _ N P,forwardTrace_mono _ N Q,inverseTrace_mono _ N R⟩

end Decomposition
end SignedTwoCNF

namespace SignedTwoCNF
namespace Decomposition

open ProjectedHistogram TernaryJoin

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem root_count_global (orig : V→Bool) (t : Decomposition V) (ok : valid t)
    (root : bag t=∅) (covers : seen t=Finset.univ) (b : BoundaryValues orig t) (s : BoundaryUnits orig t) :
    (evaluate orig t ok).entries b s=projectedCount orig t := by
  classical
  rw [(evaluate_correct orig t ok).2,root_bag_table_exact orig t ok root b s]
  let same : InteriorSet orig t=originalVars orig (Finset.univ : Finset V) := by
    simp [InteriorSet,covers,root]
  let eq := equalDomains (H:=Bool) same
  unfold exactExtensionCount projectedCount
  refine Fintype.sum_equiv eq _ _ (fun x=>?_)
  have e (y : V→Bool) : agrees (seen t) orig true y (combineAssignment b x) ↔
      ∀ a : (originalVars orig Finset.univ),y a.val=eq x a := by
    constructor
    · intro A ⟨a,M⟩
      have O := (Finset.mem_filter.1 M).2
      have B : a∉originalVars orig (bag t) := by simp [root,originalVars]
      have I : a∈InteriorSet orig t := same.symm ▸ M
      exact (A a (by simp [covers]) O).trans (combine_off b x a B I)
    · intro A a _ O
      have M : a∈originalVars orig (Finset.univ : Finset V) := Finset.mem_filter.2 ⟨Finset.mem_univ _,O⟩
      have B : a∉originalVars orig (bag t) := by simp [root,originalVars]
      have I : a∈InteriorSet orig t := same.symm ▸ M
      exact (A ⟨a,M⟩).trans (combine_off b x a B I).symm
  congr 1
  exact propext (exists_congr (fun y=>and_congr_right (fun _=>e y)))

/-- Signed projected 2-CNF counting with a supplied valid nice decomposition.
Projection fixes the variables tagged `orig`; existential auxiliary choices
are never counted with multiplicity. The integer bound includes the
materialized forward/inverse join passes and all partial scatter sums. -/
theorem fast_projected_counting {V : Type} [Fintype V] [DecidableEq V] (orig : V→Bool)
    (t : Decomposition V) (ok : valid t) (h : Nat) (width : bagWidth t≤h) :
    Fintype.card (BoundaryValues orig t × BoundaryUnits orig t)≤3^h ∧
    arithmeticWork orig t≤nodeCount t*((6*h+1)*3^h) ∧
    (∀ b : BoundaryValues orig t,∀ k : Finset (BoundaryUnits orig t),
      0≤∑ s∈k, (evaluate orig t ok).entries b s ∧
      (∑ s∈k, (evaluate orig t ok).entries b s)≤(2:ℤ)^projectionSize orig) ∧
    (∀ (l r : Decomposition V) (v : valid (.join l r)) (b : BoundaryValues orig l),
      joinFits orig l r v b ((2:ℤ)^projectionSize orig)) ∧
    (bag t=∅ → seen t=Finset.univ → ∀ b s,(evaluate orig t ok).entries b s=projectedCount orig t) := by
  refine ⟨(boundary_state_count orig t).trans (Nat.pow_le_pow_right (by decide) ((bag_le_width t).trans width)),
    arithmeticWork_bound orig t h width,table_counts_fit orig t ok, evaluated_join_fits orig,?_⟩
  exact root_count_global orig t ok

end Decomposition
end SignedTwoCNF

open SignedTwoCNF SignedTwoCNF.Decomposition
open scoped BigOperators

theorem solution {V : Type} [Fintype V] [DecidableEq V] (orig : V→Bool)
    (t : Decomposition V) (ok : valid t) (h : Nat) (width : bagWidth t≤h) :
    Fintype.card (BoundaryValues orig t × BoundaryUnits orig t)≤3^h ∧
    arithmeticWork orig t≤nodeCount t*((6*h+1)*3^h) ∧
    (∀ b : BoundaryValues orig t,∀ k : Finset (BoundaryUnits orig t),
      0≤∑ s∈k, (evaluate orig t ok).entries b s ∧
      (∑ s∈k, (evaluate orig t ok).entries b s)≤(2:ℤ)^projectionSize orig) ∧
    (∀ (l r : Decomposition V) (v : valid (.join l r)) (b : BoundaryValues orig l),
      joinFits orig l r v b ((2:ℤ)^projectionSize orig)) ∧
    (bag t=∅ → seen t=Finset.univ → ∀ b s,(evaluate orig t ok).entries b s=projectedCount orig t) := by
  exact fast_projected_counting orig t ok h width
