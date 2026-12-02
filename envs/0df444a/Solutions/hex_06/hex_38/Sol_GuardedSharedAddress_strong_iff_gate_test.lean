-- Prove2me | solution 1 for GuardedSharedAddress.strong_iff_gate_test
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:18:59.530659+00:00
-- url     : https://prove2.me/submissions/d3f9ce03-c490-41d2-894d-3eb303c83243

import Definitions.hex_ef.hex_b8.Def_GuardedUPBackdoors

open GuardedUPBackdoors
namespace P06GuardProof
private theorem nn {V : Type} (l : Lit V) : neg (neg l) = l := by cases l with | mk x b => cases b <;> rfl
private theorem incompatible {V : Type} {a : V → Bool} {l : Lit V} (h : Holds a l) : ¬ Holds a (neg l) := by
  rcases l with ⟨x,b⟩; cases b <;> simp_all [Holds,neg]
private def Cons {V : Type} (P : Lit V → Prop) := ∀ x, P x → ¬ P (neg x)
private def Closed {d} (H : Block d) (P : Lit (Fin d) → Prop) := ∀ x y, Edge H x y → P x → P y
private theorem reverseEdge {d} {H : Block d} {a b} (h : Edge H a b) : Edge H (neg b) (neg a) := by
  obtain ⟨p,hp,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · exact ⟨p,hp,Or.inr ⟨rfl,nn _⟩⟩
  · exact ⟨p,hp,Or.inl ⟨rfl,nn _⟩⟩
private theorem reverseReach {d} {H : Block d} {a b} (h : Reach H a b) : Reach H (neg b) (neg a) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (reverseEdge step)).trans ih
private theorem across {d} {H : Block d} {P} (cl : Closed H P) {a b} (h : Reach H a b) (v : P a) : P b := by
  induction h with
  | refl => exact v
  | tail _ step ih => exact cl _ _ step ih
private theorem enlarge {d} {H : Block d} {P} {s : Lit (Fin d)} (hc : Cons P) (hl : Closed H P)
    (unset : ¬P (neg s)) (safe : ¬Reach H s (neg s)) : Cons (fun t => P t ∨ Reach H s t) ∧ Closed H (fun t => P t ∨ Reach H s t) := by
  constructor
  · intro x h k
    rcases h with h|h <;> rcases k with k|k
    · exact hc _ h k
    · exact unset (across hl (by simpa only [nn] using reverseReach k) h)
    · exact unset (across hl (reverseReach h) k)
    · exact safe (h.trans (by simpa only [nn] using reverseReach k))
  · rintro a b e (ha|ha)
    · exact Or.inl (hl _ _ e ha)
    · exact Or.inr (ha.tail e)

/-- A seed avoiding all contradictory SCCs extends to a consistent implication-closed
  partial valuation. Each newly assigned polarity contributes its entire forward cone. -/
private theorem avoid {d} (H : Block d) (D : Finset (Fin d)) (miss : ∀ x ∈ D, ¬Core H x) :
    ∃ P : Lit (Fin d) → Prop, Cons P ∧ Closed H P ∧ ∀ x ∈ D, ∃ b, P (x,b) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => False,by simp [Cons],by simp [Closed],by simp⟩
  | @insert x D _ ih =>
    obtain ⟨P,co,cl,cover⟩:=ih (fun y hy => miss _ (Finset.mem_insert_of_mem hy))
    by_cases already : ∃ b, P (x,b)
    · exact ⟨P,co,cl,fun y hy => (Finset.mem_insert.mp hy).elim (fun e => e ▸ already) (cover y)⟩
    have nc := miss x (Finset.mem_insert_self ..)
    have side : ∃ b : Bool, ¬Reach H (x,b) (neg (x,b)) := by
      by_cases h : Reach H (x,false) (x,true)
      · exact ⟨true,fun k => nc ⟨h,k⟩⟩
      · exact ⟨false,h⟩
    obtain ⟨b,safe⟩:=side
    obtain ⟨q,r⟩:=enlarge co cl (s:=(x,b)) (fun h=>already ⟨!b,h⟩) safe
    refine ⟨_,q,r,?_⟩
    intro y hy;rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨b,Or.inr .refl⟩
    · obtain ⟨z,hz⟩:=cover _ hy;exact ⟨z,Or.inl hz⟩

private def tag {A B : Type} (P : A → Prop) (Q : B → Prop) : Sum A B → Prop := Sum.elim P Q
private theorem sound {g d m} {S : Address g d m} {sg sd P Q}
    (hs : ∀ l, sg l → P l) (ht : ∀ l, sd l → Q l)
    (hu : ∀ c ∈ S.gates, ∀ l ∈ c, (∀ x ∈ c, x ≠ l → P (neg x)) → P l)
    (hoff : ∀ i, ∀ p ∈ S.block i, Q (neg p.1) → Q (neg p.2) → P (S.leaf i,false))
    (hleft : ∀ i, ∀ p ∈ S.block i, P (S.leaf i,true) → Q (neg p.2) → Q p.1)
    (hright : ∀ i, ∀ p ∈ S.block i, P (S.leaf i,true) → Q (neg p.1) → Q p.2)
    {t} (e : Full S sg sd t) : tag P Q t := by
  induction e with
  | gate h => exact hs _ h
  | data h => exact ht _ h
  | unit hc hl _ ih => exact hu _ hc _ hl ih
  | off hp _ _ h k => exact hoff _ _ hp h k
  | left hp _ _ h k => exact hleft _ _ hp h k
  | right hp _ _ h k => exact hright _ _ hp h k
private theorem noConflict {g d m} {S : Address g d m} {sg sd P Q}
    (map : ∀ {t}, Full S sg sd t → tag P Q t) (gp : ¬GateConflict S P) (dq : Cons Q) : ¬FullConflict S sg sd := by
  rintro ((⟨l,h,k⟩|⟨c,h,k⟩)|⟨l,h,k⟩)
  · exact gp (Or.inl ⟨l,map h,map k⟩)
  · exact gp (Or.inr ⟨c,h,fun l hl=>map (k l hl)⟩)
  · exact dq _ (map h) (map k)
private theorem fromStrongHits {g d m} {S : Address g d m} (iso : Isolates S) {G D} (strong : Strong S G D) : Hits S D := by
  classical
  intro i; by_contra no
  obtain ⟨P,co,cl,cover⟩:=avoid (S.block i) D (fun x hx h=>no ⟨x,hx,h⟩)
  let b : Fin d → Bool := fun x=>decide (P (x,true))
  have data : ∀ l, Seeds D b l → P l := by
    rintro ⟨x,z⟩ ⟨hx,hw⟩;change decide (P (x,true))=z at hw
    obtain ⟨v,hv⟩:=cover _ hx
    cases z <;> cases v <;> simp_all
  obtain ⟨a,model,unique⟩:=iso i
  have on (j) (h : Holds a (S.leaf j,true)) : j=i := by simpa [Holds,unique] using h
  have off (j) (h : j≠i) : Holds a (S.leaf j,false) := by simp [Holds,unique,h]
  have mp : ∀ {t}, Full S (Seeds G a) (Seeds D b) t → tag (Holds a) P t := by
    apply sound (fun _ h=>h.2) data
    · intro c hc l _ h;obtain ⟨x,hx,v⟩:=model _ hc
      by_cases e:x=l
      · simpa only [←e] using v
      · exact (incompatible v (h x hx e)).elim
    · intro j p hp u v;by_cases e:j=i
      · subst j;exact (co _ (cl _ _ ⟨p,hp,Or.inl ⟨rfl,rfl⟩⟩ u) v).elim
      · exact off j e
    · intro j p hp e v;obtain rfl:=on j e;exact cl _ _ ⟨p,hp,Or.inr ⟨rfl,rfl⟩⟩ v
    · intro j p hp e v;obtain rfl:=on j e;exact cl _ _ ⟨p,hp,Or.inl ⟨rfl,rfl⟩⟩ v
  have gp : ¬ GateConflict S (Holds a) := by
    rintro (⟨_,h,k⟩|⟨c,h,k⟩)
    · exact incompatible h k
    · obtain ⟨l,hl,v⟩:= model _ h;exact incompatible v (k l hl)
  exact noConflict mp gp co (strong a b)
private theorem fromStrongTest {g d m} {S : Address g d m} {G D} (strong : Strong S G D) : GateTest S G D := by
  classical
  intro a b;dsimp only
  by_contra no
  let P:=GateOnly S (Seeds G a) (Seeds D b)
  have off (i) : ¬P (S.leaf i,true) := fun v => no (Or.inr ⟨i,v⟩)
  have mp : ∀ {t}, Full S (Seeds G a) (Seeds D b) t → tag P (Seeds D b) t := by
    apply sound (fun _ h=>GateOnly.gate h) (fun _ h=>h)
    · exact fun _ h _ v f=>GateOnly.unit h v f
    · exact fun _ _ h u v=>GateOnly.off h u v
    · exact fun i _ _ u _=>(off i u).elim
    · exact fun i _ _ u _=>(off i u).elim
  exact noConflict mp (fun h=>no (Or.inl h)) (fun _ h k=>incompatible h.2 k.2) (strong a b)
private theorem liftGate {g d m} {S : Address g d m} {sg sd l} (e : GateOnly S sg sd l) : Full S sg sd (.inl l) := by
  induction e with
  | gate h=> exact .gate h
  | off h u v=>exact .off h (.data u) (.data v)
  | unit h v _ ih=>exact .unit h v ih
private theorem complete {g d m} {S : Address g d m} {G D} (hit : Hits S D) (test : GateTest S G D) : Strong S G D := by
  intro a b
  rcases test a b with (⟨l,h,k⟩|⟨c,h,k⟩)|⟨i,active⟩
  · exact Or.inl (Or.inl ⟨l,liftGate h,liftGate k⟩)
  · exact Or.inl (Or.inr ⟨c,h,fun l hl=>liftGate (k l hl)⟩)
  · obtain ⟨x,hx,h1,h2⟩:=hit i
    let Q := fun l=>Full S (Seeds G a) (Seeds D b) (.inr l)
    have cl : Closed (S.block i) Q := by
      rintro _ _ ⟨p,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ h
      · exact .right hp (liftGate active) h
      · exact .left hp (liftGate active) h
    have seed : Q (x,b x) := .data ⟨hx,rfl⟩
    cases e:b x with
    | false => rw [e] at seed;exact Or.inr ⟨(x,false),seed,across cl h1 seed⟩
    | true => rw [e] at seed;exact Or.inr ⟨(x,true),seed,across cl h2 seed⟩
end P06GuardProof

theorem solution {g d m : Nat} (S : GuardedUPBackdoors.Address g d m)
    (hiso : GuardedUPBackdoors.Isolates S) (_hunsat : GuardedUPBackdoors.UnsatBlocks S)
    (G : Finset (Fin g)) (D : Finset (Fin d)) :
    GuardedUPBackdoors.Strong S G D ↔ GuardedUPBackdoors.Hits S D ∧ GuardedUPBackdoors.GateTest S G D :=
  ⟨fun h => ⟨P06GuardProof.fromStrongHits hiso h,P06GuardProof.fromStrongTest h⟩,
   fun h => P06GuardProof.complete h.1 h.2⟩
