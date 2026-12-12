-- Prove2me | solution 1 for EulerianLE.Supplement.theorem_18
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T15:11:47.996336+00:00
-- url     : https://prove2.me/submissions/c0cd8318-ca82-4340-917e-b299bbcb9046

import Mathlib
import Definitions.hex_39.hex_2d.Def_EulerianLE_Supplement_IsLEAlgorithm
import Definitions.hex_01.hex_35.Def_EulerianLE_LReach

namespace EulerianLE
namespace PulseAccounting

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem firedLength {deg : Nat} {q : Fin deg → Nat} {gs : List (Guard deg)}
    {k n g i} (h : fireFrom q gs k = some (n,g,i)) : max g.need 1 ≤ q i := by
  induction gs generalizing k with
  | nil => simp [fireFrom] at h
  | cons a gs ih =>
    cases hs : a.select q with
    | none => exact ih (by simpa [fireFrom, hs] using h)
    | some j =>
      simp [fireFrom, hs] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have hp := List.find?_some hs
      simp at hp
      exact max_le hp.2.1 hp.2.2

private def Ledger (c : Config G P) : Prop := ∀ p : G.Port,
  c.consumed p + (c.queue p).length + (c.transit p).length = c.sent (G.link p)

private theorem stepLedger (e : Event G) (h : c.step tag e = some z) (bal : Ledger c) : Ledger z := by
  cases e with
  | wake v =>
    unfold Config.step at h; repeat' split at h
    all_goals first | contradiction | (cases h; exact bal)
  | deliver p =>
    cases ht : c.transit p with
    | nil => simp [Config.step, ht] at h
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step, ht, quiet] at h; subst z
        intro q; by_cases eq : q = p
        · subst q; have hb := bal p; simp [ht] at hb
          simp [Function.update]; omega
        · simpa [Function.update, eq] using bal q
      · simp [Config.step, ht, quiet] at h
  | op v =>
    cases hs : c.status v with
    | asleep | completed => simp [Config.step, hs] at h
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step, hs, hi] at h; subst z
        intro p
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p
          have hb := bal (G.link ⟨v,i⟩)
          rw [G.link_involutive] at hb
          simp only [G.link_involutive ⟨v,i⟩, Function.update_self, List.length_append, List.length_singleton]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simpa [Function.update, hp, hq] using bal p
      | tau | complete => simp [Config.step, hs, hi] at h; subst z; exact bal
      | test gs fl sc =>
        cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z; exact bal
        | some triple =>
          obtain ⟨n,g,i⟩ := triple
          cases hg : g.take with
          | false => simp [Config.step, hs, hi, hf, hg] at h; subst z; exact bal
          | true =>
            simp [Config.step, hs, hi, hf, hg] at h; subst z
            intro q; by_cases eq : q = ⟨v,i⟩
            · subst q
              have hk := firedLength hf
              simp only [Config.lens] at hk
              have hb := bal ⟨v,i⟩
              simp [Function.update]; omega
            · simpa [Function.update, eq] using bal q

/-- The exact per-port conservation identity, at arbitrary times and under
arbitrary tags. No fairness, termination or graph simplicity is needed. -/
theorem ledger (ρ : Run P tag) (t : Nat) (p : G.Port) :
    (ρ.cfg t).consumed p + ((ρ.cfg t).queue p).length + ((ρ.cfg t).transit p).length =
      (ρ.cfg t).sent (G.link p) := by
  suffices Ledger (ρ.cfg t) from this p
  induction t with
  | zero => rw [ρ.start]; simp [Ledger, Config.init]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact stepLedger e h ih

end PulseAccounting
end EulerianLE

namespace EulerianLE
namespace SchedulerGate

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

private def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem opPossible (v : G.V) :
    (c.step tag (.op v)).isSome = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, Config.enabled, hs]
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete => simp [Config.step, Config.enabled, hs, hi]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none => cases fl <;> simp [Config.step, Config.enabled, hs, hi, hf]
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, Config.enabled, hs, hi, hf, ht]

private theorem enabled_congr (u : G.V) (hs : z.status u = c.status u)
    (hq : ∀ i, z.queue ⟨u,i⟩ = c.queue ⟨u,i⟩) : z.enabled u = c.enabled u := by
  have hl : z.lens u = c.lens u := funext fun i => congrArg List.length (hq i)
  simp only [Config.enabled, hs, hl]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

/-- Sending changes remote transit, not the receiving node's enabledness. Only
wake and delivery may break quiet, and each can enable at most its own site. -/
private theorem unchanged (e : Event G) (h : c.step tag e = some z) (u : G.V)
    (hn : u ≠ site e) : z.enabled u = c.enabled u := by
  cases e <;> simp only [site] at hn <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (
    cases h
    apply enabled_congr
    · first | rfl | exact Function.update_of_ne hn _ _
    · intro i
      first | rfl | exact Function.update_of_ne (port_ne hn i) _ _)

private theorem wake_quiet (v : G.V) (h : c.step tag (.wake v) = some z) : c.Quiet := by
  by_contra nq
  cases hs : c.status v <;> simp [Config.step, hs, nq] at h

private theorem deliver_quiet (p : G.Port) (h : c.step tag (.deliver p) = some z) : c.Quiet := by
  by_contra nq
  cases ht : c.transit p <;> simp [Config.step, ht, nq] at h

private def Exclusive (c : Config G P) := ∀ u v, c.enabled u = true → c.enabled v = true → u = v

private theorem active_before (e : Event G) (step : c.step tag e = some z) (one : Exclusive c)
    (u : G.V) (hu : c.enabled u = true) : e = .op u := by
  cases e with
  | wake v => simp [wake_quiet v step u] at hu
  | deliver p => simp [deliver_quiet p step u] at hu
  | op v =>
    have hv : c.enabled v = true := by rw [← opPossible (tag := tag), step]; rfl
    rw [one v u hv hu]

private theorem exclusive_step (e : Event G) (h : c.step tag e = some z) (one : Exclusive c) :
    Exclusive z := by
  have onlySite (u : G.V) (hu : z.enabled u = true) : u = site e := by
    by_contra ne
    rw [unchanged e h u ne] at hu
    have eq := active_before e h one u hu
    exact ne (by rw [eq]; rfl)
  exact fun u v hu hv => (onlySite u hu).trans (onlySite v hv).symm

/-- At every time of every mission run, fair or not, at most one node can act. -/
theorem uniqueEnabled (ρ : Run P tag) (t : Nat) :
    ∀ u v, (ρ.cfg t).enabled u = true → (ρ.cfg t).enabled v = true → u = v := by
  change Exclusive (ρ.cfg t)
  induction t with
  | zero => rw [ρ.start]; simp [Exclusive, Config.init, Config.enabled]
  | succ t ih =>
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ih
    | some e => rw [he] at h; exact exclusive_step e h ih

/-- In particular, an A operation that is enabled in the composed run cannot be
starved by B activity. This follows from legality, without instruction fairness. -/
theorem nextOp (ρ : Run P tag) (t : Nat) (v : G.V) (hv : (ρ.cfg t).enabled v = true) :
    ρ.ev t = some (.op v) := by
  have h := ρ.next t
  cases he : ρ.ev t with
  | none =>
    rw [he] at h
    rw [← opPossible (tag := tag), h.2 (.op v)] at hv
    contradiction
  | some e =>
    rw [he] at h
    rw [active_before e h (uniqueEnabled ρ t) v hv]

end SchedulerGate
end EulerianLE

namespace EulerianLE
namespace LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

/-- Status, queue lengths and physical counters use the global configuration.
Only the high-water mark of observed positions needs an additional witness. -/
def view (c : Config G P) (v : G.V) (obs : Fin (G.deg v) → Nat) : LConfig (P v) :=
  ⟨c.status v, c.lens v, fun i => c.sent ⟨v,i⟩, fun i => c.consumed ⟨v,i⟩, obs⟩

private theorem lensFun (c : Config G P) (v : G.V) :
    c.lens v = fun i => (c.queue ⟨v,i⟩).length := rfl

private theorem viewEnabled (c : Config G P) (v : G.V) (obs) :
    (view c v obs).enabled = c.enabled v := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.enabled, LConfig.enabled, view, hs]
  | running s => cases hi : (P v).step s <;> simp [Config.enabled, LConfig.enabled, view, hs, hi]

private theorem updateAt {α : Type} (f : G.Port → α) (v : G.V) (i : Fin (G.deg v)) (x : α) :
    (fun j => Function.update f ⟨v,i⟩ x ⟨v,j⟩) = Function.update (fun j => f ⟨v,j⟩) i x := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem lensAt (f : G.Port → List Phase) (v : G.V) (i : Fin (G.deg v)) (q : List Phase) :
    (fun j => (Function.update f ⟨v,i⟩ q ⟨v,j⟩).length) =
      Function.update (fun j => (f ⟨v,j⟩).length) i q.length := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem port_ne {u : G.V} {p : G.Port} (h : u ≠ p.1) (i : Fin (G.deg u)) :
    (⟨u,i⟩ : G.Port) ≠ p := fun eq => h (congrArg Sigma.fst eq)

def site : Event G → G.V
  | .wake v | .op v => v
  | .deliver p => p.1

theorem away (e : Event G) (h : c.step tag e = some z) (v : G.V)
    (hne : v ≠ site e) (obs) : view z v obs = view c v obs := by
  have neq (p : G.Port) (hp : v ≠ p.1) (i : Fin (G.deg v)) := port_ne hp i
  cases e <;> simp only [site] at hne <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; simp +contextual [view, lensFun, hne, neq])

end LocalHistory
end EulerianLE

namespace EulerianLE
namespace QuietExit

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tag : Tag P}
variable {c z : Config G P}

private theorem doneStep (e : Event G) (step : c.step tag e = some z) (v : G.V) {o : Out v}
    (done : c.status v = .completed o) : z.status v = .completed o ∧
      ∀ i, z.consumed ⟨v,i⟩ = c.consumed ⟨v,i⟩ := by
  by_cases hv : v = LocalHistory.site e
  · subst v; cases e with
    | op v => change c.status v = .completed o at done; simp [Config.step, done] at step
    | wake v => change c.status v = .completed o at done; simp [Config.step, done] at step
    | deliver p =>
      simp only [Config.step] at step; repeat' split at step
      all_goals first | contradiction | (cases step; exact ⟨done,fun _ => rfl⟩)
  · have h := LocalHistory.away e step v hv fun _ => 0
    exact ⟨(congrArg LConfig.status h).trans done, fun i => congrFun (congrArg LConfig.consumed h) i⟩

theorem frozen (ρ : Run P tag) {t u : ℕ} (htu : t ≤ u) {v : G.V} {o : Out v}
    (done : (ρ.cfg t).status v = .completed o) : (ρ.cfg u).status v = .completed o ∧
      ∀ i, (ρ.cfg u).consumed ⟨v,i⟩ = (ρ.cfg t).consumed ⟨v,i⟩ := by
  induction u, htu using Nat.le_induction with
  | base => exact ⟨done, fun _ => rfl⟩
  | succ u _ ih =>
    have h := ρ.next u; cases he : ρ.ev u with
    | none => rw [he] at h; rwa [h.1]
    | some e => rw [he] at h; obtain ⟨hd,f⟩ := doneStep e h v ih.1; exact ⟨hd,fun i => (f i).trans (ih.2 i)⟩

end QuietExit
end EulerianLE

namespace EulerianLE.BufferEffect
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)}

/-- Forget control-state changes and counters, but keep ordered pulse labels. -/
structure Buffers (G : Network) where
  flight : G.Port → List Phase
  queue : G.Port → List Phase

def buffers (c : Config G P) : Buffers G := ⟨c.transit,c.queue⟩

inductive Effect (G : Network)
  | hold
  | send (dst : G.Port) (label : Phase)
  | deliver (p : G.Port)
  | consume (p : G.Port)

def applyEffect (buf : Buffers G) : Effect G → Buffers G
  | .hold => buf
  | .send p a => {buf with flight := Function.update buf.flight p (buf.flight p ++ [a])}
  | .consume p => {buf with queue := Function.update buf.queue p (buf.queue p).tail}
  | .deliver p => match buf.flight p with
    | [] => buf
    | a :: tl => ⟨Function.update buf.flight p tl, Function.update buf.queue p (buf.queue p ++ [a])⟩

def effect (tag : Tag P) (c : Config G P) : Option (Event G) → Effect G
  | some (.deliver p) => .deliver p
  | some (.op v) => match c.status v with
    | .running s => match (P v).step s with
      | .send i _ => .send (G.link ⟨v,i⟩) (tag v s)
      | .test gs _ _ => match fireFrom (c.lens v) gs 0 with
        | some (_,g,i) => if g.take then .consume ⟨v,i⟩ else .hold
        | none => .hold
      | _ => .hold
    | _ => .hold
  | _ => .hold

theorem step {tag : Tag P} {c z : Config G P} {e} (leg : c.step tag e = some z) :
    buffers z = applyEffect (buffers c) (effect tag c (some e)) := by
  cases e with
  | wake v => cases hs : c.status v <;> simp [Config.step,hs] at leg
              obtain ⟨_,rfl⟩ := leg; rfl
  | deliver p => cases h : c.transit p with
    | nil => simp [Config.step,h] at leg
    | cons a tl => simp [Config.step,h] at leg; obtain ⟨_,rfl⟩ := leg; simp [buffers,applyEffect,effect,h]
  | op v => cases hs : c.status v with
    | asleep | completed => simp [Config.step,hs] at leg
    | running s => cases hi : (P v).step s with
      | send | tau | complete => simp [Config.step,hs,hi] at leg; subst z; simp [buffers,applyEffect,effect,hs,hi]
      | test gs fl sc => cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl <;> simp [Config.step,hs,hi,hf] at leg; subst z; simp [buffers,applyEffect,effect,hs,hi,hf]
        | some a => obtain ⟨n,g,i⟩ := a; cases ht : g.take <;> simp [Config.step,hs,hi,hf,ht] at leg <;> subst z <;> simp [buffers,applyEffect,effect,hs,hi,hf,ht]

theorem next {tag : Tag P} (ρ : Run P tag) (t : ℕ) : buffers (ρ.cfg (t+1)) = applyEffect (buffers (ρ.cfg t)) (effect tag (ρ.cfg t) (ρ.ev t)) := by
  have h := ρ.next t; cases ev : ρ.ev t with
  | none => rw [ev] at h; rw [h.1]; rfl
  | some e => rw [ev] at h; exact step h

end EulerianLE.BufferEffect

namespace EulerianLE.PairProjection
open LocalHistory

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable {tag : Tag P} {c z : Config G P}

theorem operation (v : G.V) (h : c.step tag (.op v) = some z) (obs) :
    ∃ a, (view c v obs).opStep = some (view z v a) := by
  cases hs : c.status v with
  | asleep | completed => simp [Config.step, hs] at h
  | running s =>
    cases hi : (P v).step s with
    | send | tau | complete =>
      simp [Config.step, hs, hi] at h; subst z
      refine ⟨obs, ?_⟩
      simp [LConfig.opStep, view, hs, hi, lensFun, updateAt]
    | test gs fl sc =>
      cases hf : fireFrom (c.lens v) gs 0 with
      | none =>
        cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z
        refine ⟨obs, ?_⟩
        simp [LConfig.opStep, view, hs, hi, hf, lensFun] at *
      | some triple =>
        obtain ⟨n,g,i⟩ := triple
        cases ht : g.take <;> simp [Config.step, hs, hi, hf, ht] at h <;> subst z
        all_goals
          refine ⟨Function.update obs i (max (obs i) (c.consumed ⟨v,i⟩ + max g.need 1)), ?_⟩
          simp [LConfig.opStep, view, hs, hi, hf, ht, lensFun, lensAt, updateAt] at *

end EulerianLE.PairProjection

namespace EulerianLE.TrailWire

variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

open scoped Classical

private theorem transitStep {c z : Config G P} {e} (hs : c.step tag e = some z) (p : G.Port) :
    (z.transit p).length + c.sent (G.link p) + (if e = .deliver p then 1 else 0) =
      (c.transit p).length + z.sent (G.link p) ∧
    (e = .deliver p → c.transit p ≠ []) := by
  classical
  cases e with
  | wake v =>
    simp only [Config.step] at hs; repeat' split at hs
    all_goals first | contradiction | (cases hs; simp)
  | deliver q =>
    cases ht : c.transit q with
    | nil => simp [Config.step,ht] at hs
    | cons a tl =>
      by_cases quiet : c.Quiet
      · simp [Config.step,ht,quiet] at hs; subst z
        by_cases eq : p = q
        · subst q; simp [ht]; omega
        · simp [Function.update,eq,Ne.symm eq]
      · simp [Config.step,ht,quiet] at hs
  | op v =>
    cases st : c.status v with
    | asleep | completed => simp [Config.step,st] at hs
    | running s =>
      cases hi : (P v).step s with
      | send i n =>
        simp [Config.step,st,hi] at hs; subst z
        by_cases hp : p = G.link ⟨v,i⟩
        · subst p; simp [G.link_involutive ⟨v,i⟩]; omega
        · have hq : G.link p ≠ ⟨v,i⟩ := by
            intro he; exact hp ((G.link_involutive p).symm.trans (congrArg G.link he))
          simp [Function.update,hp,hq]
      | tau | complete | test =>
        simp only [Config.step,st,hi] at hs; repeat' split at hs
        all_goals first | contradiction | (cases hs; simp)

theorem wire (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p + ((ρ.cfg t).transit p).length = (ρ.cfg t).sent (G.link p) := by
  simpa [Config.delivered, Nat.add_comm ((ρ.cfg t).queue p).length] using PulseAccounting.ledger ρ t p

theorem lag (ρ : Run P tag) (p : G.Port) (t : ℕ) :
    (ρ.cfg t).delivered p ≤ (ρ.cfg (t+1)).delivered p ∧
    (ρ.cfg (t+1)).delivered p ≤ (ρ.cfg t).sent (G.link p) ∧
    (ρ.ev t = some (.deliver p) → (ρ.cfg t).delivered p < (ρ.cfg (t+1)).delivered p) := by
  have a := wire ρ p t
  have b := wire ρ p (t+1)
  have h := ρ.next t
  cases he : ρ.ev t with
  | none => rw [he] at h; rw [h.1]; simp; omega
  | some e =>
    rw [he] at h
    obtain ⟨eq,ne⟩ := transitStep h p
    by_cases hd : e = .deliver p
    · have : 0 < ((ρ.cfg t).transit p).length := List.length_pos_iff.mpr (ne hd)
      rw [if_pos hd] at eq; omega
    · rw [if_neg hd] at eq; simp only [Option.some.injEq,hd,false_implies,and_true]; omega

theorem mono (ρ : Run P tag) (p : G.Port) : Monotone fun t => (ρ.cfg t).delivered p :=
  monotone_nat_of_le_succ fun t => (lag ρ p t).1

end EulerianLE.TrailWire

namespace EulerianLE.Stretch
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

/-- At a missing or illegal request, choose any legal move. This also gives
an extension when a projected history has no more prescribed events. -/
private def Next (tag : Tag P) (c : Config G P) (e : Option (Event G)) (z : Config G P) : Prop :=
  match e with
  | none => z = c ∧ ∀ a, c.step tag a = none
  | some a => c.step tag a = some z

private theorem pick (tag : Tag P) (c : Config G P) (wish : Option (Event G)) :
    ∃ u : Option (Event G) × Config G P, Next tag c u.1 u.2 ∧
      ∀ e z, wish = some e → c.step tag e = some z → u = (some e,z) := by
  classical
  by_cases legal : ∃ e z, wish = some e ∧ c.step tag e = some z
  · obtain ⟨e,z,rfl,hz⟩ := legal
    exact ⟨(some e,z),hz,by intro a b eq hit; cases eq; rw [hz] at hit; cases hit; rfl⟩
  have empty : ∀ e z, wish = some e → c.step tag e = some z → False := fun e z h k => legal ⟨e,z,h,k⟩
  by_cases ex : ∃ e z, c.step tag e = some z
  · obtain ⟨e,z,hz⟩ := ex; exact ⟨(some e,z),hz,fun a b h k => (empty a b h k).elim⟩
  · refine ⟨(none,c),⟨rfl,?_⟩,fun a b h k => (empty a b h k).elim⟩
    intro e; cases h : c.step tag e with
    | none => rfl
    | some z => exact (ex ⟨e,z,h⟩).elim

theorem drive (tag : Tag P) (wish : ℕ → Option (Event G)) : ∃ σ : Run P tag,
    ∀ t e z, wish t = some e → (σ.cfg t).step tag e = some z → σ.ev t = some e ∧ σ.cfg (t+1) = z := by
  choose f hf using pick tag
  let c : ℕ → Config G P := Nat.rec (Config.init _) fun n a => (f a (wish n)).2
  let ev (n) := (f (c n) (wish n)).1
  have next (n) : Next tag (c n) (ev n) (c (n+1)) := (hf _ _).1
  let σ : Run P tag := ⟨c,ev,rfl,by intro n; have h := next n; cases e : ev n <;> simpa only [Next,e] using h⟩
  refine ⟨σ,?_⟩; intro t e z request legal
  have eq := (hf (c t) (wish t)).2 e z request legal
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end EulerianLE.Stretch

namespace EulerianLE.FiniteScheduler
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}
variable (tag : Tag P)

private abbrev Move (c : Config G P) := {p : Event G × Config G P // c.step tag p.1 = some p.2}
private noncomputable def chooseMove (c : Config G P) : Option (Move tag c) := by
  classical
  exact if h : Nonempty (Move tag c) then some (Classical.choice h) else none
private noncomputable def states : ℕ → Config G P
  | 0 => Config.init _
  | n+1 => ((chooseMove tag (states n)).map fun e => e.val.2).getD (states n)

/-- The scheduler always takes a legal event if one exists. This construction
alone makes no claim of fairness on machines with infinite executions. -/
noncomputable def maximal : Run P tag where
  cfg := states tag
  ev n := (chooseMove tag (states tag n)).map fun e => e.val.1
  start := rfl
  next n := by
    cases h : chooseMove tag (states tag n) with
    | none => refine ⟨by simp [states,h],?_⟩; intro e
              cases hs : (states tag n).step tag e with
              | none => rfl
              | some z => have ex : Nonempty (Move tag (states tag n)) := ⟨⟨(e,z),hs⟩⟩
                          simp [chooseMove,ex] at h
    | some p => simpa [states,h] using p.property

variable {tag} (ρ : Run P tag)

private theorem idleFacts {c : Config G P} (idle : ∀ e, c.step tag e = none) :
    (∀ v, c.status v ≠ .asleep) ∧ ∀ p, c.transit p = [] := by
  have quiet : c.Quiet := by
    intro v; have op := SchedulerGate.opPossible (tag := tag) (c := c) v
    simpa [idle] using op.symm
  constructor
  · intro v hs; have h := idle (.wake v); simp [Config.step,hs,quiet] at h
  · intro p; have h := idle (.deliver p); cases ht : c.transit p <;> simp_all [Config.step]

open BufferEffect in
private theorem persists {t p} (pending : (ρ.cfg t).transit p ≠ []) (other : ρ.ev t ≠ some (.deliver p)) : (ρ.cfg (t+1)).transit p ≠ [] := by
  have h := congrArg (fun b : Buffers G => b.flight p) (BufferEffect.next ρ t)
  change (ρ.cfg (t+1)).transit p = _ at h; rw [h]; cases he : ρ.ev t with
  | none => exact pending
  | some e => cases e with
    | wake => exact pending
    | deliver q => have ne : p ≠ q := by rintro rfl; exact other he
                   cases ht : (ρ.cfg t).transit q <;> simpa [effect,applyEffect,buffers,ht,Function.update_of_ne ne] using pending
    | op v => unfold effect; repeat' split
              all_goals first | exact pending | (simp only [applyEffect,buffers,Function.update_apply]; split <;> simp_all)

end EulerianLE.FiniteScheduler

namespace EulerianLE.Supplement.Cross
open Relation
variable {G : Network}

abbrev Port (G : Network) := Σ v : Bool × G.V, Fin (G.deg v.2)

def up (b : Bool) (q : G.Port) : Port G := ⟨(b,q.1),q.2⟩
def down (q : Port G) : G.Port := ⟨q.1.2,q.2⟩

def On (p q : G.Port) := q = p ∨ q = G.link p
instance (p q : G.Port) : Decidable (On p q) := by unfold On; infer_instance

def sheet (p q : G.Port) (b : Bool) := if On p q then !b else b

theorem sheet_link (p q : G.Port) (b) : sheet p (G.link q) b = sheet p q b := by
  have h : On p (G.link q) ↔ On p q := by
    unfold On; rw [G.link_involutive.injective.eq_iff,or_comm]
    have eq : G.link q = p ↔ q = G.link p := by
      constructor
      · intro e; rw [←e,G.link_involutive]
      · intro e; rw [e,G.link_involutive]
    rw [eq]
  simp only [sheet,h]

theorem flip (p q : G.Port) (b) : sheet p q (!b) = !(sheet p q b) := by unfold sheet; split <;> rfl

theorem undo (p q : G.Port) (b) : sheet p q (sheet p q b) = b := by unfold sheet; split <;> simp

def cross (p : G.Port) : Network where
  V := Bool × G.V
  deg v := G.deg v.2
  link q := up (sheet p (down q) q.1.1) (G.link (down q))
  link_involutive q := by
    obtain ⟨⟨b,v⟩,i⟩ := q
    change up (sheet p (G.link ⟨v,i⟩) (sheet p ⟨v,i⟩ b)) (G.link (G.link ⟨v,i⟩)) = _
    rw [sheet_link,undo,G.link_involutive]; rfl
  link_ne q := by
    intro h; exact G.link_ne (down q) (congrArg down h)

variable (p : G.Port)

theorem link (q : G.Port) (b) : (cross p).link (up b q) = up (sheet p q b) (G.link q) := rfl

theorem simple (g : IsSimpleNet G) : IsSimpleNet (cross p) := by
  constructor
  · intro q e; exact g.1 (down q) (congrArg Prod.snd e)
  · intro q r same eq
    have d := g.2 (down q) (down r) (congrArg Prod.snd same) (congrArg Prod.snd eq)
    change up q.1.1 (down q) = up r.1.1 (down r)
    rw [d,same]

private theorem within (g : IsTwoEdgeConnected G) (b : Bool) (x y : G.V) :
    ReflTransGen (cross p).Adjacent (b,x) (b,y) := by
  induction g.2.2 p x y with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨q,h1,h2,rfl,rfl⟩ := edge
    exact .tail ih ⟨up b q,rfl,by rw [link]; simp [up,sheet,On,h1,h2]; rfl⟩

theorem connected (g : IsTwoEdgeConnected G) (x y : (cross p).V) : ReflTransGen (cross p).Adjacent x y := by
  obtain ⟨i,u⟩ := x; obtain ⟨j,v⟩ := y
  by_cases eq : i = j
  · subst j; exact within p g i u v
  have diff : sheet p p i = j := by cases i <;> cases j <;> first | contradiction | simp [sheet,On]
  refine ((within p g i u p.1).tail (c := (j,(G.link p).1)) ?_).trans (within p g j _ v)
  exact ⟨up i p,rfl,by rw [link,diff]; rfl⟩

private theorem avoidEdge {d q : G.Port} (a b : Bool) (h1 : q ≠ d) (h2 : q ≠ G.link d) :
    AdjacentAvoiding (cross p) (up a d) (b,q.1) (sheet p q b,(G.link q).1) := by
  refine ⟨up b q,fun h => h1 (congrArg down h),fun h => h2 (congrArg down h),rfl,rfl⟩

/-- Lift the same detour from both sheets. Its two endpoints are complementary. -/
private theorem detours (d : G.Port) (a b : Bool) {u v} (h : ReflTransGen (AdjacentAvoiding G d) u v) :
    ∃ j : Bool, ReflTransGen (AdjacentAvoiding (cross p) (up a d)) (b,u) (j,v) ∧
      ReflTransGen (AdjacentAvoiding (cross p) (up a d)) (!b,u) (!j,v) := by
  induction h with
  | refl => exact ⟨b,.refl,.refl⟩
  | tail _ step ih =>
    obtain ⟨i,l,r⟩ := ih; obtain ⟨q,h1,h2,rfl,rfl⟩ := step
    exact ⟨sheet p q i,l.tail (avoidEdge p a i h1 h2),by rw [←flip]; exact r.tail (avoidEdge p a (!i) h1 h2)⟩

private theorem around (g : IsTwoEdgeConnected G) (q : (cross p).Port) :
    ReflTransGen (AdjacentAvoiding (cross p) q) q.1 ((cross p).link q).1 := by
  let d := down q; let b := q.1.1
  change ReflTransGen (AdjacentAvoiding (cross p) (up b d)) (b,d.1) (sheet p d b,(G.link d).1)
  obtain ⟨j,left,right⟩ := detours p d b b (g.2.2 d d.1 (G.link d).1)
  by_cases eq : j = sheet p d b
  · rwa [←eq]
  have other : (!j) = sheet p d b := by
    generalize sheet p d b = k at eq ⊢; cases j <;> cases k <;> first | rfl | contradiction
  have swap : j = sheet p d (!b) := by rw [flip,←other]; simp
  have ne : up (!b) d ≠ up b d := by
    intro bad; have e : (!b) = b := congrArg (fun x : Port G => x.1.1) bad; simp at e
  have back : AdjacentAvoiding (cross p) (up b d) (j,(G.link d).1) (!b,d.1) := by
    refine ⟨(cross p).link (up (!b) d),?_,fun bad => ne ((cross p).link_involutive.injective bad),?_,?_⟩
    · intro e; exact G.link_ne d (congrArg down e)
    · rw [link,swap]; rfl
    · exact congrArg Sigma.fst ((cross p).link_involutive (up (!b) d))
  rw [←other]; exact (left.tail back).trans right

private theorem reverse {H : Network} {q : H.Port} {u v} (h : ReflTransGen (AdjacentAvoiding H q) u v) :
    ReflTransGen (AdjacentAvoiding H q) v u := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨r,h1,h2,rfl,rfl⟩ := edge
    apply ih.head; refine ⟨H.link r,?_,fun e => h1 (H.link_involutive.injective e),rfl,by rw [H.link_involutive]⟩
    intro e; apply h2; rw [←e,H.link_involutive]

theorem robust (g : IsTwoEdgeConnected G) : IsTwoEdgeConnected (cross p) := by
  refine ⟨⟨(false,p.1)⟩,connected p g,?_⟩
  intro q u v; induction connected p g u v with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨r,rfl,rfl⟩ := edge
    by_cases eq : r = q
    · subst r; exact ih.trans (around p g q)
    by_cases opp : r = (cross p).link q
    · subst r; rw [(cross p).link_involutive]; exact ih.trans (reverse (around p g q))
    exact ih.tail ⟨r,eq,opp,rfl,rfl⟩

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross
open scoped Classical
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

def side (p : G.Port) (b : Bool) : G.Port := if b then G.link p else p

def mark (p : G.Port) : Option (Event G) → Option Bool
  | some (.deliver q) => if q = p then some false else if q = G.link p then some true else none
  | _ => none

theorem marked (p : G.Port) (e : Option (Event G)) (b : Bool) : mark p e = some b ↔ e = some (.deliver (side p b)) := by
  cases e with
  | none => simp [mark]
  | some e => cases e with
    | wake | op => simp [mark]
    | deliver q =>
      by_cases eq : q = p
      · subst q; cases b <;> simp [mark,side,Ne.symm (G.link_ne p)]
      · cases b <;> by_cases h : q = G.link p <;> simp [mark,side,eq,h,G.link_ne p]

def word (p : G.Port) (ρ : Run P tag) (t : ℕ) := (List.range t).filterMap fun n => mark p (ρ.ev n)

theorem append (p : G.Port) (ρ : Run P tag) (t : ℕ) :
    word p ρ (t+1) = word p ρ t ++ (mark p (ρ.ev t)).toList := by
  rw [word,word,List.range_succ,List.filterMap_append]; cases e : mark p (ρ.ev t) <;> simp [e]

theorem prefixAt (p : G.Port) (ρ : Run P tag) {t u} (le : t ≤ u) : ∃ l, word p ρ u = word p ρ t ++ l := by
  induction u,le using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ u _ ih => obtain ⟨l,h⟩ := ih; rw [append,h,List.append_assoc]; exact ⟨_,rfl⟩

private theorem bump (ρ : Run P tag) (q : G.Port) (t) :
    (ρ.cfg (t+1)).delivered q = (ρ.cfg t).delivered q + if ρ.ev t = some (.deliver q) then 1 else 0 := by
  have x := TrailWire.wire ρ q t; have y := TrailWire.wire ρ q (t+1)
  have h := ρ.next t; cases e : ρ.ev t with
  | none => rw [e] at h; simp [h.1]
  | some a => rw [e] at h; have eq := (TrailWire.transitStep h q).1; by_cases hd : a = .deliver q <;> simp [hd] at eq ⊢ <;> omega

theorem debit (p : G.Port) (ρ : Run P tag) (b) (t) :
    (word p ρ t).count b = (ρ.cfg t).delivered (side p b) := by
  induction t with
  | zero => rw [ρ.start]; rfl
  | succ t ih =>
    rw [append,List.count_append,ih,bump]; simp only [←marked]
    cases e : mark p (ρ.ev t) with
    | none => simp
    | some i => cases i <;> cases b <;> simp

private theorem both (l : List Bool) : l.length = l.count false + l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

theorem load (p : G.Port) (ρ : Run P tag) (t) :
    (word p ρ t).length ≤ (ρ.cfg t).sent (G.link p) + (ρ.cfg t).sent p := by
  rw [both,debit,debit]
  have a := TrailWire.wire ρ p t; have b := TrailWire.wire ρ (G.link p) t
  rw [G.link_involutive] at b; simp [side]; omega

theorem traffic (ρ : Run P tag) (t) : ∑ p : G.Port, (word p ρ t).length ≤ 2 * ρ.totalSent t := by
  let perm : G.Port ≃ G.Port := ⟨G.link,G.link,G.link_involutive,G.link_involutive⟩
  have eq : (∑ p, (ρ.cfg t).sent (G.link p)) = ρ.totalSent t := perm.sum_comp _
  apply (Finset.sum_le_sum (s := Finset.univ) fun p _ => load p ρ t).trans
  rw [Finset.sum_add_distrib,eq,two_mul]; exact le_rfl

private theorem monotone {a b : List Bool} {x y} (eq : a ++ x = b ++ y) (le : a.length ≤ b.length) (i) :
    a.count i ≤ b.count i := by
  suffices ∃ z, b = a ++ z by obtain ⟨z,rfl⟩ := this; rw [List.count_append]; omega
  have h := congrArg (List.take a.length) eq
  rw [List.take_left,List.take_append_of_le_length le] at h
  exact ⟨b.drop a.length,by exact (congrArg (· ++ b.drop a.length) h).trans (List.take_append_drop _ _) |>.symm⟩

/-- Compare prefixes *after* the next event at each copy. A successful
crossing needs the other side's sends before, not after, its next event. -/
theorem supplied {U : G.V → Type} {Q : ∀ v, NodeProg (G.deg v) (U v)} {other : Tag Q}
    {p q : G.Port} {ρ : Run P tag} {σ : Run Q other} {t u T V : ℕ}
    (same : word p ρ T = word p σ V) (x : t < T) (_y : u ≤ V)
    (le : (word p ρ (t+1)).length ≤ (word p σ (min (u+1) V)).length)
    (ev : ρ.ev t = some (.deliver q)) (onEdge : On p q) :
    (ρ.cfg t).delivered q < (σ.cfg u).sent (G.link q) := by
  obtain ⟨b,eq⟩ : ∃ b, side p b = q := by rcases onEdge with a|a; exact ⟨false,a.symm⟩; exact ⟨true,a.symm⟩
  obtain ⟨l,a⟩ := prefixAt p ρ (show t+1 ≤ T from x)
  obtain ⟨k,c⟩ := prefixAt p σ (min_le_right (u+1) V)
  have count := monotone (a.symm.trans (same.trans c)) le b
  rw [debit,debit,eq] at count
  exact ((TrailWire.lag ρ q t).2.2 ev).trans_le (count.trans ((TrailWire.mono σ q (min_le_left _ _)).trans (TrailWire.lag σ q u).2.1))

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross
open FiniteScheduler
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)}

def Reach (c : Config G P) := ∃ (ρ : Run P (stdTag _)) (t : ℕ), ρ.cfg t = c

theorem start (P : ∀ v, NodeProg (G.deg v) (O v)) : Reach (Config.init P) :=
  ⟨maximal (stdTag _),0,rfl⟩

theorem Reach.step {c z : Config G P} (h : Reach c) {e} (step : c.step (stdTag _) e = some z) : Reach z := by
  obtain ⟨ρ,n,rfl⟩ := h
  obtain ⟨σ,take⟩ := Stretch.drive (stdTag P) (fun k => if k < n then ρ.ev k else some e)
  have eq (k) (le : k ≤ n) : σ.cfg k = ρ.cfg k := by
    induction k with
    | zero => rw [σ.start,ρ.start]
    | succ k ih =>
      have prev := ih (by omega); have a := ρ.next k
      cases he : ρ.ev k with
      | some u => rw [he] at a; exact (take k u _ (by rw [if_pos (show k < n from le),he]) (by rw [prev]; exact a)).2
      | none =>
        rw [he] at a; have b := σ.next k
        cases ev : σ.ev k with
        | none => rw [ev] at b; rw [b.1,prev,a.1]
        | some u => rw [ev,prev] at b; change (ρ.cfg k).step (stdTag _) u = some _ at b; rw [a.2] at b; contradiction
  exact ⟨σ,n+1,(take n e z (by simp) (by rw [eq _ le_rfl]; exact step)).2⟩

theorem Reach.ledger {c : Config G P} (h : Reach c) (p : G.Port) :
    c.delivered p + (c.transit p).length = c.sent (G.link p) := by
  obtain ⟨ρ,t,rfl⟩ := h; exact TrailWire.wire ρ p t

def Done (c : Config G P) := ∀ v, ∃ o, c.status v = .completed o

theorem Done.quiet {c : Config G P} (done : Done c) : c.Quiet := by
  intro v; obtain ⟨o,h⟩ := done v; simp [Config.enabled,h]

private def pending (c : Config G P) := ∑ p, (c.transit p).length

private theorem decrease {c z : Config G P} {e} (done : Done c) (step : c.step (stdTag _) e = some z) :
    pending z < pending c := by
  cases e with
  | wake v | op v => obtain ⟨o,h⟩ := done v; simp [Config.step,h] at step
  | deliver p =>
    cases h : c.transit p with
    | nil => simp [Config.step,h] at step
    | cons a l =>
      simp [Config.step,h,done.quiet] at step; subst z
      apply Finset.sum_lt_sum _ ⟨p,Finset.mem_univ _,by simp [h]⟩
      intro q _; by_cases eq : q = p
      · subst q; simp [h]
      · simp [eq]

theorem finalFair (ρ : Run P (stdTag _)) (n : ℕ) (done : Done (ρ.cfg n)) : IsFair ρ := by
  classical
  have after (u) (le : n ≤ u) : Done (ρ.cfg u) := by
    intro v; obtain ⟨o,h⟩ := done v; exact ⟨o,(QuietExit.frozen ρ le h).1⟩
  constructor
  · intro v; obtain ⟨o,h⟩ := done v; exact ⟨n,by rw [h]; intro e; cases e⟩
  · intro t p hp
    have ex : ∃ k, ∃ u, max n t ≤ u ∧ pending (ρ.cfg u) = k := ⟨_,max n t,le_rfl,rfl⟩
    obtain ⟨u,le,eq⟩ := Nat.find_spec ex
    have leg := ρ.next u
    cases e : ρ.ev u with
    | some a =>
      rw [e] at leg
      have lt := decrease (after u ((le_max_left _ _).trans le)) leg
      exact (Nat.find_min ex (lt.trans_le eq.le) ⟨u+1,by omega,rfl⟩).elim
    | none =>
      rw [e] at leg; by_contra no
      have stays (k : ℕ) (lt : t ≤ k) : (ρ.cfg k).transit p ≠ [] := by
        induction k,lt using Nat.le_induction with
        | base => exact hp
        | succ k le ih => exact persists ρ ih (fun o => no ⟨k,le,o⟩)
      exact stays u ((le_max_right _ _).trans le) ((idleFacts leg.2).2 p)

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross
open LocalHistory
variable {G : Network}

abbrev Programs (G : Network) := ∀ v, NodeProg (G.deg v) Outcome
abbrev Full (p : G.Port) (P : Bool → Programs G) : Programs (cross p) := fun v => P v.1 v.2
abbrev Paths (P : Bool → Programs G) := ∀ b, Run (P b) (stdTag _)

def lift (p : G.Port) (b : Bool) : Event G → Event (cross p)
  | .wake v => .wake (b,v)
  | .op v => .op (b,v)
  | .deliver q => .deliver (up b q)

theorem atSite (p : G.Port) (b : Bool) (e : Event G) : site (lift p b e) = (b,site e) := by cases e <;> rfl

variable {p : G.Port} {P : Bool → Programs G} {b : Bool} {c z : Config (cross p) (Full p P)}
    {a w : Config G (P b)}

def Match (c : Config (cross p) (Full p P)) (b : Bool) (a : Config G (P b)) :=
  ∀ v, view c (b,v) 0 = view a v 0

theorem Match.enabled (h : Match c b a) (v) : c.enabled (b,v) = a.enabled v := by
  rw [←LocalHistory.viewEnabled c (b,v) 0,h v]; exact LocalHistory.viewEnabled a v 0

theorem Match.status (h : Match c b a) (v) : c.status (b,v) = a.status v := congrArg LConfig.status (h v)

theorem Match.sent (h : Match c b a) (q : G.Port) : c.sent (up b q) = a.sent q :=
  congrFun (congrArg LConfig.sent (h q.1)) q.2

theorem Match.delivered (h : Match c b a) (q : G.Port) : c.delivered (up b q) = a.delivered q := by
  have hq := congrFun (congrArg LConfig.queue (h q.1)) q.2
  have hc := congrFun (congrArg LConfig.consumed (h q.1)) q.2
  exact congrArg₂ Nat.add hq hc

private theorem deliveryView {O : G.V → Type} {A : ∀ v, NodeProg (G.deg v) (O v)} {u r : Config G A} {q : G.Port}
    (h : u.step (stdTag _) (.deliver q) = some r) :
    view r q.1 0 = {view u q.1 0 with queue := Function.update (view u q.1 0).queue q.2 ((view u q.1 0).queue q.2+1)} := by
  obtain ⟨v,i⟩ := q
  cases ht : u.transit ⟨v,i⟩ <;> by_cases quiet : u.Quiet <;> simp [Config.step,ht,quiet] at h
  subst r; simp only [view,LocalHistory.lensFun]; congr 1; funext j
  by_cases eq : j = i
  · subst j; simp
  · simp [eq]

private theorem wakeView {O : G.V → Type} {A : ∀ v, NodeProg (G.deg v) (O v)} {u r : Config G A} {v}
    (h : u.step (stdTag _) (.wake v) = some r) : view r v 0 = {view u v 0 with status := .running (A v).init} := by
  cases hs : u.status v <;> by_cases quiet : u.Quiet <;> simp [Config.step,hs,quiet] at h
  subst r; simp [view]; rfl

private theorem pairOp {v : G.V} (h : Match c b a) (s : a.step (stdTag _) (.op v) = some w)
    (f : c.step (stdTag _) (.op (b,v)) = some z) : view z (b,v) 0 = view w v 0 := by
  obtain ⟨x,hx⟩ := PairProjection.operation v s 0
  obtain ⟨y,hy⟩ := PairProjection.operation (G := cross p) (c := c) (b,v) f 0
  rw [h v] at hy
  exact congrArg (fun l : LConfig (P b v) => { l with obs := 0 }) (Option.some.inj (hy.symm.trans hx))

private theorem stay {e} (h : Match c b a) (s : a.step (stdTag _) e = some w)
    (f : c.step (stdTag _) (lift p b e) = some z) : Match z b w := by
  intro v; by_cases eq : v = site e
  · subst v; cases e with
    | wake v =>
      change view z (b,v) 0 = view w v 0
      rw [wakeView (G := cross p) (v := (b,v)) f,wakeView s,h v]; rfl
    | deliver q =>
      change view z (up b q).1 0 = view w q.1 0
      rw [deliveryView (G := cross p) (q := up b q) f,deliveryView s]
      have hv : view c (up b q).1 0 = view a q.1 0 := h q.1
      rw [hv]; rfl
    | op v => exact pairOp h s f
  · have ne : (b,v) ≠ site (lift p b e) := by rw [atSite]; exact fun h => eq (congrArg Prod.snd h)
    rw [away _ f (b,v) ne,away _ s v eq,h v]

variable {ρ : Paths P} {t : Bool → ℕ}

def Aligned (ρ : Paths P) (t : Bool → ℕ) (c : Config (cross p) (Full p P)) := ∀ b, Match c b ((ρ b).cfg (t b))

def Together (p : G.Port) (ρ : Paths P) (t : Bool → ℕ) := ∃ c : Config (cross p) (Full p P), Reach c ∧ Aligned ρ t c

def advance (t : Bool → ℕ) (b : Bool) := Function.update t b (t b+1)

private theorem carry (h : Aligned ρ t c) (e : Event G) (s : ((ρ b).cfg (t b)).step (stdTag _) e = some ((ρ b).cfg (t b+1)))
    (f : c.step (stdTag _) (lift p b e) = some z) : Aligned ρ (advance t b) z := by
  intro i; by_cases eq : i = b
  · subst i; rw [advance,Function.update_self]; exact stay (h b) s f
  · rw [advance,Function.update_of_ne eq]; intro v
    have ne : (i,v) ≠ site (lift p b e) := by rw [atSite]; exact fun h => eq (congrArg Prod.fst h)
    rw [away _ f (i,v) ne,h i v]

theorem Together.go (now : Together p ρ t) (b : Bool)
    (ready : (∀ i, ((ρ i).cfg (t i)).Quiet) ∨
      ∃ v, (ρ b).ev (t b) = some (.op v))
    (supply : ∀ q, (ρ b).ev (t b) = some (.deliver q) → On p q →
      ((ρ b).cfg (t b)).delivered q < ((ρ (!b)).cfg (t (!b))).sent (G.link q)) : Together p ρ (advance t b) := by
  obtain ⟨c,reach,h⟩ := now
  have s := (ρ b).next (t b)
  cases e : (ρ b).ev (t b) with
  | none =>
    rw [e] at s; refine ⟨c,reach,?_⟩; intro i; by_cases eq : i = b
    · subst i; rw [advance,Function.update_self,s.1]; exact h b
    · rw [advance,Function.update_of_ne eq]; exact h i
  | some a =>
    rw [e] at s
    suffices ∃ z, c.step (stdTag _) (lift p b a) = some z by
      obtain ⟨z,hz⟩ := this; exact ⟨z,reach.step hz,carry h a s hz⟩
    have quiet (no : ∀ v, a ≠ .op v) : c.Quiet := by
      rcases ready with all|⟨v,ho⟩
      · rintro ⟨i,v⟩; exact ((h i).enabled v).trans (all i v)
      · exact (no _ (Option.some.inj (e.symm.trans ho))).elim
    cases a with
    | op v =>
      apply Option.isSome_iff_exists.mp
      rw [lift,SchedulerGate.opPossible (c := c) (tag := stdTag _) (b,v),(h b).enabled,←SchedulerGate.opPossible (tag := stdTag _) (c := (ρ b).cfg (t b)) v,s]; rfl
    | wake v =>
      have asleep : ((ρ b).cfg (t b)).status v = .asleep := by
        cases st : ((ρ b).cfg (t b)).status v <;> first | rfl | simp [Config.step,st] at s
      simp [lift,Config.step,(h b).status,asleep,quiet (by simp)]
    | deliver q =>
      have ledger := reach.ledger (up b q); rw [link,(h b).delivered,(h _).sent] at ledger
      have lt : ((ρ b).cfg (t b)).delivered q < ((ρ (sheet p q b)).cfg (t (sheet p q b))).sent (G.link q) := by
        by_cases onQ : On p q
        · rw [show sheet p q b = !b by simp [sheet,onQ]]; exact supply q e onQ
        · rw [show sheet p q b = b by simp [sheet,onQ]]
          exact ((TrailWire.lag (ρ b) q (t b)).2.2 e).trans_le (TrailWire.lag (ρ b) q (t b)).2.1
      cases f : c.transit (up b q) with
      | nil => rw [f,List.length_nil] at ledger; omega
      | cons => simp [lift,Config.step,f,quiet (by simp)]

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross
variable {G : Network} {p : G.Port} {P : Bool → Programs G} {ρ : Paths P} {T : Bool → ℕ}

private theorem progress (same : word p (ρ false) (T false) = word p (ρ true) (T true))
    (done : ∀ b, Done ((ρ b).cfg (T b))) {t : Bool → ℕ} (le : ∀ b, t b ≤ T b)
    (now : Together p ρ t) (todo : ∃ b, t b < T b) : ∃ b, t b < T b ∧ Together p ρ (advance t b) := by
  classical
  by_cases ready : ∀ b, ((ρ b).cfg (t b)).Quiet
  · let len (b : Bool) := (word p (ρ b) (min (t b+1) (T b))).length
    have shared (b) : word p (ρ b) (T b) = word p (ρ (!b)) (T (!b)) := by cases b; exact same; exact same.symm
    have finish (b) (eq : t (!b) = T (!b)) : len b ≤ len (!b) := by
      obtain ⟨l,h⟩ := prefixAt p (ρ b) (min_le_right (t b+1) (T b))
      unfold len; rw [eq,min_eq_right (Nat.le_succ (T (!b))),←shared b,h,List.length_append]; omega
    obtain ⟨b,hb⟩ := todo
    obtain ⟨i,lt,short⟩ : ∃ i, t i < T i ∧ len i ≤ len (!i) := by
      by_cases h : len b ≤ len (!b)
      · exact ⟨b,hb,h⟩
      · have ht := le (!b); have ne : t (!b) ≠ T (!b) := fun e => h (finish b e)
        exact ⟨!b,by omega,by rw [Bool.not_not]; omega⟩
    refine ⟨i,lt,now.go i (.inl ready) ?_⟩
    intro q ev onEdge; unfold len at short; rw [min_eq_left lt] at short
    exact supplied (same := shared i) lt (le _) short ev onEdge
  · unfold Config.Quiet at ready; push Not at ready
    obtain ⟨b,v,h⟩ := ready
    have active := SchedulerGate.nextOp (ρ b) (t b) v (by simpa using h)
    have ne : t b ≠ T b := by intro e; rw [e] at h; exact h ((done b).quiet v)
    refine ⟨b,lt_of_le_of_ne (le b) ne,now.go b (.inr ⟨v,active⟩) ?_⟩
    intro q ev; rw [active] at ev; cases ev

theorem interleave (same : word p (ρ false) (T false) = word p (ρ true) (T true))
    (done : ∀ b, Done ((ρ b).cfg (T b))) : Together p ρ T := by
  classical
  let debt (t : Bool → ℕ) := T false - t false + (T true - t true)
  have ex : ∃ n, ∃ t, (∀ b, t b ≤ T b) ∧ Together p ρ t ∧ debt t = n := by
    refine ⟨_,fun _ => 0,fun _ => Nat.zero_le _,⟨_,start (Full p P),?_⟩,rfl⟩
    intro b v; rw [(ρ b).start]; rfl
  obtain ⟨t,le,now,eq⟩ := Nat.find_spec ex
  by_cases todo : ∃ b, t b < T b
  · obtain ⟨b,lt,move⟩ := progress same done le now todo
    have smaller : debt (advance t b) < Nat.find ex := by
      rw [←eq]; cases b <;> simp [debt,advance] <;> omega
    apply False.elim; apply Nat.find_min ex smaller
    exact ⟨advance t b,fun i => by by_cases e : i = b; subst i; simpa [advance] using lt; simpa [advance,e] using le i,move,rfl⟩
  · have h : t = T := funext fun b => le_antisymm (le b) (le_of_not_gt (fun lt => todo ⟨b,lt⟩))
    exact h ▸ now

theorem incompatible {K : ℕ} {A : ℕ → (d : ℕ) → NodeProg d Outcome} (alg : IsLEAlgorithm K A)
    (simpleG : IsSimpleNet G) (robustG : IsTwoEdgeConnected G) (ids : Bool → G.V → ℕ)
    (inj : Function.Injective (fun v : Bool × G.V => ids v.1 v.2)) (range : ∀ b v, ids b v ∈ Finset.Icc 1 K)
    (ρ : Paths (fun b v => A (ids b v) (G.deg v))) (T : Bool → ℕ) (done : ∀ b, Done ((ρ b).cfg (T b)))
    (leaders : ∀ b, ∃ v, ((ρ b).cfg (T b)).status v = .completed .leader) (p : G.Port) :
    word p (ρ false) (T false) ≠ word p (ρ true) (T true) := by
  intro same; obtain ⟨c,⟨σ,n,rfl⟩,aligned⟩ := interleave (ρ := ρ) (T := T) same done
  have full : Done (σ.cfg n) := by
    rintro ⟨b,v⟩; rw [(aligned b).status v]; exact done b v
  obtain ⟨ℓ,unique⟩ := (alg (cross p) (simple p simpleG) (robust p robustG) (fun v => ids v.1 v.2) inj
    (fun v => range _ _)).2 σ (finalFair σ n full)
  have winner (b : Bool) : ℓ.1 = b := by
    obtain ⟨v,h⟩ := leaders b
    have yes : (σ.cfg n).status (b,v) = .completed .leader := ((aligned b).status v).trans h
    obtain ⟨m,hm⟩ := unique (b,v)
    have eq := (QuietExit.frozen σ (le_max_left n m) yes).1.symm.trans (QuietExit.frozen σ (le_max_right n m) hm).1
    split at eq
    · rename_i h; exact congrArg Prod.fst h.symm
    · cases eq
  have bad := (winner false).symm.trans (winner true); contradiction

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross

private theorem bound {n P K L : ℕ} (pos : 0 < n) (big : (n*(P+1))^2 ≤ K)
    (code : K / n ≤ P * 3^L) : Real.logb 2 (K : ℝ) ≤ 4 * (L : ℝ) := by
  let D := n*(P+1)
  have dp : 0 < D := by unfold D; positivity
  have low : D^2 ≤ K := big
  have hi : K < D * 3^L := by
    calc
      K = n*(K/n) + K%n := (Nat.div_add_mod K n).symm
      _ < n*(K/n) + n := by have := Nat.mod_lt K pos; omega
      _ ≤ n*(P*3^L) + n*3^L := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ code)
        exact Nat.le_mul_of_pos_right n (by positivity)
      _ = D * 3^L := by unfold D; ring
  have dl : D < 3^L := by
    by_contra! h; have := Nat.mul_le_mul_left D h; rw [sq] at low; omega
  have last : K ≤ 2^(4*L) := by
    calc
      K ≤ 3^L * 3^L := hi.le.trans (Nat.mul_le_mul_right _ dl.le)
      _ = (3^2)^L := by rw [pow_right_comm 3 2 L, sq]
      _ ≤ (2^4)^L := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  have kp : 0 < K := lt_of_lt_of_le (by positivity) low
  have log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0 : ℝ) < K by exact_mod_cast kp)
    (show (K : ℝ) ≤ 2^(4*L) by exact_mod_cast last)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at log
  simpa using log

private theorem codes {ι π : Type} [Fintype ι] [Fintype π] (w : ι → π → List Bool)
    (separate : ∀ p, Function.Injective (fun i => w i p)) (f : ι → π) (L : ℕ) (short : ∀ i, (w i (f i)).length ≤ L) :
    Fintype.card ι ≤ Fintype.card π * 3^L := by
  let encode (i : ι) : π × (Fin L → Option Bool) := (f i,fun k => (w i (f i))[k.val]?)
  have inj : Function.Injective encode := by
    intro i j h; have eq : f i = f j := congrArg Prod.fst h
    have same := congrArg Prod.snd h
    apply separate (f i); change w i (f i) = w j (f i); apply List.ext_getElem?; intro k
    by_cases lt : k < L
    · have hit := congrFun same ⟨k,lt⟩
      change (w i (f i))[k]? = (w j (f j))[k]? at hit; rwa [←eq] at hit
    · have left := short i; have right := short j; rw [←eq] at right
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simpa using Fintype.card_le_of_injective encode inj

variable {G : Network}

theorem large {K : ℕ} (pos : Nonempty G.V) (big : (Fintype.card G.V * (Fintype.card G.Port+1))^2 ≤ K)
    (w : Fin (K/Fintype.card G.V) → G.Port → List Bool) (separate : ∀ p, Function.Injective (fun i => w i p))
    (cost : Fin (K/Fintype.card G.V) → ℕ) (total : ∀ i, ∑ p, (w i p).length ≤ 2 * cost i) :
    ∃ i, (1/4 : ℝ) * G.edgeCount * Real.logb 2 K ≤ (cost i : ℝ) := by
  classical
  let n := Fintype.card G.V; let P := Fintype.card G.Port
  have np : 0 < n := Fintype.card_pos_iff.mpr pos
  have nk : n ≤ K := by
    have k : n*(P+1) ≤ (n*(P+1))^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (k.trans big)
  have nonempty : Nonempty (Fin (K/n)) := ⟨⟨0,Nat.div_pos nk np⟩⟩
  by_cases empty : IsEmpty G.Port
  · let _ := empty; obtain ⟨i⟩ := nonempty; exact ⟨i,by simp [Network.edgeCount]⟩
  have ep : Nonempty G.Port := not_isEmpty_iff.mp empty
  choose f hf using fun i => Finset.exists_min_image Finset.univ (fun p => (w i p).length) (Finset.univ_nonempty_iff.mpr ep)
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (w i (f i)).length) (Finset.univ_nonempty_iff.mpr nonempty)
  let L := (w j (f j)).length
  have log := bound np big (by simpa only [Fintype.card_fin] using codes w separate f L (fun i => hi i (Finset.mem_univ _)))
  have avg : P*L ≤ 2 * cost j := by
    have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => L) (g := fun p => (w j p).length) (hf j).2
    simpa [P] using h.trans (total j)
  have edges : 2 * G.edgeCount ≤ P := by unfold Network.edgeCount; change 2 * (P/2) ≤ P; omega
  have small : G.edgeCount * L ≤ cost j := by have h := Nat.mul_le_mul_right L edges; rw [Nat.mul_assoc] at h; omega
  refine ⟨j,?_⟩
  calc
    _ ≤ (1/4 : ℝ) * G.edgeCount * (4 * L) := mul_le_mul_of_nonneg_left log (by positivity)
    _ = (G.edgeCount : ℝ) * L := by ring
    _ ≤ cost j := by exact_mod_cast small

end EulerianLE.Supplement.Cross

namespace EulerianLE.Supplement.Cross

variable {G : Network} {K : ℕ} {A : ℕ → (d : ℕ) → NodeProg d Outcome}

private theorem play (alg : IsLEAlgorithm K A) (s : IsSimpleNet G) (g : IsTwoEdgeConnected G)
    (x : G.V → ℕ) (inj : Function.Injective x) (valid : ∀ v, x v ∈ Finset.Icc 1 K) :
    ∃ (ρ : Run (fun v => A (x v) (G.deg v)) (stdTag _)) (t : ℕ), IsFair ρ ∧ Done (ρ.cfg t) ∧
      ∃ v, (ρ.cfg t).status v = .completed .leader := by
  obtain ⟨⟨ρ,fair⟩,correct⟩ := alg G s g x inj valid
  obtain ⟨ℓ,out⟩ := correct ρ fair
  choose times ht using out
  let T := Finset.univ.sup times
  have final (v) := (QuietExit.frozen ρ (show times v ≤ T from Finset.le_sup (f := times) (Finset.mem_univ v)) (ht v)).1
  exact ⟨ρ,T,fair,fun v => ⟨_,final v⟩,ℓ,by simpa using final ℓ⟩

theorem lower (s : IsSimpleNet G) (g : IsTwoEdgeConnected G)
    (big : (Fintype.card G.V * (Fintype.card G.Port+1))^2 ≤ K) (alg : IsLEAlgorithm K A) :
    ∃ ids : G.V → ℕ, Function.Injective ids ∧ (∀ v, ids v ∈ Finset.Icc 1 K) ∧
      ∃ ρ : Run (fun v => A (ids v) (G.deg v)) (stdTag _), IsFair ρ ∧
        ∃ t, (1/4 : ℝ) * (G.edgeCount : ℝ) * Real.logb 2 K ≤ (ρ.totalSent t : ℝ) := by
  classical
  let J := Fin (K / Fintype.card G.V)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := J × G.V) (β := Fin K) (by
    simp only [J,Fintype.card_prod,Fintype.card_fin]; exact Nat.div_mul_le_self _ _)
  let ids (j : J) (v : G.V) := (f (j,v)).val+1
  have disjoint {i j v w} (h : ids i v = ids j w) : i = j ∧ v = w :=
    Prod.mk.inj (f.injective (Fin.ext (Nat.succ.inj h)))
  have inj (j) : Function.Injective (ids j) := fun _ _ h => (disjoint h).2
  have valid (j v) : ids j v ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos _,(f (j,v)).isLt⟩
  choose ρ T ok using fun j => play alg s g (ids j) (inj j) (valid j)
  let words (j) (p) := word p (ρ j) (T j)
  have sep (p) : Function.Injective (fun i => words i p) := by
    intro i j h; by_contra ne
    let ix (b : Bool) : J := if b then j else i
    have split : Function.Injective ix := by intro a b; cases a <;> cases b <;> simp [ix,ne,Ne.symm ne]
    have joint : Function.Injective (fun x : Bool × G.V => ids (ix x.1) x.2) := by
      intro x y e; obtain ⟨a,b⟩ := disjoint e; exact Prod.ext (split a) b
    exact incompatible alg s g (fun b => ids (ix b)) joint (fun b => valid (ix b))
      (fun b => ρ (ix b)) (fun b => T (ix b)) (fun b => (ok (ix b)).2.1) (fun b => (ok (ix b)).2.2) p h
  obtain ⟨j,h⟩ := large (G := G) g.1 big words sep (fun j => (ρ j).totalSent (T j)) (fun j => traffic (ρ j) (T j))
  exact ⟨ids j,inj j,valid j,ρ j,(ok j).1,T j,h⟩

end EulerianLE.Supplement.Cross

open EulerianLE EulerianLE.Supplement

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ G : Network, IsSimpleNet G → IsTwoEdgeConnected G →
      ∃ N : ℕ, ∀ K : ℕ, N ≤ K → ∀ A : ℕ → (d : ℕ) → NodeProg d Outcome, IsLEAlgorithm K A →
        ∃ ids : G.V → ℕ, Function.Injective ids ∧ (∀ v, ids v ∈ Finset.Icc 1 K) ∧
          ∃ ρ : Run (fun v => A (ids v) (G.deg v)) (stdTag _), IsFair ρ ∧
            ∃ t, c * (G.edgeCount : ℝ) * Real.logb 2 K ≤ (ρ.totalSent t : ℝ) := by
  refine ⟨1/4,by norm_num,?_⟩
  intro G hs hg
  exact ⟨(Fintype.card G.V * (Fintype.card G.Port+1))^2,fun _ hk _ h => Cross.lower hs hg hk h⟩
