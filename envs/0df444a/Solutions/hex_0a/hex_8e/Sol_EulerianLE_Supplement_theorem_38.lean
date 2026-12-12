-- Prove2me | solution 1 for EulerianLE.Supplement.theorem_38
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T06:23:22.716157+00:00
-- url     : https://prove2.me/submissions/dac5a470-6b48-49fe-aac3-bc787d12454a

import Definitions.hex_01.hex_35.Def_EulerianLE_LReach
import Definitions.hex_70.hex_c5.Def_EulerianLE_Run
import Definitions.hex_ab.hex_cf.Def_EulerianLE_Supplement_IsOrientedRing
import Definitions.hex_40.hex_a9.Def_EulerianLE_Supplement_orProtocol
import Mathlib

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

def Decreases (tag : Tag P) (μ : Config G P → ℕ) := ∀ (c : Config G P) (e : Event G) (z : Config G P), c.step tag e = some z → μ z < μ c

theorem hitsIdle {μ} (rank : Decreases tag μ) (t : ℕ) : ∃ u, t ≤ u ∧ ρ.ev u = none := by
  classical
  have ex : ∃ k, ∃ u, t ≤ u ∧ μ (ρ.cfg u) = k := ⟨_,t,le_rfl,rfl⟩
  obtain ⟨u,hu,hk⟩ := Nat.find_spec ex
  refine ⟨u,hu,?_⟩; cases he : ρ.ev u with
  | none => rfl
  | some e => have leg := ρ.next u; rw [he] at leg; have lt := rank _ e _ leg
              exact False.elim ((Nat.find_min ex (lt.trans_le hk.le)) ⟨u+1,by omega,rfl⟩)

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

/-- With a strictly decreasing natural potential, every run is fair. This
uses FIFO persistence: a pending pulse cannot disappear just because some
other port was delivered. It does not assume that blocked nodes completed. -/
theorem fair {μ} (rank : Decreases tag μ) : IsFair ρ := by
  constructor
  · intro v; obtain ⟨u,_,he⟩ := hitsIdle ρ rank 0; have h := ρ.next u; rw [he] at h
    exact ⟨u,(idleFacts h.2).1 v⟩
  · intro t p pending; obtain ⟨u,hu,he⟩ := hitsIdle ρ rank t
    by_contra no
    have survive (k : ℕ) (hk : t ≤ k) : (ρ.cfg k).transit p ≠ [] := by
      induction k,hk using Nat.le_induction with
      | base => exact pending
      | succ n hn ih => exact persists ρ ih (fun ev => no ⟨n,hn,ev⟩)
    have h := ρ.next u; rw [he] at h; exact survive u hu ((idleFacts h.2).2 p)

end EulerianLE.FiniteScheduler

namespace EulerianLE.ProgramRank
variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}

def Falling {d O} (p : NodeProg d O) (r : p.State → ℕ) := ∀ s, match p.step s with
  | .send _ n | .tau n => r n < r s
  | .test _ fl sc => (∀ n ∈ fl, r n < r s) ∧ ∀ j i, r (sc j i) < r s
  | .complete _ => True

def total {α : Type} [Fintype α] {β : α → Type} (score : ∀ i, β i → ℕ) (x : ∀ i, β i) := ∑ i, score i (x i)

theorem changed {α : Type} [Fintype α] [DecidableEq α] {β : α → Type} (score : ∀ i, β i → ℕ) (x : ∀ i, β i) (i : α) (z : β i) :
    total score (Function.update x i z) + score i (x i) = total score x + score i z := by
  have eq : (fun j => score j (Function.update x i z j)) = Function.update (fun j => score j (x j)) i (score i z) := by
    funext j; by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  unfold total; simp_rw [show (∑ j, score j (Function.update x i z j)) = ∑ j, Function.update (fun j => score j (x j)) i (score i z) j from congrArg (fun f : α → ℕ => ∑ j, f j) eq]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),← Finset.sum_erase_add _ (fun j => score j (x j)) (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]; omega

variable (rank : ∀ v, (P v).State → ℕ)
private def points (v : G.V) : Status (P v).State (Out v) → ℕ
  | .asleep => 2 * rank v (P v).init + 3
  | .running s => 2 * rank v s + 2
  | .completed _ => 0

/-- Every op spends at least two points; a send creates only one transit point.
A delivery spends a transit point, and a wake spends one local point. -/
def potential (c : Config G P) := total (points rank) c.status + total (fun _ : G.Port => @List.length Phase) c.transit

theorem decreases (fall : ∀ v, Falling (P v) (rank v)) (tag : Tag P) : FiniteScheduler.Decreases tag (potential rank) := by
  intro c e z leg
  let len := fun _ : G.Port => @List.length Phase
  have run {v s n} (hs : c.status v = .running s) (lt : rank v n < rank v s) :
      total (points rank) (Function.update c.status v (.running n)) + 2 ≤ total (points rank) c.status := by
    have h := changed (points rank) c.status v (.running n); rw [hs] at h; simp only [points] at h; omega
  cases e with
  | wake v => cases hs : c.status v <;> simp [Config.step,hs] at leg
              obtain ⟨_,rfl⟩ := leg; have h := changed (points rank) c.status v (.running (P v).init)
              rw [hs] at h; simp only [points] at h; dsimp only [potential, Config.status, Config.transit]; omega
  | deliver p => cases ht : c.transit p with
    | nil => simp [Config.step,ht] at leg
    | cons a tl => simp [Config.step,ht] at leg; obtain ⟨_,rfl⟩ := leg
                   have h := changed len c.transit p tl; simp only [ht,len,List.length_cons] at h; dsimp only [potential, Config.status, Config.transit]; omega
  | op v => cases hs : c.status v with
    | asleep | completed => simp [Config.step,hs] at leg
    | running s => have f := fall v s; cases hi : (P v).step s with
      | complete o => simp [Config.step,hs,hi] at leg; subst z
                      have h := changed (points rank) c.status v (.completed o); rw [hs] at h; simp only [points] at h; dsimp only [potential, Config.status, Config.transit]; omega
      | tau n => simp [Config.step,hs,hi] at leg; subst z; have h := run hs (n := n) (by simpa [hi] using f); dsimp only [potential, Config.status, Config.transit]; omega
      | send i n => simp [Config.step,hs,hi] at leg; subst z; have h := run hs (n := n) (by simpa [hi] using f)
                    let p := G.link ⟨v,i⟩; have tr := changed len c.transit p (c.transit p ++ [tag v s]); simp only [p,len,List.length_append,List.length_singleton] at tr; dsimp only [potential, Config.status, Config.transit]; omega
      | test gs fl sc => rw [hi] at f; cases hf : fireFrom (c.lens v) gs 0 with
        | none => cases fl with
          | none => simp [Config.step,hs,hi,hf] at leg
          | some n => simp [Config.step,hs,hi,hf] at leg; subst z; have h := run hs (f.1 n (by simp)); dsimp only [potential, Config.status, Config.transit]; omega
        | some a => obtain ⟨j,g,i⟩ := a; have h := run hs (f.2 j i); cases ht : g.take <;> simp [Config.step,hs,hi,hf,ht] at leg <;> subst z <;> dsimp only [potential, Config.status, Config.transit] <;> omega

end EulerianLE.ProgramRank

namespace EulerianLE.Supplement.RingRank

def initHeight : P9 → ℕ
  | .l2 => 5 | .l3 => 4 | .l4 => 3 | .l5 => 2 | .l6 => 1
  | .l8 => 6 | .l9 => 5 | .l11 | .l16 => 4 | .l12 | .l17 => 3 | .l13 | .l18 => 2 | .l14 | .l19 => 1

def partHeight : P10 → ℕ
  | .l1 => 8 | .l3 => 7 | .l5 | .l16 => 6 | .l6 | .l17 => 5
  | .l8 | .l12 => 4 | .l9 | .l13 => 3 | .l10 | .l14 => 2
  | .l18 => 4 | .l19 => 3 | .l21 => 7 | .l22 => 6 | .l23 => 5 | .l24 => 4 | .l25 => 3

private theorem notInNone {α : Type} (s : α) : s ∉ (none : Option α) := by
  intro h; cases h

private theorem initiator {d} (cw ccw : Fin d) (b : Bool) : ProgramRank.Falling (program9 cw ccw b) initHeight := by
  intro s; cases s <;> simp [program9,initHeight]
  all_goals try apply And.intro
  all_goals first | (intro n hn; exact (notInNone n hn).elim) | (intro j i; by_cases hj : j = 0 <;> simp [hj])

private theorem participant {d} (cw ccw : Fin d) (b : Bool) : ProgramRank.Falling (program10 cw ccw b) partHeight := by
  intro s; cases b <;> cases s <;> simp [program10,partHeight]
  all_goals try apply And.intro
  all_goals first | (intro n hn; exact (notInNone n hn).elim) | (intro j i; by_cases hj : j = 0 <;> simp [hj])

/-- The rank applies to every run, not just the chosen maximal scheduler. -/
theorem hasRank (G : Network) (n : ℕ) (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v)) (b : Fin n → Bool) :
    let P := orProtocol G n hn e cw ccw b
    ∃ μ, FiniteScheduler.Decreases (stdTag P) μ := by
  let P := orProtocol G n hn e cw ccw b
  have ex (v : G.V) : ∃ r : (P v).State → ℕ, ProgramRank.Falling (P v) r := by
    let Ranked (Q : NodeProg (G.deg v) OrOut) := ∃ r : Q.State → ℕ, ProgramRank.Falling Q r
    by_cases hv : e.symm v = ⟨0,hn⟩
    · have eq : P v = program9 (cw v) (ccw v) (b (e.symm v)) := if_pos hv
      exact (congrArg Ranked eq).mpr ⟨initHeight,initiator (cw v) (ccw v) (b (e.symm v))⟩
    · have eq : P v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg hv
      exact (congrArg Ranked eq).mpr ⟨partHeight,participant (cw v) (ccw v) (b (e.symm v))⟩
  choose rank fall using ex
  exact ⟨_,ProgramRank.decreases rank fall _⟩

theorem fairRun (G : Network) (n : ℕ) (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v)) (b : Fin n → Bool) :
    ∃ ρ : Run (orProtocol G n hn e cw ccw b) (stdTag _), IsFair ρ := by
  obtain ⟨μ,rank⟩ := hasRank G n hn e cw ccw b
  exact ⟨FiniteScheduler.maximal _,FiniteScheduler.fair _ rank⟩

end EulerianLE.Supplement.RingRank

namespace EulerianLE.Supplement.RingLocalCounts

/-- A local annotation gives the exact four counters and, after a successful
peek, which of the two subsequent receives is already enabled. -/
inductive Held | no | fromCW | fromCCW deriving DecidableEq
structure Counts where
  cwOut : Nat
  ccwOut : Nat
  cwIn : Nat
  ccwIn : Nat
  held : Held := .no

def empty : Counts := ⟨0,0,0,0,.no⟩
def finalCounts : OrOut → Counts
  | .zero => ⟨2,0,2,0,.no⟩
  | .one _ => ⟨1,1,1,1,.no⟩

def a9 : P9 → Counts
  | .l2 | .l8 => empty
  | .l3 => ⟨0,1,0,0,.no⟩
  | .l4 => ⟨0,1,0,1,.no⟩
  | .l5 | .l18 => ⟨1,1,0,1,.no⟩
  | .l6 | .l19 => finalCounts (.one true)
  | .l9 => ⟨1,0,0,0,.no⟩
  | .l11 => ⟨1,0,0,0,.fromCW⟩
  | .l12 => ⟨1,0,1,0,.no⟩
  | .l13 => ⟨2,0,1,0,.no⟩
  | .l14 => finalCounts .zero
  | .l16 => ⟨1,0,0,0,.fromCCW⟩
  | .l17 => ⟨1,0,0,1,.no⟩

def a10 : P10 → Counts
  | .l1 => empty
  | .l3 => ⟨0,0,0,0,.fromCW⟩
  | .l5 | .l16 => ⟨0,0,1,0,.no⟩
  | .l6 => ⟨1,0,1,0,.no⟩
  | .l8 => ⟨1,0,1,0,.fromCW⟩
  | .l9 => ⟨1,0,2,0,.no⟩
  | .l10 => finalCounts .zero
  | .l12 => ⟨1,0,1,0,.fromCCW⟩
  | .l13 => ⟨1,0,1,1,.no⟩
  | .l18 => ⟨0,1,1,1,.no⟩
  | .l14 | .l19 | .l25 => finalCounts (.one true)
  | .l17 => ⟨0,1,1,0,.no⟩
  | .l21 => ⟨0,0,0,0,.fromCCW⟩
  | .l22 => ⟨0,0,0,1,.no⟩
  | .l23 => ⟨0,1,0,1,.no⟩
  | .l24 => ⟨0,1,1,1,.no⟩

variable {d : ℕ} (cw ccw : Fin d) {P : NodeProg d OrOut}
def ann (m : P.State → Counts) : Status P.State OrOut → Counts
  | .asleep => empty | .running s => m s | .completed o => finalCounts o

def Holds (m : P.State → Counts) (c : LConfig P) : Prop :=
  let a := ann (P := P) m c.status
  c.sent cw = a.cwOut ∧ c.sent ccw = a.ccwOut ∧ c.consumed ccw = a.cwIn ∧ c.consumed cw = a.ccwIn ∧
  match a.held with
  | .no => True | .fromCW => 0 < c.queue ccw | .fromCCW => 0 < c.queue cw

theorem single (p : Fin d) (take : Bool) (q : Fin d → Nat) :
    (Guard.mk 1 {p} take).select q = if q p = 0 then none else some p := by
  unfold Guard.select; split
  · apply List.find?_eq_none.mpr; intro i _; by_cases h : i = p <;> simp_all
  · cases h : (List.finRange d).find? _ with
    | none => have f := List.find?_eq_none.mp h p (List.mem_finRange p); simp_all
    | some i => have f := List.find?_some h; simp at f; rw [f.1]

private theorem delivery {m : P.State → Counts} (c : LConfig P) (i : Fin d) (ih : Holds cw ccw m c) :
    Holds cw ccw m {c with queue := Function.update c.queue i (c.queue i + 1)} := by
  unfold Holds at ih ⊢
  dsimp only at ih ⊢
  refine ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,?_⟩
  have h := ih.2.2.2.2
  cases hg : (ann (P := P) m c.status).held <;> simp [hg] at h ⊢
  all_goals simp only [Function.update_apply]; split <;> simp_all

private theorem reach {m : P.State → Counts} (init : m P.init = empty)
    (next : ∀ c z : LConfig P, Holds cw ccw m c → c.opStep = some z → Holds cw ccw m z)
    (c : LConfig P) (hc : LReach P c) : Holds cw ccw m c := by
  induction hc with
  | refl => simp [Holds,LConfig.init,ann,empty]
  | tail _ step ih => cases step with
    | op _ h => exact next _ _ ih h
    | wake hs => simpa [Holds,ann,init,hs] using ih
    | deliver i _ => exact delivery cw ccw _ i ih

set_option maxHeartbeats 1200000 in
theorem reach9 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program9 cw ccw b)) (hc : LReach _ c) : Holds cw ccw a9 c := by
  apply reach cw ccw (c := c) (m := a9) _ _ hc
  · cases b <;> rfl
  · intro c z h op
    cases hs : c.status with
    | asleep | completed => simp [LConfig.opStep,hs] at op
    | running s =>
      change P9 at s
      cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
        simp [LConfig.opStep,hs,program9,fireFrom,recvAt,peekAt,single,hr,hl] at op
      all_goals cases op <;> simp_all [Holds,ann,a9,empty,finalCounts,Function.update,Ne.symm ne] <;> omega

set_option maxHeartbeats 1200000 in
theorem reach10 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program10 cw ccw b)) (hc : LReach _ c) : Holds cw ccw a10 c := by
  apply reach cw ccw (c := c) (m := a10) _ _ hc
  · rfl
  · intro c z h op
    cases hs : c.status with
    | asleep | completed => simp [LConfig.opStep,hs] at op
    | running s =>
      change P10 at s
      cases b <;> cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
        simp [LConfig.opStep,hs,program10,fireFrom,recvAt,peekAt,single,hr,hl] at op
      all_goals cases op <;> simp_all [Holds,ann,a10,empty,finalCounts,Function.update,Ne.symm ne] <;> omega

end EulerianLE.Supplement.RingLocalCounts

namespace EulerianLE.Supplement.RingTerminalTable

/-- Counts across one cut of an oriented ring, clockwise and counterclockwise. -/
abbrev Cut := Fin 3 × Fin 3
inductive Gate | cw | ccw | either | done deriving DecidableEq, Repr
structure Row where
  sendCW : ℕ
  sendCCW : ℕ
  recvCW : ℕ
  recvCCW : ℕ
  gate : Gate
  deriving DecidableEq, Repr

def initiator : List Row := [⟨0,1,0,0,.ccw⟩,⟨1,1,0,1,.cw⟩,⟨1,0,0,0,.either⟩,⟨2,0,1,0,.cw⟩,⟨2,0,2,0,.done⟩,⟨1,1,1,1,.done⟩]
def participant : List Row := [⟨0,0,0,0,.either⟩,⟨1,0,1,0,.either⟩,⟨0,1,1,0,.ccw⟩,⟨0,1,0,1,.cw⟩,⟨2,0,2,0,.done⟩,⟨1,1,1,1,.done⟩]

/-- At a terminal node all incoming sends have arrived. Excess over the
consumed count is permitted only on an input not selected by a blocking gate. -/
def allows (rows : List Row) (x y : Cut) (unfinished : Bool) : Bool := rows.any fun s =>
  (unfinished == decide (s.gate ≠ .done)) && (y.1.val == s.sendCW) && (x.2.val == s.sendCCW) &&
  decide (s.recvCW ≤ x.1.val) && decide (s.recvCCW ≤ y.2.val) &&
  (x.1.val == s.recvCW || (decide (s.gate ≠ .cw) && decide (s.gate ≠ .either))) &&
  (y.2.val == s.recvCCW || (decide (s.gate ≠ .ccw) && decide (s.gate ≠ .either)))

private def ix (p : Cut) := 3*p.1.val+p.2.val

/-- An inductive set of possible boundary pairs for a path starting with
one initiator, then passing any number of participants. The flag is true
when at least one visited node is unfinished. -/
private def safe (x y : Cut) (flag : Bool) : Bool := match ix x, flag with
  | 0,true => ix y == 3
  | 1,true => [0,4,5].contains (ix y)
  | 3,true => [0,4,5,6,7,8].contains (ix y)
  | 4,false | 7,false => [4,5].contains (ix y)
  | 6,false => [4,5,6,7,8].contains (ix y)
  | 4,true | 6,true | 7,true => ix y == 0
  | _,_ => false

set_option maxRecDepth 10000 in
private theorem start_ok : ∀ x y f, allows initiator x y f = true → safe x y f = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem forward_ok : ∀ x y z f g, safe x y f = true → allows participant y z g = true → safe x z (f || g) = true := by decide

private theorem closed_ok : ∀ x, safe x x true = false := by decide

/-- Any closed walk consistent with the local terminal rows has no unfinished
node, independently of ring size and of which input bit was used at each node. -/
theorem allDone (n : ℕ) (cut : ℕ → Cut) (unfinished : ℕ → Bool)
    (start : allows initiator (cut 0) (cut 1) (unfinished 0) = true)
    (through : ∀ i, i < n → allows participant (cut (i+1)) (cut (i+2)) (unfinished (i+1)) = true)
    (wrap : cut (n+1) = cut 0) : ∀ i, i ≤ n → unfinished i = false := by
  let flag : ℕ → Bool := Nat.rec (unfinished 0) (fun j prev => prev || unfinished (j+1))
  have step (j : ℕ) (hj : j ≤ n) : safe (cut 0) (cut (j+1)) (flag j) = true := by
    induction j with
    | zero => exact start_ok _ _ _ start
    | succ j ih => exact forward_ok _ _ _ _ _ (ih (by omega)) (through j (by omega))
  have last := step n le_rfl; rw [wrap] at last
  have no : flag n = false := by cases h : flag n with
                                 | false => rfl
                                 | true => rw [h,closed_ok] at last; contradiction
  have every (k : ℕ) (h : flag k = false) : ∀ i, i ≤ k → unfinished i = false := by
    induction k with
    | zero =>
      intro i hi
      have eq : i = 0 := by omega
      subst i
      exact h
    | succ k ih => change (flag k || unfinished (k+1)) = false at h
                   simp at h; intro i hi; rcases Nat.lt_or_eq_of_le hi with lt|rfl
                   · exact ih h.1 i (by omega)
                   · exact h.2
  exact every n no

end EulerianLE.Supplement.RingTerminalTable

namespace EulerianLE.Supplement.RingLocalTerminal
open RingLocalCounts RingTerminalTable

variable {d : ℕ} (cw ccw : Fin d) {P : NodeProg d OrOut}

/-- A row is certified from the physical counters, not from the input bit.
Blocked receives constrain precisely the queues they would examine. -/
def Fits (c : LConfig P) (r : Row) : Prop :=
  c.sent cw = r.sendCW ∧ c.sent ccw = r.sendCCW ∧ c.consumed ccw = r.recvCW ∧ c.consumed cw = r.recvCCW ∧
  (c.status.isDone = false ↔ r.gate ≠ .done) ∧
  ((r.gate = .cw ∨ r.gate = .either) → c.queue ccw = 0) ∧ ((r.gate = .ccw ∨ r.gate = .either) → c.queue cw = 0)

theorem allowed {c : LConfig P} {rows : List Row} {x y : Cut}
    (outCW : y.1.val = c.sent cw) (outCCW : x.2.val = c.sent ccw)
    (inCW : x.1.val = c.consumed ccw + c.queue ccw) (inCCW : y.2.val = c.consumed cw + c.queue cw)
    (loc : ∃ row ∈ rows, Fits cw ccw c row) : allows rows x y (!c.status.isDone) = true := by
  obtain ⟨r,hr,h⟩ := loc; obtain ⟨s1,s2,r1,r2,flag,q1,q2⟩ := h
  apply List.any_eq_true.mpr; refine ⟨r,hr,?_⟩
  cases hg : r.gate <;> cases hd : c.status.isDone <;>
    simp_all [outCW,outCCW,inCW,inCCW]

private theorem oneOf (a : Row) (l : List Row) (p : Row → Prop) :
    (∃ r ∈ a :: l, p r) ↔ p a ∨ ∃ r ∈ l, p r := by
  constructor
  · rintro ⟨r,hr,hp⟩; rcases List.mem_cons.mp hr with h|h
    · exact .inl (h ▸ hp)
    · exact .inr ⟨r,h,hp⟩
  · rintro (h|⟨r,hr,hp⟩)
    · exact ⟨a,by simp,h⟩
    · exact ⟨r,List.mem_cons_of_mem a hr,hp⟩

set_option maxHeartbeats 1200000 in
/-- For Program 9, a successful peek keeps its selected queue nonempty until
consumed, so lines 11 and 16 cannot be blocked terminal configurations. -/
theorem terminal9 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program9 cw ccw b)) (reach : LReach _ c)
    (awake : c.status ≠ .asleep) (quiet : c.enabled = false) : ∃ r ∈ initiator, Fits cw ccw c r := by
  have inv := reach9 cw ccw ne b c reach
  simp only [initiator,oneOf]
  cases hs : c.status with
  | asleep => exact (awake hs).elim
  | completed o => cases o <;> simp_all [initiator,Fits,Holds,ann,finalCounts,Status.isDone]
  | running s => change P9 at s; cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
      simp_all [initiator,Fits,Holds,ann,a9,RingLocalCounts.empty,finalCounts,Status.isDone,LConfig.enabled,program9,fireFrom,recvAt,peekAt,single]

set_option maxHeartbeats 1200000 in
/-- The analogous check for Program 10 includes both second-pulse peek arms. -/
theorem terminal10 (ne : cw ≠ ccw) (b : Bool) (c : LConfig (program10 cw ccw b)) (reach : LReach _ c)
    (awake : c.status ≠ .asleep) (quiet : c.enabled = false) : ∃ r ∈ participant, Fits cw ccw c r := by
  have inv := reach10 cw ccw ne b c reach
  simp only [participant,oneOf]
  cases hs : c.status with
  | asleep => exact (awake hs).elim
  | completed o => cases o <;> simp_all [participant,Fits,Holds,ann,finalCounts,Status.isDone]
  | running s => change P10 at s; cases s <;> by_cases hr : c.queue ccw = 0 <;> by_cases hl : c.queue cw = 0 <;>
      simp_all [participant,Fits,Holds,ann,a10,RingLocalCounts.empty,finalCounts,Status.isDone,LConfig.enabled,program10,fireFrom,recvAt,peekAt,single]

end EulerianLE.Supplement.RingLocalTerminal

namespace EulerianLE.Supplement.RingCut
open RingTerminalTable

/-- Form the same closed walk with the indexing used by the network: the
right boundary of the last vertex is the left boundary of the initiator. -/
theorem around {n : ℕ} (hn : 0 < n) (cut : Fin n → Cut) (flag : Fin n → Bool)
    (ok : ∀ i, allows (if i.val=0 then initiator else participant) (cut i) (cut (finRotate n i)) (flag i) = true) :
    ∀ i, flag i = false := by
  cases n with
  | zero => omega
  | succ k =>
    let idx (i : ℕ) : Fin (k+1) := if h : i < k+1 then ⟨i,h⟩ else 0
    have get {i} (h : i < k+1) : idx i = ⟨i,h⟩ := dif_pos h
    have nxt {i} (h : i ≤ k) : finRotate (k+1) (idx i) = idx (i+1) := by
      rw [get (by omega : i < k+1)]; rcases Nat.lt_or_eq_of_le h with hi|rfl
      · rw [finRotate_of_lt hi,get (by omega)]
      · rw [finRotate_last']; simp [idx]
    have localOK (i : ℕ) (hi : i ≤ k) := ok (idx i)
    have base := localOK 0 (Nat.zero_le k); rw [nxt (Nat.zero_le k)] at base
    have base' : allows initiator (cut (idx 0)) (cut (idx 1)) (flag (idx 0)) = true := by simpa [idx] using base
    have step (i : ℕ) (hi : i < k) := localOK (i+1) (by omega)
    have more (i : ℕ) (hi : i < k) : allows participant (cut (idx (i+1))) (cut (idx (i+2))) (flag (idx (i+1))) = true := by
      have s := step i hi; rw [nxt (by omega : i+1 ≤ k)] at s
      simpa only [get (by omega : i+1 < k+1),Nat.succ_ne_zero,if_false] using s
    have wrap : cut (idx (k+1)) = cut (idx 0) := by simp [idx]
    intro i; have res := allDone k (fun j => cut (idx j)) (fun j => flag (idx j)) base' more wrap i.val (by omega)
    simpa only [get i.isLt] using res

/-- Use counts on physical ports, not on pairs of vertices: this also covers
self-loops and the two-vertex ring with its parallel edges. -/
theorem physical {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (ring : IsOrientedRing G n e cw ccw) (sent : G.Port → ℕ) (bound : ∀ p, sent p ≤ 2)
    (flag : Fin n → Bool)
    (ok : ∀ i, let v := e i; allows (if i.val=0 then initiator else participant)
      (⟨sent (G.link ⟨v,ccw v⟩),Nat.lt_succ_of_le (bound _)⟩,⟨sent ⟨v,ccw v⟩,Nat.lt_succ_of_le (bound _)⟩)
      (⟨sent ⟨v,cw v⟩,Nat.lt_succ_of_le (bound _)⟩,⟨sent (G.link ⟨v,cw v⟩),Nat.lt_succ_of_le (bound _)⟩) (flag i) = true) :
    ∀ i, flag i = false := by
  let count (p : G.Port) : Fin 3 := ⟨sent p,Nat.lt_succ_of_le (bound _)⟩
  let port (i : Fin n) : G.Port := ⟨e i,ccw (e i)⟩
  let cut (i : Fin n) : Cut := (count (G.link (port i)),count (port i))
  apply around ring.1 cut flag; intro i
  have fwd : G.link ⟨e i,cw (e i)⟩ = port (finRotate n i) := ring.2.2.2 i
  have back : G.link (port (finRotate n i)) = ⟨e i,cw (e i)⟩ := by rw [← fwd,G.link_involutive]
  change allows _ (cut i) (count (G.link (port (finRotate n i))),count (port (finRotate n i))) _ = true
  rw [back,← fwd]; exact ok i

end EulerianLE.Supplement.RingCut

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

section Local
variable {deg : Nat} {O : Type} {Q : NodeProg deg O} {a b : LConfig Q} {o : O}

private theorem donePersists (hs : a.status = .completed o)
    (step : LStep Q a b) : b.status = .completed o := by
  cases step with
  | wake h => rw [hs] at h; contradiction
  | deliver => exact hs
  | op _ h => simp [LConfig.opStep, hs] at h

/-- At the handoff the local port budget is spent, even though arbitrary
further arrivals to this completed node are still legal local steps. -/
theorem spentOnExit {d : Nat} (cond : LocalCond2 Q d) (reach : LReach Q a)
    (hs : a.status = .completed o) (i : Fin deg) : a.sent i + a.consumed i = d := by
  apply (cond a reach i).mp
  intro b path z op
  have hd : b.status = .completed o := by
    clear op
    induction path with
    | refl => exact hs
    | tail _ step ih => exact donePersists ih step
  simp [LConfig.opStep, hd] at op

end Local
end PulseAccounting
end EulerianLE

namespace EulerianLE.EdgeBudget
variable {G : Network}
section Monotone
variable {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)} {tg : Tag P} {c z : Config G P}

theorem sentMono (e : Event G) (h : c.step tg e = some z) (p : G.Port) : c.sent p ≤ z.sent p := by
  cases e <;> simp only [Config.step] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; first | exact le_rfl | (simp only [Function.update_apply]; split <;> simp_all))
end Monotone
end EulerianLE.EdgeBudget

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

private theorem localStep (e : Event G) (h : c.step tag e = some z) (v : G.V) (obs)
    (hr : LReach (P v) (view c v obs)) : ∃ obs', LReach (P v) (view z v obs') := by
  by_cases hv : v = site e
  · subst v
    cases e with
    | wake v =>
      simp only [Config.step] at h; repeat' split at h
      all_goals first | contradiction | (cases h; exact ⟨obs, by simpa [LReach, view, site, lensFun] using hr.tail (LStep.wake _ (by change c.status v = .asleep; assumption))⟩)
    | deliver p =>
      obtain ⟨v,i⟩ := p
      cases ht : c.transit ⟨v,i⟩ with
      | nil => simp [Config.step, ht] at h
      | cons a tl =>
        by_cases hq : c.Quiet
        · simp [Config.step, ht, hq] at h; subst z
          have hdis : (view c v obs).enabled = false := (viewEnabled c v obs).trans (hq v)
          exact ⟨obs, by simpa [LReach, view, site, lensFun, lensAt] using hr.tail (LStep.deliver _ i hdis)⟩
        · simp [Config.step, ht, hq] at h
    | op v =>
      change LReach (P v) (view c v obs) at hr
      change ∃ a, LReach (P v) (view z v a)
      cases hs : c.status v with
      | asleep | completed => simp [Config.step, hs] at h
      | running s =>
        cases hi : (P v).step s with
        | send | tau | complete =>
          simp [Config.step, hs, hi] at h; subst z
          refine ⟨obs, hr.tail (.op _ _ ?_)⟩
          simp [LConfig.opStep, view, hs, hi, lensFun, updateAt]
        | test gs fl sc =>
          cases hf : fireFrom (c.lens v) gs 0 with
          | none =>
            cases fl <;> simp [Config.step, hs, hi, hf] at h; subst z
            refine ⟨obs, hr.tail (.op _ _ ?_)⟩
            simp [LConfig.opStep, view, hs, hi, hf, lensFun] at *
          | some triple =>
            obtain ⟨n,g,i⟩ := triple
            cases ht : g.take <;> simp [Config.step, hs, hi, hf, ht] at h <;> subst z
            all_goals
              refine ⟨Function.update obs i (max (obs i) (c.consumed ⟨v,i⟩ + max g.need 1)), hr.tail (.op _ _ ?_)⟩
              simp [LConfig.opStep, view, hs, hi, hf, ht, lensFun, lensAt, updateAt] at *
  · exact ⟨obs, by rwa [away e h v hv obs]⟩

/-- Every node sees a legal local history, also before its wake and after it
completes. This is what permits using conditions quantified over `LReach`. -/
theorem reachable (ρ : Run P tag) (t : Nat) (v : G.V) :
    ∃ obs, LReach (P v) (view (ρ.cfg t) v obs) := by
  induction t with
  | zero => rw [ρ.start]; exact ⟨fun _ => 0, Relation.ReflTransGen.refl⟩
  | succ t ih =>
    obtain ⟨obs, hr⟩ := ih
    have h := ρ.next t
    cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1]; exact ⟨obs,hr⟩
    | some e => rw [he] at h; exact localStep e h v obs hr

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

theorem sentMono (ρ : Run P tag) {t u : ℕ} (htu : t ≤ u) (p : G.Port) :
    (ρ.cfg t).sent p ≤ (ρ.cfg u).sent p := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have h := ρ.next u; cases he : ρ.ev u with
    | none => rw [he] at h; rwa [h.1]
    | some e => rw [he] at h; exact ih.trans (EdgeBudget.sentMono e h p)

end QuietExit
end EulerianLE

namespace EulerianLE.Supplement.RingTraffic
open RingLocalCounts

variable {d : ℕ} {P : NodeProg d OrOut}

theorem pairSum (two : d = 2) {cw ccw : Fin d} (ne : cw ≠ ccw) (f : Fin d → Nat) :
    (∑ i, f i) = f cw + f ccw := by
  have univ : (Finset.univ : Finset (Fin d)) = {cw,ccw} := by
    ext i; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_contra h
    have a : cw.val ≠ ccw.val := fun e => ne (Fin.ext e)
    have b : i.val ≠ cw.val := fun e => h (.inl (Fin.ext e))
    have c : i.val ≠ ccw.val := fun e => h (.inr (Fin.ext e))
    omega
  rw [univ,Finset.sum_pair ne]

/-- The initiator is the only source of credit for an outstanding pulse.
The credit disappears on its completion. -/
def Budget (p : NodeProg d OrOut) (root : Bool) := ∀ c : LConfig p, LReach p c →
    (∑ i, c.sent i) ≤ (∑ i, c.consumed i) + (if root && !c.status.isDone then 1 else 0)

private theorem ofCounts (two : d = 2) {cw ccw : Fin d} (ne : cw ≠ ccw) (root : Bool)
    (m : P.State → Counts) (hr : ∀ c : LConfig P, LReach P c → Holds cw ccw m c)
    (cost : ∀ s, (m s).cwOut + (m s).ccwOut ≤ (m s).cwIn + (m s).ccwIn + (if root then 1 else 0)) : Budget P root := by
  intro c hc
  obtain ⟨s1,s2,r1,r2,_⟩ := hr c hc
  rw [pairSum two ne,pairSum two ne,s1,s2,r1,r2]
  cases hs : c.status with
  | asleep => simp [ann,RingLocalCounts.empty]
  | completed o => cases o <;> simp [ann,finalCounts,Status.isDone]
  | running s => simpa [ann,Status.isDone,Nat.add_comm] using cost s

variable {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool)




theorem node (v : G.V) : Budget ((orProtocol G n hR.1 e cw ccw b) v) (decide (v = (e ⟨0,hR.1⟩))) := by
  by_cases hv : v = (e ⟨0,hR.1⟩)
  · have eq : (orProtocol G n hR.1 e cw ccw b) v = program9 (cw v) (ccw v) (b (e.symm v)) := if_pos (by rw [hv,e.symm_apply_apply])
    rw [eq,decide_eq_true hv]
    apply ofCounts (hR.2.1 v) (hR.2.2.1 v) true a9 (reach9 _ _ (hR.2.2.1 v) _)
    intro s; change P9 at s; cases s <;> decide
  · have eq : (orProtocol G n hR.1 e cw ccw b) v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg (fun h => hv (e.symm_apply_eq.mp h))
    rw [eq,decide_eq_false hv]
    apply ofCounts (hR.2.1 v) (hR.2.2.1 v) false a10 (reach10 _ _ (hR.2.2.1 v) _)
    intro s; change P10 at s; cases s <;> decide

variable (ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _))

theorem traffic (t : ℕ) :
    (∑ p, (((ρ.cfg t).queue p).length + ((ρ.cfg t).transit p).length)) ≤
    if ((ρ.cfg t).status (e ⟨0,hR.1⟩)).isDone then 0 else 1 := by
  let c := ρ.cfg t
  let extra := if (c.status (e ⟨0,hR.1⟩)).isDone then 0 else 1
  have bound (v : G.V) : (∑ i, c.sent ⟨v,i⟩) ≤ (∑ i, c.consumed ⟨v,i⟩) + (if v = (e ⟨0,hR.1⟩) then extra else 0) := by
    obtain ⟨obs,reach⟩ := LocalHistory.reachable ρ t v
    have q := node hR b v _ reach
    change (∑ i, c.sent ⟨v,i⟩) ≤ (∑ i, c.consumed ⟨v,i⟩) + (if decide (v = (e ⟨0,hR.1⟩)) && !(c.status v).isDone then 1 else 0) at q
    by_cases h : v = (e ⟨0,hR.1⟩)
    · subst v; cases hd : (c.status (e ⟨0,hR.1⟩)).isDone <;> simpa [hd,extra] using q
    · simpa [h] using q
  have total : (∑ p, c.sent p) ≤ (∑ p, c.consumed p) + extra := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => bound v
    simpa [Network.Port,Fintype.sum_sigma,Finset.sum_add_distrib] using h
  let flip : G.Port ≃ G.Port := ⟨G.link,G.link,G.link_involutive,G.link_involutive⟩
  have eq : (∑ p, c.consumed p) + (∑ p, ((c.queue p).length + (c.transit p).length)) = ∑ p, c.sent p := by
    rw [← Finset.sum_add_distrib,← flip.sum_comp c.sent]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Nat.add_assoc]; exact PulseAccounting.ledger ρ t p
  exact Nat.le_of_add_le_add_left (eq.le.trans total)

theorem emptyAfter (t : ℕ) (done : ((ρ.cfg t).status (e ⟨0,hR.1⟩)).isDone = true) (p : G.Port) :
    (ρ.cfg t).queue p = [] ∧ (ρ.cfg t).transit p = [] := by
  have h := traffic hR b ρ t; rw [if_pos done] at h
  have le := (Finset.single_le_sum (f := fun q => ((ρ.cfg t).queue q).length + ((ρ.cfg t).transit q).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans h
  constructor <;> apply List.length_eq_zero_iff.mp <;> omega

end EulerianLE.Supplement.RingTraffic

namespace EulerianLE.Supplement.RingFirst
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

/-- The first pulse over this edge was sent at this endpoint. -/
def First (ρ : Run P tag) (p : G.Port) := ∃ t, 0 < (ρ.cfg t).sent p ∧ (ρ.cfg t).sent (G.link p) = 0

theorem opposite {ρ : Run P tag} {p : G.Port} (out : First ρ p) : ¬ First ρ (G.link p) := by
  obtain ⟨t,ht,zt⟩ := out; rintro ⟨u,hu,zu⟩; rw [G.link_involutive] at zu
  rcases le_total t u with le|le
  · have := QuietExit.sentMono ρ le p; omega
  · have := QuietExit.sentMono ρ le (G.link p); omega

theorem incoming (ρ : Run P tag) (t : ℕ) (p : G.Port) (z : (ρ.cfg t).sent p = 0) (h : 0 < (ρ.cfg t).consumed p) : First ρ (G.link p) := by
  refine ⟨t,?_,by rwa [G.link_involutive]⟩
  have := PulseAccounting.ledger ρ t p; omega

private theorem step {c z : Config G P} {ev} (legal : c.step tag ev = some z) (p : G.Port) :
    c.consumed p ≤ z.consumed p ∧ (c.sent p ≠ z.sent p → z.transit (G.link p) ≠ []) := by
  cases ev <;> simp only [Config.step] at legal <;> repeat' split at legal
  all_goals first | contradiction | (cases legal; simp [Function.update_apply])
  all_goals repeat' split
  all_goals simp_all <;> grind

variable {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool)
    (ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _))

/-- When a send puts a pulse in flight on the opposite port, no pulse can
remain at the sender's own port. This includes edges that are self-loops. -/
private theorem alone (t : ℕ) (p : G.Port) (busy : (ρ.cfg t).transit (G.link p) ≠ []) :
    ((ρ.cfg t).queue p).length + ((ρ.cfg t).transit p).length = 0 := by
  let f (q : G.Port) := ((ρ.cfg t).queue q).length + ((ρ.cfg t).transit q).length
  have sub : ({G.link p,p} : Finset G.Port) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (G.link_ne p)] at h
  have room : (∑ q, f q) ≤ 1 := (RingTraffic.traffic hR b ρ t).trans (by split <;> decide)
  have pos : 0 < f (G.link p) := by
    have l := List.length_pos_iff.mpr busy; unfold f; omega
  change f p = 0; omega

theorem outgoing (t : ℕ) (p : G.Port) (sent : 0 < (ρ.cfg t).sent p) (zero : (ρ.cfg t).consumed p = 0) : First ρ p := by
  induction t with
  | zero => simp [ρ.start,Config.init] at sent
  | succ t ih =>
    have h := ρ.next t; cases he : ρ.ev t with
    | none => rw [he] at h; rw [h.1] at sent zero; exact ih sent zero
    | some ev =>
      rw [he] at h
      obtain ⟨le,new⟩ := step (tag := stdTag _) (ev := ev) (c := ρ.cfg t) (z := ρ.cfg (t+1)) h p
      by_cases eq : (ρ.cfg t).sent p = (ρ.cfg (t+1)).sent p
      · exact ih (by omega) (by omega)
      · have z := alone hR b ρ (t+1) p (new eq)
        have bal := PulseAccounting.ledger ρ (t+1) p
        exact ⟨t+1,sent,by omega⟩

end EulerianLE.Supplement.RingFirst

namespace EulerianLE.Supplement.RingScan
open RingLocalCounts RingFirst

/-- Each Boolean is true when the first pulse over the indicated physical
edge was clockwise. A nonempty send history before any receive, or vice
versa, fixes a color even though packets themselves carry no content. -/
def Seen (l r : Bool) (a : Counts) : Prop :=
  (0 < a.cwOut → a.ccwIn = 0 → r = true) ∧ (0 < a.ccwIn → a.cwOut = 0 → r = false) ∧
  (0 < a.ccwOut → a.cwIn = 0 → l = false) ∧ (0 < a.cwIn → a.ccwOut = 0 → l = true)

def Result (root b l r : Bool) (o : OrOut) : Prop :=
  if root then r = (!b) ∧ (if b then o = .one true else if l then o = .zero else o = .one false)
  else r = (l && !b) ∧ (if l && b then o = .one true else o ≠ .one true) ∧ (o = .zero → l = true)

private def keep9 (b l r : Bool) : P9 → Prop
  | .l2 => b = true
  | .l3 => b = true ∧ l = false
  | .l4 | .l5 | .l6 => b = true ∧ l = false ∧ r = false
  | .l8 => b = false
  | .l9 | .l11 | .l16 | .l17 => b = false ∧ r = true
  | .l12 | .l13 | .l14 => b = false ∧ r = true ∧ l = true
  | .l18 | .l19 => b = false ∧ r = true ∧ l = false

private def keep10 (b l r : Bool) : P10 → Prop
  | .l1 | .l3 | .l21 => True
  | .l5 => b = false ∧ l = true
  | .l6 | .l8 | .l9 | .l10 | .l12 | .l13 | .l14 => b = false ∧ l = true ∧ r = true
  | .l16 | .l17 => b = true ∧ l = true
  | .l18 | .l19 => b = true ∧ l = true ∧ r = false
  | .l22 => r = false
  | .l23 | .l24 | .l25 => l = false ∧ r = false

variable {d : ℕ} {p : NodeProg d OrOut}
private def Safe (k : p.State → Prop) (f : OrOut → Prop) (ins : Instr d p.State OrOut) : Prop :=
  match ins with
  | .send _ n | .tau n => k n
  | .complete o => f o
  | .test _ fl sc => (∀ n ∈ fl, k n) ∧ ∀ j i, k (sc j i)

/-- Destinations are tested against the physical first-use history, so an
impossible combination of colors has no successor obligation. -/
private def Cert (p : NodeProg d OrOut) (m : p.State → Counts) (k : p.State → Prop) (b l r root : Bool) :=
  let valid := fun s => Seen l r (m s) → k s
  valid p.init ∧ ∀ s, k s → Safe (p := p) valid (Result root b l r) (p.step s)

set_option maxHeartbeats 900000 in
private theorem cert9 (cw ccw : Fin d) (b l r : Bool) :
    Cert (program9 cw ccw b) a9 (keep9 b l r) b l r true := by
  constructor
  · cases b <;> simp [program9,keep9]
  · intro s; change P9 at s; cases s <;>
      simp [program9,Safe,keep9,Result,Seen,a9,finalCounts,RingLocalCounts.empty]
    all_goals repeat' first | apply And.intro | (intro h) | (split)
    all_goals first | contradiction | (simp_all <;> grind)

set_option maxHeartbeats 1200000 in
private theorem cert10 (cw ccw : Fin d) (b l r : Bool) :
    Cert (program10 cw ccw b) a10 (keep10 b l r) b l r false := by
  constructor
  · simp [program10,keep10]
  · intro s; change P10 at s; cases s <;>
      simp [program10,Safe,keep10,Result,Seen,a10,finalCounts,RingLocalCounts.empty]
    all_goals repeat' first | apply And.intro | (intro h) | (split)
    all_goals first | contradiction | (simp_all <;> grind)

def Good (p : NodeProg d OrOut) (cw ccw : Fin d) (b l r root : Bool) : Prop :=
  ∃ (m : p.State → Counts) (k : p.State → Prop), Cert p m k b l r root ∧
    ∀ c : LConfig p, LReach p c → Holds cw ccw m c

private def Inv (p : NodeProg d OrOut) (k : p.State → Prop) (f : OrOut → Prop) : Status p.State OrOut → Prop
  | .asleep => True | .running s => k s | .completed o => f o

variable {G : Network} {P : ∀ v, NodeProg (G.deg v) OrOut} {tag : Tag P}

private theorem preserve {c z : Config G P} {ev : Event G} (step : c.step tag ev = some z)
    (v : G.V) (k valid : (P v).State → Prop) (f : OrOut → Prop)
    (init : valid (P v).init) (succ : ∀ s, k s → Safe (p := P v) valid f ((P v).step s))
    (ih : Inv (P v) k f (c.status v)) : Inv (P v) k f (z.status v) ∨ Inv (P v) valid f (z.status v) := by
  by_cases hv : v = LocalHistory.site ev
  · subst v; cases ev with
    | deliver q =>
      left; simp only [Config.step] at step; repeat' split at step
      all_goals first | contradiction | (cases step; exact ih)
    | wake v =>
      right; cases hs : c.status v <;> simp [Config.step,hs] at step
      obtain ⟨_,rfl⟩ := step; simpa [Inv,LocalHistory.site] using init
    | op v =>
      right; simp only [LocalHistory.site] at *
      cases hs : c.status v with
      | asleep | completed => simp [Config.step,hs] at step
      | running s =>
        rw [hs] at ih; have ok := succ s ih
        cases hi : (P v).step s with
        | tau | send | complete =>
          simp [Config.step,hs,hi] at step; subst z; simpa [Inv,hi,Safe] using ok
        | test gs fl sc =>
          rw [hi] at ok; cases hf : fireFrom (c.lens v) gs 0 with
          | none => cases fl with
            | none => simp [Config.step,hs,hi,hf] at step
            | some n => simp [Config.step,hs,hi,hf] at step; subst z; simpa [Inv] using ok.1 n (by simp)
          | some a =>
            obtain ⟨j,g,i⟩ := a
            cases ht : g.take <;> simp [Config.step,hs,hi,hf,ht] at step <;> subst z <;> simpa [Inv] using ok.2 j i
  · left; have h := congrArg LConfig.status (LocalHistory.away ev step v hv (fun _ => 0))
    change z.status v = c.status v at h; rwa [h]

theorem output (ρ : Run P tag) (v : G.V) (cw ccw : Fin (G.deg v)) (b l r root : Bool)
    (good : Good (P v) cw ccw b l r root)
    (seen : ∀ t, Seen l r ⟨(ρ.cfg t).sent ⟨v,cw⟩,(ρ.cfg t).sent ⟨v,ccw⟩,
      (ρ.cfg t).consumed ⟨v,ccw⟩,(ρ.cfg t).consumed ⟨v,cw⟩,.no⟩)
    {o} (done : ρ.CompletesWith v o) : Result root b l r o := by
  obtain ⟨m,k,cert,hist⟩ := good
  have inv (t : ℕ) : Inv (P v) k (Result root b l r) ((ρ.cfg t).status v) := by
    induction t with
    | zero => rw [ρ.start]; exact True.intro
    | succ t ih =>
      have h := ρ.next t; cases he : ρ.ev t with
      | none => rw [he] at h; rwa [h.1]
      | some ev =>
        rw [he] at h
        rcases preserve (c := ρ.cfg t) (z := ρ.cfg (t+1)) (ev := ev) (tag := tag) h v k
          (fun s => Seen l r (m s) → k s) (Result root b l r) cert.1 cert.2 ih with next|next
        · exact next
        cases hs : (ρ.cfg (t+1)).status v with
        | asleep => exact True.intro
        | completed o => rw [hs] at next; exact next
        | running s =>
          rw [hs] at next; change Seen l r (m s) → k s at next; apply next
          obtain ⟨obs,hr⟩ := LocalHistory.reachable ρ (t+1) v
          obtain ⟨s1,s2,r1,r2,_⟩ := hist _ hr
          simp only [LocalHistory.view,hs,ann] at s1 s2 r1 r2
          simpa only [Seen,s1,s2,r1,r2] using seen (t+1)
  obtain ⟨t,ht⟩ := done; have h := inv t; rw [ht] at h; exact h

theorem initGood (cw ccw : Fin d) (ne : cw ≠ ccw) (b l r : Bool) : Good (program9 cw ccw b) cw ccw b l r true :=
  ⟨a9,keep9 b l r,cert9 cw ccw b l r,reach9 cw ccw ne b⟩

theorem partGood (cw ccw : Fin d) (ne : cw ≠ ccw) (b l r : Bool) : Good (program10 cw ccw b) cw ccw b l r false :=
  ⟨a10,keep10 b l r,cert10 cw ccw b l r,reach10 cw ccw ne b⟩

end EulerianLE.Supplement.RingScan

namespace EulerianLE.Supplement.RingPrefix
open RingScan

/-- `left i` is the color on the cut just before i. A clockwise scan
starts with the initiator bit and stays clockwise exactly as long as the
prefix is all false. The final cut is the initiator's incoming edge. -/
theorem scan {k : ℕ} (left b : Fin (k+1) → Bool) (o : Fin (k+1) → OrOut)
    (rule : ∀ i, Result (decide (i = 0)) (b i) (left i) (left (finRotate (k+1) i)) (o i))
    (same : ∀ i, o i = .zero ↔ o (finRotate (k+1) i) = .zero) :
    ((∀ i, b i = false) → ∀ i, o i = .zero) ∧
    ((∃ i, b i = true) → ∃ j, b j = true ∧ (∀ i, i < j → b i = false) ∧
      ∀ i, o i = .one (decide (i = j))) := by
  have root : left (finRotate (k+1) 0) = (!b 0) ∧
      (if b 0 then o 0 = .one true else if left 0 then o 0 = .zero else o 0 = .one false) := by
    simpa only [Result,decide_true,if_true] using rule 0
  have rest (i : Fin (k+1)) (hi : i ≠ 0) :
      left (finRotate (k+1) i) = (left i && !b i) ∧
      (if left i && b i then o i = .one true else o i ≠ .one true) ∧ (o i = .zero → left i = true) := by
    simpa only [Result,decide_eq_false hi,Bool.false_eq_true,if_false] using rule i
  have prefixOK (i : Fin (k+1)) : left (finRotate (k+1) i) = true ↔ ∀ j, j ≤ i → b j = false := by
    obtain ⟨a,ha⟩ := i
    induction a with
    | zero =>
      change left (finRotate (k+1) 0) = true ↔ ∀ j, j ≤ 0 → b j = false
      rw [root.1]; simp
    | succ a ih =>
      have lt : a < k := by omega
      have prev := ih (by omega)
      rw [finRotate_of_lt lt] at prev
      have nz : (⟨a+1,ha⟩ : Fin (k+1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      rw [(rest _ nz).1,Bool.and_eq_true,Bool.not_eq_true',prev]
      constructor
      · rintro ⟨early,last⟩ j hj
        rcases eq_or_ne j (⟨a+1,ha⟩ : Fin (k+1)) with h|h
        · rwa [h]
        · apply early
          have less := lt_of_le_of_ne hj h
          change j.val < a+1 at less
          exact Nat.le_of_lt_succ less
      · intro all
        exact ⟨fun j hj => all j (show j.val ≤ a+1 from Nat.le_succ_of_le hj),all _ le_rfl⟩
  have before (i : Fin (k+1)) (ne : i ≠ 0) : left i = true ↔ ∀ j, j < i → b j = false := by
    obtain ⟨a,ha⟩ := i; cases a with
    | zero => exact (ne rfl).elim
    | succ a =>
      have lt : a < k := by omega
      have prev := prefixOK ⟨a,by omega⟩; rw [finRotate_of_lt lt] at prev
      rw [prev]; exact forall_congr' fun j => by rw [Fin.lt_def,Fin.le_def]; simp
  have agree (i : Fin (k+1)) : o i = .zero ↔ o 0 = .zero := by
    obtain ⟨a,ha⟩ := i; induction a with
    | zero => exact Iff.rfl
    | succ a ih =>
      have h := same ⟨a,by omega⟩; rw [finRotate_of_lt (show a < k by omega)] at h
      exact h.symm.trans (ih (by omega))
  have wrap : left 0 = true ↔ ∀ j, b j = false := by
    have h := prefixOK (Fin.last k); rw [finRotate_last] at h
    exact h.trans ⟨fun f j => f j j.le_last,fun f j _ => f j⟩
  constructor
  · intro all i; apply (agree i).mpr
    simpa [all 0,wrap.mpr all] using root.2
  · intro ex
    classical
    let candidates := Finset.univ.filter fun i => b i = true
    have nonempty : candidates.Nonempty := by
      obtain ⟨i,hi⟩ := ex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := candidates.min' nonempty
    have mem : j ∈ Finset.univ.filter (fun i => b i = true) := Finset.min'_mem candidates nonempty
    have yes : b j = true := (Finset.mem_filter.mp mem).2
    have min (i : Fin (k+1)) (hi : b i = true) : j ≤ i := Finset.min'_le candidates i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have early (i : Fin (k+1)) (hi : i < j) : b i = false := by
      cases h : b i with
      | false => rfl
      | true => exact (not_le.mpr hi (min i h)).elim
    refine ⟨j,yes,early,?_⟩
    have back : left 0 = false := by
      cases h : left 0 with
      | false => rfl
      | true => have := wrap.mp h j; simp [yes] at this
    have first : o 0 = .one (decide ((0 : Fin (k+1)) = j)) := by
      by_cases zero : (0 : Fin (k+1)) = j
      · simpa [zero,yes] using root.2
      · have h : b 0 = false := early 0 (lt_of_le_of_ne (Fin.zero_le _) zero)
        simpa [h,back,zero] using root.2
    intro i; by_cases zero : i = 0
    · subst i; exact first
    have out := (rest i zero).2.1
    by_cases eq : i = j
    · subst i; simpa [(before j zero).mpr early,yes] using out
    · have no : (left i && b i) = false := by
        cases hi : b i with
        | false => simp
        | true =>
          have lt := lt_of_le_of_ne (min i hi) (Ne.symm eq)
          cases hc : left i with
          | false => rfl
          | true => have := (before i zero).mp hc j lt; simp [yes] at this
      have nz : o i ≠ .zero := by intro h; have h0 := (agree i).mp h; rw [first] at h0; contradiction
      rw [if_neg (by simp [no])] at out
      cases ho : o i with
      | zero => exact (nz ho).elim
      | one w =>
        cases w with
        | false => rw [decide_eq_false eq]
        | true => exact (out ho).elim

end EulerianLE.Supplement.RingPrefix

namespace EulerianLE.Supplement.RingFinish
open RingTerminalTable RingLocalTerminal RingLocalCounts

/-- All admissible rows send at most two pulses, and every *completed* row
sends exactly two. The bound is needed to form the finite cut alphabet. -/
private theorem rowFacts {r : Row} {q : Prop} [Decidable q] (h : r ∈ (if q then initiator else participant)) :
    r.sendCW ≤ 2 ∧ r.sendCCW ≤ 2 ∧ (r.gate = .done → r.sendCW + r.sendCCW = 2) := by
  by_cases hq : q <;> simp [hq,initiator,participant] at h <;> rcases h with h|h|h|h|h|h <;> subst r <;> decide

private theorem ports {d : ℕ} (two : d=2) (cw ccw i : Fin d) (dist : cw ≠ ccw) : i=cw ∨ i=ccw := by
  subst d; by_contra h
  have ne : cw.val ≠ ccw.val := fun e => dist (Fin.ext e)
  have n1 : i.val ≠ cw.val := fun e => h (.inl (Fin.ext e))
  have n2 : i.val ≠ ccw.val := fun e => h (.inr (Fin.ext e))
  omega

/-- Assemble the local terminal certificates. `x` supplies physical counters
and local queues; the link ledger `balance` already accounts for transit. -/
private theorem closedDone {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (ring : IsOrientedRing G n e cw ccw) {P : ∀ v, NodeProg (G.deg v) OrOut}
    (x : ∀ v, LConfig (P v)) (sent : G.Port → ℕ) (out : ∀ v i, sent ⟨v,i⟩ = (x v).sent i)
    (balance : ∀ v i, sent (G.link ⟨v,i⟩) = (x v).consumed i + (x v).queue i)
    (rows : ∀ v, ∃ r ∈ (if (e.symm v).val=0 then initiator else participant), Fits (cw v) (ccw v) (x v) r) :
    ∀ v, (x v).status.isDone = true := by
  classical
  choose r mem fit using rows
  have facts v := rowFacts (mem v)
  have bound (p : G.Port) : sent p ≤ 2 := by
    obtain ⟨v,i⟩ := p; rw [out]; rcases ports (ring.2.1 v) (cw v) (ccw v) i (ring.2.2.1 v) with h|h
    · rw [h,(fit v).1]; exact (facts v).1
    · rw [h,(fit v).2.1]; exact (facts v).2.1
  let flag (i : Fin n) := !(x (e i)).status.isDone
  have closed : ∀ i, flag i = false := by
    apply RingCut.physical ring sent bound flag; intro i
    apply allowed (cw (e i)) (ccw (e i)) (c := x (e i))
    · exact out _ _
    · exact out _ _
    · exact balance _ _
    · exact balance _ _
    · refine ⟨r (e i),?_,fit (e i)⟩
      simpa only [e.symm_apply_apply] using mem (e i)
  intro v; obtain ⟨i,rfl⟩ := e.surjective v
  simpa [flag] using closed i

private theorem classify {G : Network} {n} (hn : 0 < n) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (b : Fin n → Bool) (v : G.V) (dist : cw v ≠ ccw v) : ∀ c : LConfig (orProtocol G n hn e cw ccw b v),
    LReach _ c → c.status ≠ .asleep → c.enabled = false →
    ∃ r ∈ (if (e.symm v).val=0 then initiator else participant), Fits (cw v) (ccw v) c r := by
  have eq : (e.symm v = ⟨0,hn⟩) ↔ (e.symm v).val = 0 := ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  let Cert (rows : List Row) (p : NodeProg (G.deg v) OrOut) := ∀ c : LConfig p,
    LReach p c → c.status ≠ .asleep → c.enabled = false → ∃ r ∈ rows, Fits (cw v) (ccw v) c r
  change Cert (if (e.symm v).val = 0 then initiator else participant) (orProtocol G n hn e cw ccw b v)
  by_cases hv : (e.symm v).val = 0
  · have hp : orProtocol G n hn e cw ccw b v = program9 (cw v) (ccw v) (b (e.symm v)) := if_pos (eq.mpr hv)
    rw [if_pos hv,hp]
    exact terminal9 (cw v) (ccw v) dist (b (e.symm v))
  · have hp : orProtocol G n hn e cw ccw b v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg (fun h => hv (eq.mp h))
    rw [if_neg hv,hp]
    exact terminal10 (cw v) (ccw v) dist (b (e.symm v))

private theorem asleepRow {d : ℕ} (cw ccw : Fin d) (ne : cw ≠ ccw) (b : Bool)
    (c : LConfig (program10 cw ccw b)) (hr : LReach _ c) (hs : c.status = .asleep)
    (emptyQ : ∀ i, c.queue i = 0) : ∃ r ∈ participant, Fits cw ccw c r := by
  have h := reach10 cw ccw ne b c hr
  refine ⟨⟨0,0,0,0,.either⟩,by simp [participant],?_⟩
  simpa [Fits,Holds,ann,hs,RingLocalCounts.empty,emptyQ,Status.isDone] using h

variable {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool)
    (ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _))

/-- In either an idle configuration or a quiet one just after v₀ completes,
we can count any sleeping participant with empty queues as a blocked line 1. -/
theorem closed (u : ℕ) (quiet : (ρ.cfg u).Quiet) (arrived : ∀ p, (ρ.cfg u).transit p = [])
    (sleep : ∀ v, (ρ.cfg u).status v = .asleep → v ≠ e ⟨0,hR.1⟩ ∧ ∀ i, (ρ.cfg u).queue ⟨v,i⟩ = []) :
    ∀ v, ((ρ.cfg u).status v).isDone = true := by
  let c := ρ.cfg u
  choose obs reach using LocalHistory.reachable ρ u
  let x (v : G.V) := LocalHistory.view c v (obs v)
  have dis (v : G.V) : (x v).enabled = false := by
    have q : c.enabled v = false := quiet v; cases hs : c.status v with
    | asleep | completed => simp [x,LocalHistory.view,LConfig.enabled,hs]
    | running s => cases hi : (orProtocol G n hR.1 e cw ccw b v).step s <;> simpa [x,LocalHistory.view,LConfig.enabled,Config.enabled,hs,hi] using q
  apply closedDone hR x c.sent (fun _ _ => rfl)
  · intro v i; have h := PulseAccounting.ledger ρ u ⟨v,i⟩
    change (ρ.cfg u).sent (G.link ⟨v,i⟩) = (ρ.cfg u).consumed ⟨v,i⟩ + ((ρ.cfg u).queue ⟨v,i⟩).length
    simpa only [arrived,List.length_nil,Nat.add_zero] using h.symm
  · intro v; by_cases asleep : (ρ.cfg u).status v = .asleep
    · obtain ⟨ne,q⟩ := sleep v asleep
      have notzero : e.symm v ≠ ⟨0,hR.1⟩ := fun h => ne (e.symm_apply_eq.mp h)
      have nz : (e.symm v).val ≠ 0 := fun h => notzero (Fin.ext h)
      rw [if_neg nz]
      let Cert (p : NodeProg (G.deg v) OrOut) := ∀ y : LConfig p, LReach p y → y.status = .asleep →
        (∀ i, y.queue i = 0) → ∃ r ∈ participant, Fits (cw v) (ccw v) y r
      have cert : Cert (orProtocol G n hR.1 e cw ccw b v) := by
        have eq : orProtocol G n hR.1 e cw ccw b v = program10 (cw v) (ccw v) (b (e.symm v)) := if_neg notzero
        rw [eq]; exact asleepRow (cw v) (ccw v) (hR.2.2.1 v) _
      apply cert (x v) (reach v) asleep; intro i
      change ((ρ.cfg u).queue ⟨v,i⟩).length = 0; rw [q]; rfl
    · exact classify hR.1 e cw ccw b v (hR.2.2.1 v) _ (reach v) asleep (dis v)

theorem allComplete : ∃ u, ∀ v, ((ρ.cfg u).status v).isDone = true := by
  obtain ⟨μ,rank⟩ := RingRank.hasRank G n hR.1 e cw ccw b
  obtain ⟨u,_,heu⟩ := FiniteScheduler.hitsIdle ρ rank 0
  have lu := ρ.next u; rw [heu] at lu; have idle := lu.2
  have quiet : (ρ.cfg u).Quiet := by intro v; simpa [idle] using (SchedulerGate.opPossible (tag := stdTag _) (c := ρ.cfg u) v).symm
  refine ⟨u,closed hR b ρ u quiet ?_ ?_⟩
  · intro p; have h := idle (.deliver p); cases hf : (ρ.cfg u).transit p <;> simp [Config.step,hf,quiet] at h ⊢
  · intro v hs; have h := idle (.wake v); simp [Config.step,hs,quiet] at h

end EulerianLE.Supplement.RingFinish

namespace EulerianLE.Supplement.RingLast
variable {G : Network} {O : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (O v)} {tag : Tag P}

private theorem changed {c z : Config G P} {ev : Event G} {v : G.V}
    (h : c.step tag ev = some z) (diff : (c.status v).isDone ≠ (z.status v).isDone) : ev = .op v := by
  by_cases hv : v = LocalHistory.site ev
  · subst v; cases ev with
    | op => rfl
    | deliver p => simp only [Config.step] at h; repeat' split at h
                   all_goals first | contradiction | (cases h; exact (diff rfl).elim)
    | wake w =>
      cases hs : c.status w <;> simp [Config.step,hs] at h
      obtain ⟨_,rfl⟩ := h; simp [LocalHistory.site,hs,Status.isDone] at diff
  · have a := congrArg LConfig.status (LocalHistory.away ev h v hv (fun _ => 0))
    exact (diff (congrArg Status.isDone a.symm)).elim

private theorem atFinish (ρ : Run P tag) {v : G.V} {t : ℕ} (done : ρ.CompletesAt v t) :
    (ρ.cfg (t+1)).Quiet ∧ ∀ w, w ≠ v → (ρ.cfg (t+1)).status w = (ρ.cfg t).status w := by
  have h := ρ.next t
  have diff : ((ρ.cfg t).status v).isDone ≠ ((ρ.cfg (t+1)).status v).isDone := by rw [done.1,done.2]; decide
  cases he : ρ.ev t with
  | none => rw [he] at h; rw [h.1] at diff; contradiction
  | some ev =>
    rw [he] at h
    have eq := changed (ev := ev) (tag := tag) (c := ρ.cfg t) (z := ρ.cfg (t+1)) h diff
    subst ev
    have away (w : G.V) (ne : w ≠ v) := LocalHistory.away (.op v) (tag := tag) (c := ρ.cfg t) (z := ρ.cfg (t+1)) h w ne (fun _ => 0)
    have fixed (w : G.V) (ne : w ≠ v) : (ρ.cfg (t+1)).status w = (ρ.cfg t).status w := congrArg LConfig.status (away w ne)
    refine ⟨?_,fixed⟩
    intro w; by_cases ne : w = v
    · subst w; have hd := done.2
      cases hs : (ρ.cfg (t+1)).status v <;> simp [hs,Status.isDone,Config.enabled] at hd ⊢
    · have q : (ρ.cfg (t+1)).lens w = (ρ.cfg t).lens w := congrArg LConfig.queue (away w ne)
      simp only [Config.enabled,fixed w ne,q]
      change (ρ.cfg t).enabled w = false
      cases hw : (ρ.cfg t).enabled w with
      | false => rfl
      | true => have hv := SchedulerGate.nextOp ρ t w hw; simp [he,Ne.symm ne] at hv

private theorem earliest (ρ : Run P tag) (v : G.V) (ex : ∃ u, ((ρ.cfg u).status v).isDone = true) :
    ∃ t, ρ.CompletesAt v t ∧ ∀ u, ((ρ.cfg u).status v).isDone = true → t < u := by
  have first := Nat.find_spec ex
  cases h : Nat.find ex with
  | zero => rw [h,ρ.start] at first; contradiction
  | succ t =>
    refine ⟨t,⟨?_,by rw [← h]; exact first⟩,?_⟩
    · have neg := Nat.find_min ex (show t < Nat.find ex by omega); simpa using neg
    · intro u hu; have le := Nat.find_min' ex hu; omega

variable {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool)
    (ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _))

theorem last (w : G.V) (ne : w ≠ e ⟨0,hR.1⟩) : ∃ tw, ρ.CompletesAt w tw ∧
    ∀ t₀, ρ.CompletesAt (e ⟨0,hR.1⟩) t₀ → tw < t₀ := by
  obtain ⟨t,all⟩ := RingFinish.allComplete hR b ρ
  obtain ⟨tw,hw,lt⟩ := earliest ρ w ⟨t,all w⟩
  refine ⟨tw,hw,?_⟩; intro u hu
  obtain ⟨quiet,fixed⟩ := atFinish ρ hu
  have empty := RingTraffic.emptyAfter hR b ρ (u+1) hu.2
  have finished := RingFinish.closed hR b ρ (u+1) quiet (fun p => (empty p).2) (by
    intro v hs; refine ⟨?_,fun i => (empty ⟨v,i⟩).1⟩
    rintro rfl; have hd := hu.2; rw [hs] at hd; contradiction)
  apply lt; rw [← fixed w ne]; exact finished w

theorem quiescent : ρ.Quiescent := by
  obtain ⟨T,done⟩ := RingFinish.allComplete hR b ρ
  intro v t h i k
  let u := max T (max (t+1) k)
  have later : t+1 ≤ u := by unfold u; omega
  have root : ((ρ.cfg u).status (e ⟨0,hR.1⟩)).isDone = true := by
    have h0 := done (e ⟨0,hR.1⟩)
    cases hs : (ρ.cfg T).status (e ⟨0,hR.1⟩) with
    | asleep | running => simp [hs,Status.isDone] at h0
    | completed o => rw [(QuietExit.frozen ρ (show T ≤ u by unfold u; omega) hs).1]; rfl
  have a := RingTraffic.emptyAfter hR b ρ u root ⟨v,i⟩
  have l := PulseAccounting.ledger ρ u ⟨v,i⟩
  rw [a.1,a.2] at l
  have hd := h.2
  cases hs : (ρ.cfg (t+1)).status v with
  | asleep | running => simp [hs,Status.isDone] at hd
  | completed o =>
    rw [← (QuietExit.frozen ρ later hs).2 i]
    apply (QuietExit.sentMono ρ (show k ≤ u by unfold u; omega) _).trans
    simpa using l.symm.le

end EulerianLE.Supplement.RingLast

namespace EulerianLE.Supplement.RingThirtyEight
open RingLocalCounts RingFirst RingScan

private theorem agreement {d : ℕ} {p : NodeProg d OrOut} {cw ccw : Fin d} {b l r root : Bool}
    (good : Good p cw ccw b l r root) {c : LConfig p} (reach : LReach p c) {o : OrOut}
    (hs : c.status = .completed o) : (o = .zero ↔ c.sent cw = 2) ∧ (o = .zero ↔ c.consumed ccw = 2) := by
  obtain ⟨m,k,_,hist⟩ := good
  obtain ⟨s,_,u,_,_⟩ := hist _ reach; rw [s,u,hs]; cases o <;> simp [ann,finalCounts]

variable {G : Network} {n : ℕ} {e : Fin n ≃ G.V} {cw ccw : ∀ v, Fin (G.deg v)}
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool)
    (ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _))

private theorem goodAt (i : Fin n) (l r : Bool) :
    Good (orProtocol G n hR.1 e cw ccw b (e i)) (cw (e i)) (ccw (e i)) (b i) l r (decide (i = ⟨0,hR.1⟩)) := by
  by_cases hi : i = ⟨0,hR.1⟩
  · have eq : orProtocol G n hR.1 e cw ccw b (e i) = program9 (cw (e i)) (ccw (e i)) (b (e.symm (e i))) :=
      if_pos ((e.symm_apply_apply i).trans hi)
    rw [eq,e.symm_apply_apply,decide_eq_true hi]; exact initGood _ _ (hR.2.2.1 _) _ _ _
  · have eq : orProtocol G n hR.1 e cw ccw b (e i) = program10 (cw (e i)) (ccw (e i)) (b (e.symm (e i))) :=
      if_neg (fun h => hi ((e.symm_apply_apply i).symm.trans h))
    rw [eq,e.symm_apply_apply,decide_eq_false hi]; exact partGood _ _ (hR.2.2.1 _) _ _ _

/-- The first-use direction is indexed by a physical port, so it is unambiguous
also on a loop and on two parallel edges. -/
private theorem firstUse (v : G.V) (l r : Bool)
    (left : l = true ↔ First ρ (G.link ⟨v,ccw v⟩)) (right : r = true ↔ First ρ ⟨v,cw v⟩) (t : ℕ) :
    Seen l r ⟨(ρ.cfg t).sent ⟨v,cw v⟩,(ρ.cfg t).sent ⟨v,ccw v⟩,
      (ρ.cfg t).consumed ⟨v,ccw v⟩,(ρ.cfg t).consumed ⟨v,cw v⟩,.no⟩ := by
  refine ⟨fun h z => right.mpr (outgoing hR b ρ t _ h z),?_,?_,fun h z => left.mpr (incoming ρ t _ z h)⟩
  · intro h z; have no : r ≠ true := fun a => opposite (right.mp a) (incoming ρ t _ z h)
    simpa using no
  · intro h z; have no : l ≠ true := fun a => opposite (outgoing hR b ρ t _ h z) (left.mp a)
    simpa using no

private theorem outputs :
    ((∀ i, b i = false) → ∀ i, ρ.CompletesWith (e i) .zero) ∧
    ((∃ i, b i = true) → ∃ j, b j = true ∧ (∀ i, i < j → b i = false) ∧
      ∀ i, ρ.CompletesWith (e i) (.one (decide (i = j)))) := by
  classical
  obtain ⟨t,done⟩ := RingFinish.allComplete hR b ρ
  have ex (i : Fin n) : ∃ o, (ρ.cfg t).status (e i) = .completed o := by
    have d := done (e i)
    cases hs : (ρ.cfg t).status (e i) with
    | asleep | running => simp [hs,Status.isDone] at d
    | completed o => exact ⟨o,rfl⟩
  choose o ho using ex
  let left (i : Fin n) := decide (First ρ (G.link ⟨e i,ccw (e i)⟩))
  have rule (i : Fin n) : Result (decide (i = ⟨0,hR.1⟩)) (b i) (left i) (left (finRotate n i)) (o i) := by
    apply output ρ (e i) (cw (e i)) (ccw (e i)) _ _ _ _ (goodAt hR b i _ _) _ ⟨t,ho i⟩
    apply firstUse hR b ρ (e i)
    · simp only [left,decide_eq_true_eq]
    · unfold left; rw [← hR.2.2.2 i,G.link_involutive,decide_eq_true_eq]
  have zero (i : Fin n) : (o i = .zero ↔ (ρ.cfg t).sent ⟨e i,cw (e i)⟩ = 2) ∧
      (o i = .zero ↔ (ρ.cfg t).consumed ⟨e i,ccw (e i)⟩ = 2) := by
    obtain ⟨obs,hr⟩ := LocalHistory.reachable ρ t (e i)
    exact agreement (goodAt hR b i false false) hr (ho i)
  have same (i : Fin n) : o i = .zero ↔ o (finRotate n i) = .zero := by
    rw [(zero i).1,(zero _).2]
    let p : G.Port := ⟨e (finRotate n i),ccw (e (finRotate n i))⟩
    have link : G.link p = ⟨e i,cw (e i)⟩ := by unfold p; rw [← hR.2.2.2 i,G.link_involutive]
    have z := RingTraffic.emptyAfter hR b ρ t (done _) p
    have h := PulseAccounting.ledger ρ t p; rw [link,z.1,z.2] at h
    change (ρ.cfg t).sent ⟨e i,cw (e i)⟩ = 2 ↔ (ρ.cfg t).consumed p = 2
    simp only [List.length_nil,Nat.add_zero] at h; rw [h]
  have cert : ((∀ i, b i = false) → ∀ i, o i = .zero) ∧
      ((∃ i, b i = true) → ∃ j, b j = true ∧ (∀ i, i < j → b i = false) ∧ ∀ i, o i = .one (decide (i = j))) := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ hR.1).elim
    | succ k => exact RingPrefix.scan left b o rule same
  constructor
  · intro all i; exact ⟨t,by rw [ho,cert.1 all]⟩
  · intro any; obtain ⟨j,yes,early,answer⟩ := cert.2 any
    exact ⟨j,yes,early,fun i => ⟨t,by rw [ho,answer]⟩⟩

theorem correctness (G : Network) (n : ℕ) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool) :
    (∃ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ) ∧
    ∀ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ →
      ρ.Quiescent ∧
      (∀ w, w ≠ e ⟨0, hR.1⟩ → ∃ tw, ρ.CompletesAt w tw ∧
        ∀ t₀, ρ.CompletesAt (e ⟨0, hR.1⟩) t₀ → tw < t₀) ∧
      ((∀ i, b i = false) → ∀ i, ρ.CompletesWith (e i) .zero) ∧
      ((∃ i, b i = true) → ∃ j, b j = true ∧ (∀ i, i < j → b i = false) ∧
        ∀ i, ρ.CompletesWith (e i) (.one (decide (i = j)))) := by
  refine ⟨RingRank.fairRun G n hR.1 e cw ccw b,?_⟩
  intro run _
  exact ⟨RingLast.quiescent hR b run,RingLast.last hR b run,outputs hR b run⟩

end EulerianLE.Supplement.RingThirtyEight

open EulerianLE EulerianLE.Supplement

theorem solution (G : Network) (n : ℕ) (e : Fin n ≃ G.V) (cw ccw : ∀ v, Fin (G.deg v))
    (hR : IsOrientedRing G n e cw ccw) (b : Fin n → Bool) :
    (∃ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ) ∧
    ∀ ρ : Run (orProtocol G n hR.1 e cw ccw b) (stdTag _), IsFair ρ →
      ρ.Quiescent ∧
      (∀ w, w ≠ e ⟨0, hR.1⟩ → ∃ tw, ρ.CompletesAt w tw ∧
        ∀ t₀, ρ.CompletesAt (e ⟨0, hR.1⟩) t₀ → tw < t₀) ∧
      ((∀ i, b i = false) → ∀ i, ρ.CompletesWith (e i) .zero) ∧
      ((∃ i, b i = true) → ∃ j, b j = true ∧ (∀ i, i < j → b i = false) ∧
        ∀ i, ρ.CompletesWith (e i) (.one (decide (i = j)))) := RingThirtyEight.correctness G n e cw ccw hR b
