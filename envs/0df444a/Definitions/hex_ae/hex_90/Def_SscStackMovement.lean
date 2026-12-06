-- Prove2me | Definitions.hex_ae.hex_90.Def_SscStackMovement
-- name    : SscStackMovement
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.95336+00:00
-- url     : https://prove2.me/theorems/ae9045b0-ec71-5478-8050-5fdefd1219a5
-- title:
--   Single-tape scans, writes and insertions
-- statement:
--   The finite-state machine returns from a chosen tape position and inserts a symbol while preserving the remaining live stack data.

import Definitions.hex_10.hex_46.Def_SscStackMachine

namespace Ssc.StackCode.Physical

variable {k : ℕ} {Q : Type}
variable (P : Program k Q) (N : Numbering k Q)
abbrev State := Label k Q
abbrev SymTape := Turing.Tape Symbol

def onTape (N : Numbering k Q) (s : Label k Q) (t : SymTape) (p : ℤ) : Cfg N.count × ℤ :=
  (⟨N.states s,t⟩,p)

theorem label {s r : Label k Q} {x : Symbol} {a : Turing.TM0.Stmt Symbol}
    (h : transition P s x=some (r,a)) :
    machine P N (N.states s) x=some (N.states r,a) := by simp [machine,h]

theorem move (s r : Label k Q) (T : SymTape) (p : ℤ) (d : Turing.Dir)
    (h : transition P s T.head=some (r,.move d)) :
    advance (machine P N) (onTape N s T p)=some
      (onTape N r (T.move d) (p+match d with | .left => -1 | .right => 1)) := by
  cases d <;> simp [advance,Turing.TM0.step,displacement,onTape,label P N h]

def read (R : List Symbol) := R.headD .blank

theorem head (L R : List Symbol) : (Turing.Tape.mk₂ L R).head=read R := by cases R <;> rfl

theorem leftTape (x : Symbol) (L R : List Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,
    Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

theorem left (s r : Label k Q) (x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : transition P s (read R)=some (r,.move .left)) :
    advance (machine P N) (cfg N s (x::L) R p)=some (cfg N r L (x::R) (p-1)) := by
  simpa [cfg,onTape,Int.sub_eq_add_neg,leftTape] using
    move P N s r (Turing.Tape.mk₂ (x::L) R) p .left (by rwa [head])

theorem right (s r : Label k Q) (x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : transition P s x=some (r,.move .right)) :
    advance (machine P N) (cfg N s L (x::R) p)=some (cfg N r (x::L) R (p+1)) := by
  simp [advance,Turing.TM0.step,displacement,cfg,show (Turing.Tape.mk₂ L (x::R)).head=x by rfl,label P N h]
  rfl

theorem write (s r : Label k Q) (y : Symbol) (L R : List Symbol) (p : ℤ)
    (h : transition P s (read R)=some (r,.write y)) :
    advance (machine P N) (cfg N s L R p)=some (cfg N r L (y::R.tail) p) := by
  simp [advance,Turing.TM0.step,displacement,cfg,head,label P N h]
  cases R <;> rfl

theorem join {q : ℕ} {M : Machine q} {lo hi : ℤ} {x y z : Cfg q × ℤ} {t u : ℕ}
    (a : Segment M lo hi x t y) (b : Segment M lo hi y u z) : Segment M lo hi x (t+u) z := by
  induction a with
  | stop => simpa using b
  | cons bounds step _ ih => simpa [Nat.succ_add] using Segment.cons bounds step (ih b)

theorem backFrom (q : Q) (cap : ℕ) (L R : List Symbol) (s : Label k Q)
    (clean : Symbol.blank∉L) (bound : L.length ≤ cap)
    (h : transition P s (read R)=some (.rewind q,.move .left)) :
    Segment (machine P N) (-1) cap (cfg N s L R L.length) (L.length+2)
      (cfg N (.run q) [] (L.reverse++R) 0) := by
  induction L generalizing s R with
  | nil =>
    let T : SymTape := Turing.Tape.mk₂ [] R
    have hm : transition P s T.head=some (.rewind q,.move .left) := by simpa [T,head] using h
    have toBlank := move P N s (.rewind q) T 0 .left hm
    have blank : (T.move .left).head=.blank := rfl
    have ret := move P N (.rewind q) (.run q) (T.move .left) (-1) .right (by simp [transition,blank])
    have atZero : (-1:ℤ)≤0 ∧ (0:ℤ)≤cap := by omega
    have atBlank : (-1:ℤ)≤ -1 ∧ (-1:ℤ)≤cap := by omega
    simp only [Turing.Tape.move_left_right,Turing.Tape.move_right_left] at ret
    have path := Segment.cons atZero toBlank (Segment.cons atBlank ret
      (Segment.stop _ (show (-1:ℤ)≤(-1+1) ∧ (-1+1:ℤ)≤cap by omega)))
    simpa [T,cfg,onTape] using path
  | cons x xs ih =>
    have hx : x≠.blank := fun e => clean (e ▸ List.mem_cons_self)
    have hc : Symbol.blank∉xs := fun hx => clean (List.mem_cons_of_mem _ hx)
    have hcap : xs.length+1≤cap := by simpa using bound
    have first := left P N s (.rewind q) x xs R (xs.length+1) h
    have tail := ih (x::R) (.rewind q) hc (by omega) (by simp [read,transition,hx])
    have bound' : (-1:ℤ)≤(xs.length:ℤ)+1 ∧ (xs.length:ℤ)+1≤cap := by omega
    have path := Segment.cons bound' first (by simpa using tail)
    simpa [List.reverse_cons,List.append_assoc] using path

theorem returnAt (q : Q) (cap : ℕ) (L R : List Symbol) (clean : Symbol.blank∉L) (bound : L.length≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.stepBack q) L R L.length) (L.length+2)
      (cfg N (.run q) [] (L.reverse++R) 0) :=
  backFrom P N q cap L R (.stepBack q) clean bound rfl

theorem pushAt (q : Q) (cap : ℕ) (a : Symbol) (L R : List Symbol)
    (active : a≠.blank) (lc : Symbol.blank∉L) (rc : Symbol.blank∉R) (bound : L.length+R.length≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.carry a q) L R L.length) (L.length+3*R.length+3)
      (cfg N (.run q) [] (L.reverse++a::R) 0) := by
  induction R generalizing L a with
  | nil =>
    have first := write P N (.carry a q) (.stepBack q) a L [] L.length (by simp [transition,read])
    have ret := returnAt P N q cap L [a] lc (by simpa using bound)
    have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by simp at bound; omega
    simpa using Segment.cons bnd first ret
  | cons x xs ih =>
    have hx : x≠.blank := fun e => rc (e ▸ List.mem_cons_self)
    have hc : Symbol.blank∉xs := fun h => rc (List.mem_cons_of_mem _ h)
    have lca : Symbol.blank∉a::L := by simp [Ne.symm active,lc]
    have hcap : L.length + xs.length + 1 ≤ cap := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
    have w := write P N (.carry a q) (.carryRight x q) a L (x::xs) L.length (by simp [transition,read,hx])
    have m := right P N (.carryRight x q) (.carry x q) a L xs L.length rfl
    have rest := ih x (a::L) hx lca hc (by simp; omega)
    have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by omega
    have path := Segment.cons bnd w (Segment.cons bnd m (by simpa using rest))
    convert path using 1 <;> simp [List.reverse_cons,List.append_assoc] <;> omega

end Ssc.StackCode.Physical


