-- Prove2me | Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore
-- name    : NodeStableProj_Main_ReleaseProgCore
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:44:18.282221+00:00
-- url     : https://prove2.me/theorems/205433c8-20b1-53bf-8831-6d0f7a08fe96
-- title:
--   Real-RAM code of the projection program (Lemma B.1), its tape-driven abstract algorithm, and run predicates
-- statement:
--   Definitions used to prove the program part of Theorem 3.5. The machine is the unit-cost randomized real RAM of the mission's `Machine` definitions.
--
--   **Abstract algorithm.** A state `AS` records, per vertex `u`, a noise value `e u`, a count `c u`, a flag `f u` and a local time `s u`; a list `H` of accepted edges; a bit `a` (whether the edge being processed was accepted); and a bit `bad` (the fallback test has fired). `trun D Dh τ ε t ops i σ` applies the operations of `ops` in order, the `k`-th one reading the tape value `t (i+k)`:
--
--   - `eta u` sets `e u` to the inverse-transform Laplace sample `lapInv (2/ε)` of the tape value and `s u := 1`;
--   - `skip u r` makes one test of detector `u` covering `L = r − s u` local steps and sets `s u := r`;
--   - `procA u v` first records whether both flags of `u` and `v` are down (appending `(u,v)` to `H` if so), then makes a test of `u` with increment 1 or 0 accordingly and `L = 1`; `procB v` does the same for `v` with the recorded bit.
--
--   A test with increment `a` and length `L` does nothing to count, flag and `bad` if the flag is already up (local time is still updated). Otherwise it adds `a` to the count, raises the flag exactly when the tape value is at most `1 − (1−p)^L` (computed as `1 − exp(L·log(1−p))`), where `p = p0val τ ε (e u) (new count)` is the upper tail at `τ + e u − count` of the Laplace law of scale `4/ε`, and sets `bad` if the flag rose with count below `D` or the flag stayed down with count at least `Dh`. `aops n l` is the operation list of Algorithm 5 on vertex set `{1,…,n}` and edge list `l`: `eta` on every vertex; for each edge `(u,v)`: `skip u (v−1)`, `skip v u`, `procA u v`, `procB v`; finally `skip u n` on every vertex. `greedy Dh l` scans `l` and keeps an edge when both endpoints currently have degree below `Dh`; `Fg Dh` is the corresponding fallback rule on graphs (edges in lexicographic order), and `outE Dh l σ` is the greedy edge set if `σ.bad` and the set of edges of `σ.H` otherwise (`outO` wraps it as a program output).
--
--   **Code.** Instruction lists with jump targets relative to a given start address: `prologue`, `etaLoop`, `edgeLoop`, `finLoop`, `greedyLoop` and their bodies (`prog`, `mainB K`: the projection program for a sorted edge list on vertex set `{1,…,n}`, placed at address `K`); `sortB` (bottom-up merge sort of integer pairs, two memory cells each), `normB` (replace each pair by (min, max)), `copyB`, `resetB`, `preB` (normalise and sort the edge list of the input in place) and `progG = preB ++ mainB 109`.
--
--   **Predicates.** `mk pc R Pt M I cur` is the non-halted state with program counter `pc`, real registers `R`, pointer registers `Pt`, real memory `M`, integer memory `I` and tape cursor `cur`. `At P pc code` says that `P` contains `code` starting at position `pc`. `To P t k s Q` says that some state satisfying `Q` is reached from `s` after at most `k` steps of `P` on tape `t`. `Arr I a l`: the pairs of `l` occupy consecutive cells of `I` from address `a`, two each. `Srt l`: `l` is non-decreasing in the lexicographic order `leP`. `Fr a b`: pointer files `a` and `b` agree outside the register list `used` of the sort. `cells D Dh n vs l` is the list `[D, Dh, n, |l|, vs…, endpoints of l…]`, `I0f L` the integer memory holding `L` from cell 0 (zero elsewhere), `M0f ε` the real memory with `ε` in cell 0, and `Agree D Dh n vs l I` says that `I` coincides with `I0f (cells …)` on all addresses up to `4+n+2|l|`. `MPost' Dh n l I σ st`: `st` is halted, pointer register 1 holds `4+n+2|l|`, the cells `0 ≤ z < 4+n+2|l|` agree with `I`, and at that address is stored a list `H` (length, then pairs) whose set of unordered pairs is `outE Dh l σ`, where `H` is `σ.H` or the greedy list.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent
import Definitions.hex_a7.hex_25.Def_NodeStableProj_Main_FastForward
import Definitions.hex_7a.hex_e6.Def_NodeStableProj_Main_Machine

/-! The projection program on the real RAM used for Theorem 3.5: its instruction lists
(merge sort, edge normalisation, Algorithm 1 with lazy noise, greedy fallback), the tape-driven
abstract algorithm (`trun`) that the program computes, and the predicates (`mk`, `To`, `At`) in
which run specifications are phrased. -/

set_option linter.unusedVariables false

section
namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main

structure AS where
  e : ℕ → ℝ
  c : ℕ → ℕ
  f : ℕ → Bool
  s : ℕ → ℕ
  H : List (ℕ × ℕ)
  a : Bool
  bad : Bool

def AS.init : AS := ⟨fun _ => 0, fun _ => 0, fun _ => false, fun _ => 0, [], false, false⟩

noncomputable def p0val (τ ε η : ℝ) (c : ℕ) : ℝ :=
  if 0 ≤ τ + η - c then Real.exp (-((τ + η - c) * (ε / 4))) / 2
  else 1 - Real.exp ((τ + η - c) * (ε / 4)) / 2

noncomputable def qval (p : ℝ) (L : ℕ) : ℝ := 1 - Real.exp ((L : ℝ) * Real.log (1 - p))

def br (D Dh u a : ℕ) (b : Bool) (σ : AS) : AS :=
  if σ.f u then σ else
    { σ with
      c := Function.update σ.c u (σ.c u + a)
      f := Function.update σ.f u b
      bad := σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a)) }

noncomputable def gstep (D Dh : ℕ) (τ ε : ℝ) (u a L s' : ℕ) (x : ℝ) (σ : AS) : AS :=
  br D Dh u a (decide (x ≤ qval (p0val τ ε (σ.e u) (σ.c u + a)) L))
    { σ with s := Function.update σ.s u s' }

def pre (u v : ℕ) (σ : AS) : AS :=
  { σ with a := !σ.f u && !σ.f v
           H := if (!σ.f u && !σ.f v) then σ.H ++ [(u, v)] else σ.H }

def aval (σ : AS) : ℕ := if σ.a then 1 else 0

inductive AOp
  | eta (u : ℕ)
  | skip (u r : ℕ)
  | procA (u v : ℕ)
  | procB (v : ℕ)

def AOp.vtx : AOp → ℕ
  | .eta u => u
  | .skip u _ => u
  | .procA u _ => u
  | .procB v => v

def setEta (u : ℕ) (η : ℝ) (σ : AS) : AS :=
  { σ with e := Function.update σ.e u η, s := Function.update σ.s u 1 }

noncomputable def tstep (D Dh : ℕ) (τ ε : ℝ) : AOp → ℝ → AS → AS
  | .eta u, x, σ => setEta u (lapInv (2 / ε) x) σ
  | .skip u r, x, σ => gstep D Dh τ ε u 0 (r - σ.s u) r x σ
  | .procA u v, x, σ => gstep D Dh τ ε u (aval (pre u v σ)) 1 (σ.s u + 1) x (pre u v σ)
  | .procB v, x, σ => gstep D Dh τ ε v (aval σ) 1 (σ.s v + 1) x σ

noncomputable def trun (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) :
    List AOp → ℕ → AS → AS
  | [], _, σ => σ
  | o :: os, i, σ => trun D Dh τ ε t os (i + 1) (tstep D Dh τ ε o (t i) σ)

def edgeOps (p : ℕ × ℕ) : List AOp :=
  [.skip p.1 (p.2 - 1), .skip p.2 p.1, .procA p.1 p.2, .procB p.2]

def aops (n : ℕ) (l : List (ℕ × ℕ)) : List AOp :=
  (List.range' 1 n).map AOp.eta ++ (l.flatMap edgeOps ++
    (List.range' 1 n).map fun u => AOp.skip u n)

def gstepG (Dh : ℕ) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  if g.1 p.1 < Dh ∧ g.1 p.2 < Dh then
    (Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1), g.2 ++ [p])
  else g

def greedy (Dh : ℕ) (l : List (ℕ × ℕ)) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  l.foldl (gstepG Dh) (fun _ => 0, [])

def toE (l : List (ℕ × ℕ)) : Finset (Sym2 ℕ) := (l.map fun p => s(p.1, p.2)).toFinset

def outE (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : Finset (Sym2 ℕ) :=
  if σ.bad then toE (greedy Dh l).2 else toE σ.H

abbrev c_ (x : SmaleNinth.RAMInstr) : Instr := Instr.core x

noncomputable def gblock (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 16 0 21, .padd 17 16 6, .padd 18 16 7, .istore 18 13,
    .draw 7, .iload 19 16, .padd 19 19 11, .toReal 8 19, c_ (.load 9 10),
    c_ (.add 10 4 9), c_ (.sub 10 10 8), c_ (.mul 11 10 5), c_ (.sub 12 0 10),
    c_ (.jle 12 (pc + 19)),
    .exp 11 11, c_ (.mul 11 11 3), c_ (.sub 13 2 11), c_ (.pjle 0 0 (pc + 22)),
    c_ (.sub 11 0 11), .exp 11 11, c_ (.mul 13 11 3),
    c_ (.sub 11 2 13), .log 11 11, .toReal 14 12, c_ (.mul 11 14 11), .exp 11 11,
    c_ (.sub 15 2 11), .iload 20 17, c_ (.pjle 6 20 (pc + 39)),
    .istore 16 19, c_ (.sub 16 7 15), c_ (.jle 16 (pc + 36)),
    .istore 17 0, c_ (.pjle 3 19 (pc + 38)), c_ (.pjle 0 0 (pc + 39)),
    .istore 17 6, c_ (.pjle 2 19 (pc + 39)),
    c_ (.pset 14 1) ]

noncomputable def skipB (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 28 18, c_ (.pset 12 0),
    c_ (.pset 11 0), c_ (.pjle 13 28 (pc + 8)), .psub 12 13 28 ] ++ gblock (pc + 8)

noncomputable def procBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 13 18, c_ (.pinc 13),
    c_ (.pset 12 1), c_ (.pcopy 11 15) ] ++ gblock (pc + 7)

noncomputable def etaB (pc : ℕ) : List Instr :=
  [ .draw 7, c_ (.sub 16 3 7), c_ (.jle 16 (pc + 7)),
    c_ (.add 17 7 7), .log 17 17, c_ (.mul 11 6 17), c_ (.pjle 0 0 (pc + 12)),
    c_ (.sub 17 2 7), c_ (.add 17 17 17), .log 17 17, c_ (.mul 11 6 17), c_ (.sub 11 0 11),
    c_ (.store 22 11), .pmul 21 8 22, .psub 18 0 21, .padd 18 18 7, .istore 18 6 ]

noncomputable def etaLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 20))] ++ (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def addBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 24, .psub 16 0 21, .padd 17 16 6, .iload 20 17,
    .pmul 21 8 25, .psub 16 0 21, .padd 17 16 6, .iload 19 17,
    c_ (.pset 15 0), c_ (.pjle 6 20 (pc + 18)), c_ (.pjle 6 19 (pc + 18)),
    c_ (.pset 15 1), .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7,
    c_ (.pinc 27), .istore 1 27 ]

noncomputable def edgeBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28, c_ (.pcopy 10 24), .psub 13 25 6 ] ++
  (skipB (pc + 5) ++ ([ c_ (.pcopy 10 25), c_ (.pcopy 13 24) ] ++
  (skipB (pc + 54) ++ (addBk (pc + 101) ++ ([ c_ (.pcopy 10 24) ] ++
  (procBk (pc + 120) ++ ([ c_ (.pcopy 10 25) ] ++ procBk (pc + 167))))))))

noncomputable def edgeLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 216))] ++ (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def finBody (pc : ℕ) : List Instr :=
  [ c_ (.pcopy 10 22), c_ (.pcopy 13 4) ] ++ skipB (pc + 2)

noncomputable def finLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 52))] ++ (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def greedyBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28,
    .pmul 21 8 24, .psub 16 9 21, .iload 20 16,
    .pmul 21 8 25, .psub 17 9 21, .iload 19 17,
    c_ (.pjle 3 20 (pc + 21)), c_ (.pjle 3 19 (pc + 21)),
    .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7, c_ (.pinc 27), .istore 1 27,
    c_ (.pinc 20), .istore 16 20, c_ (.pinc 19), .istore 17 19 ]

def greedyLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 24))] ++ (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def prologue : List Instr :=
  [ c_ (.pset 6 1), c_ (.pset 7 2), c_ (.pset 9 3), c_ (.pset 8 4),
    .iload 2 0, .iload 3 6, .iload 4 7, .iload 5 9,
    c_ (.load 1 0), c_ (.const 2 1), c_ (.const 3 (1 / 2)),
    .padd 28 2 3, .toReal 4 28, c_ (.mul 4 4 3), c_ (.const 17 4), c_ (.div 5 1 17),
    c_ (.const 17 2), c_ (.div 6 17 1),
    .padd 1 8 4, .padd 1 1 5, .padd 1 1 5, .padd 26 1 6, .padd 29 4 6, c_ (.pset 22 1) ]

noncomputable def prog : Program :=
  prologue ++ (etaLoop 24 ++ ([.padd 23 8 4] ++ (edgeLoop 45 ++ ([c_ (.pset 22 1)] ++
  (finLoop 262 ++ ([ c_ (.pjle 14 0 343), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
    .padd 23 8 4 ] ++ (greedyLoop 319 ++ [.halt])))))))

end NodeStableProj.ReleaseProg
end

section
namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

abbrev mk (pc : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ) : State :=
  ⟨⟨pc, R, Pt, M⟩, I, cur, false⟩

def To (P : Program) (t : ℕ → unitInterval) (k : ℕ) (s : State) (Q : State → Prop) : Prop :=
  ∃ n ≤ k, Q ((step P t)^[n] s)

def At (P : Program) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[pc + i]? = some code[i]

def cells (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) : List ℤ :=
  [(D : ℤ), (Dh : ℤ)] ++ ([(n : ℤ), (l.length : ℤ)] ++ (vs.map (fun v => (v : ℤ)) ++
    l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]))

def I0f (L : List ℤ) : ℤ → ℤ := fun z => if 0 ≤ z then L.getD z.toNat 0 else 0

noncomputable def M0f (ε : ℝ) : ℤ → ℝ := fun z => if 0 ≤ z then [ε].getD z.toNat 0 else 0

end NodeStableProj.ReleaseProg
end

section
open MeasureTheory Set
open scoped ENNReal
namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main

noncomputable def Fg (Dh : ℕ) (G : Graph) : Graph :=
  G.withEdges (toE (greedy Dh (lexEdges G)).2)

/-- The output of the abstract algorithm as a program output. -/
def outO (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : EdgeOutput := some (outE Dh l σ)

end NodeStableProj.ReleaseProg
end

section
namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg

def Arr (I : ℤ → ℤ) (a : ℤ) : List (ℤ × ℤ) → Prop
  | [] => True
  | x :: l => I a = x.1 ∧ I (a + 1) = x.2 ∧ Arr I (a + 2) l

def used : List ℕ :=
  [31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63]

/-- Only registers in `used` may have changed. -/
def Fr (a b : ℕ → ℤ) : Prop := ∀ r, r ∉ used → b r = a r

def leP (a b : ℤ × ℤ) : Bool := decide (a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2)

def Srt (l : List (ℤ × ℤ)) : Prop := l.Pairwise (fun a b => leP a b = true)

def takeB (s pc0 : ℕ) : List Instr :=
  [ .iload 60 s, .istore 45 60, .padd 62 s 31, .iload 60 62, .padd 63 45 31, .istore 63 60,
    .padd s s 32, .padd 45 45 32, c_ (.pjle 31 31 pc0) ]

def cmpB (pc0 : ℕ) : List Instr :=
  [ c_ (.pjle 42 41 (pc0 + 14)), c_ (.pjle 44 43 (pc0 + 16)), .iload 60 41, .iload 61 43,
    c_ (.pjle 60 61 (pc0 + 6)), c_ (.pjle 31 31 (pc0 + 25)), c_ (.pjle 61 60 (pc0 + 8)),
    c_ (.pjle 31 31 (pc0 + 16)), .padd 62 41 31, .iload 60 62, .padd 62 43 31, .iload 61 62,
    c_ (.pjle 60 61 (pc0 + 16)), c_ (.pjle 31 31 (pc0 + 25)),
    c_ (.pjle 44 43 (pc0 + 34)), c_ (.pjle 31 31 (pc0 + 25)) ]

def mergeB (pc0 : ℕ) : List Instr := cmpB pc0 ++ (takeB 41 pc0 ++ takeB 43 pc0)

def sortB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 34 35 (pc + 52)), .padd 36 33 34, c_ (.pcopy 45 36), c_ (.pcopy 40 33) ] ++
  ([ c_ (.pjle 36 40 (pc + 49)), c_ (.pcopy 41 40), .padd 42 40 35,
     c_ (.pjle 42 36 (pc + 9)), c_ (.pcopy 42 36), c_ (.pcopy 43 42), .padd 44 42 35,
     c_ (.pjle 44 36 (pc + 13)), c_ (.pcopy 44 36) ] ++
  (mergeB (pc + 13) ++
  [ c_ (.pcopy 40 44), c_ (.pjle 31 31 (pc + 4)), c_ (.pcopy 33 36), .padd 35 35 35,
    c_ (.pjle 31 31 pc) ]))

end NodeStableProj.ReleaseProgG
end

section
namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

def normZ (x : ℤ × ℤ) : ℤ × ℤ := (min x.1 x.2, max x.1 x.2)

def normB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 50 40 (pc + 14)), .iload 60 40, .padd 62 40 31, .iload 61 62, .padd 63 45 31,
    c_ (.pjle 60 61 (pc + 9)), .istore 45 61, .istore 63 60, c_ (.pjle 31 31 (pc + 11)),
    .istore 45 60, .istore 63 61, .padd 40 40 32, .padd 45 45 32, c_ (.pjle 31 31 pc) ]

def copyB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 50 45 (pc + 6)), .iload 60 40, .istore 45 60, .padd 40 40 31, .padd 45 45 31,
    c_ (.pjle 31 31 pc) ]

def resetB (rs : List ℕ) : List Instr := rs.map fun r => c_ (.pset r 0)

def head : List Instr :=
  [ c_ (.pset 31 1), c_ (.pset 32 2), .iload 46 32, c_ (.pset 47 3), .iload 48 47, .padd 34 48 48,
    c_ (.pset 49 4), .padd 40 49 46, c_ (.pcopy 51 40), .padd 50 40 34, .padd 33 50 31,
    c_ (.pcopy 45 33) ]

def preB : List Instr :=
  head ++ (normB 12 ++ ([c_ (.pset 35 2)] ++ (sortB 27 ++
    ([c_ (.pcopy 40 33), c_ (.pcopy 45 51)] ++ (copyB 81 ++ resetB used)))))

noncomputable def mainB (K : ℕ) : List Instr :=
  prologue ++ (etaLoop (K + 24) ++ ([.padd 23 8 4] ++ (edgeLoop (K + 45) ++ ([c_ (.pset 22 1)] ++
  (finLoop (K + 262) ++ ([ c_ (.pjle 14 0 (K + 343)), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
    .padd 23 8 4 ] ++ (greedyLoop (K + 319) ++ [.halt])))))))

/-- Memory `I` agrees with the sorted input up to the output base. -/
def Agree (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (I : ℤ → ℤ) : Prop :=
  ∀ z : ℤ, z ≤ 4 + n + 2 * l.length → I z = I0f (cells D Dh n vs l) z

noncomputable def progG : Program := preB ++ mainB 109

end NodeStableProj.ReleaseProgG
end

section
namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

/-- The final state of the main program: halted, output base in `p[1]`, input cells preserved,
and the output list. -/
def MPost' (Dh n : ℕ) (l : List (ℕ × ℕ)) (I0 : ℤ → ℤ) (σ : AS) (st : State) : Prop :=
  st.halted = true ∧ st.core.ptrs 1 = 4 + n + 2 * l.length ∧
    (∀ z : ℤ, 0 ≤ z → z < 4 + n + 2 * l.length → st.imem z = I0 z) ∧
    ∃ H : List (ℕ × ℕ), st.imem (4 + n + 2 * l.length) = H.length ∧
      (∀ i (h : i < H.length),
        st.imem (4 + n + 2 * l.length + 1 + 2 * i) = (H[i]).1 ∧
        st.imem (4 + n + 2 * l.length + 2 + 2 * i) = (H[i]).2) ∧
      toE H = outE Dh l σ ∧ (H = σ.H ∨ H = (greedy Dh l).2)

end NodeStableProj.ReleaseProgE
end


