-- Prove2me | Definitions.hex_39.hex_02.Def_DSubmissionCubeLoopProofs3
-- name    : DSubmissionCubeLoopProofs3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:48:23.82755+00:00
-- url     : https://prove2.me/theorems/3902d86a-be4f-523d-bb6d-8a56d49b4950
-- title:
--   D module Submission.Cube.LoopProofs
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_62.hex_86.Def_DSubmissionCubeDelayedProofs2
import Mathlib.Combinatorics.Colex
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The RAM event loop: per-event contract and the link to the delayed machine

* `body_ok'`: the per-event bill of `Cube.Design.body`, with the stage hypotheses at the
  actual arguments (only the branches selected by the flags), and the corrected constants
  `eventWork'` (the per-rebuild constant of the skeleton's `eventWork`, `40 (n+1)`, is too
  small: one tape entry of `update` costs about `2·|v| + |T| + 30 ≈ 80` units).
* `body_ok_skeleton`: the skeleton statement `Cube.Design.body_ok` with `eventWork'`.
* `pass_trace`: `Cube.Design.pass` is OK along the `stepVal` trace of its event table.
* `pass_cube`: the decoded result of a pass over `Design.table es` is
  `Algebra.runRows Q c es`, from the concrete delayed machine (`Cube.DelayedProofs`). -/

namespace Cube.LoopProofs
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open Cube.Design (Ev St Env PassIn Ctx RowBank stepVal body pass Program)
noncomputable section

/-! ## Generic evaluation lemmas -/

section Eval
variable {r : Port} (h : Handler r)

theorem comp_ok {s t u : Ty} {f : Code false r s t} {g : Code false r t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k + l + 1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem fork_ok {s t u : Ty} {f : Code false r s t} {g : Code false r s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y, z) (k + (l + 1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

theorem id_ok {s : Ty} (x : s.T) (cap : ℕ) :
    ((Code.atom .id : Code false r s s).run h x).OK x 1 cap := Bill.one_ok _ _

theorem afst_ok {s t : Ty} (x : (p s t).T) (cap : ℕ) :
    ((Code.atom .fst : Code false r (p s t) s).run h x).OK x.1 1 cap := Bill.one_ok _ _

theorem asnd_ok {s t : Ty} (x : (p s t).T) (cap : ℕ) :
    ((Code.atom .snd : Code false r (p s t) t).run h x).OK x.2 1 cap := Bill.one_ok _ _

theorem ifz_ok {s t : Ty} {q : Code false r s w} {f g : Code false r s t} {x : s.T} {n : ℕ}
    {y : t.T} {wq wf wg cap : ℕ} (hq : (q.run h x).OK n wq cap)
    (hf : n = 0 → (f.run h x).OK y wf cap) (hg : n ≠ 0 → (g.run h x).OK y wg cap) :
    ((Code.ifz q f g).run h x).OK y (wq + (if n = 0 then wf else wg) + 1) cap := by
  have hb : ((fun z : ℕ => if z = 0 then f.run h x else g.run h x) n).OK y
      (if n = 0 then wf else wg) cap := by
    by_cases hn : n = 0
    · simp only [hn, if_true]; exact hf hn
    · simp only [hn, if_false]; exact hg hn
  exact (hq.pass hb).pay (Nat.zero_le cap)

/-- Wrappers with the same unfolding as the private helpers of `Cube.Design`. -/
def dfst {s x y : Ty} (g : Code false r s (p x y)) : Code false r s x := g.comp (.atom .fst)
def dsnd {s x y : Ty} (g : Code false r s (p x y)) : Code false r s y := g.comp (.atom .snd)
def dlen {s t : Ty} (g : Code false r s (a t)) : Code false r s w := g.comp (.atom .len)
def dget {s t : Ty} (g : Code false r s (a t)) (i : Code false r s w) : Code false r s t :=
  (g.fork i).comp (.atom .look)
def dop {s : Ty} (o : NOp) (x y : Code false r s w) : Code false r s w :=
  (x.fork y).comp (.atom (.int o))
def dlit {s : Ty} (n : ℕ) : Code false r s w := .atom (.lit n)
def ddist {s : Ty} (x y : Code false r s w) : Code false r s w :=
  dop .add (dop .sub x y) (dop .sub y x)
def dbit {s : Ty} (x : Code false r s w) (b : ℕ) : Code false r s w :=
  dop .mod (dop .div x (dlit (2 ^ b))) (dlit 2)
def dup1 {s u t : Ty} (g : Code false r s t) : Code false r (p s u) t := Code.comp (.atom .fst) g
def dupdate {s t : Ty} (T : Code false r s (a t)) (v : Code false r s w) (x : Code false r s t) :
    Code false r s (a t) :=
  .tab (dlen T) (.ifz (ddist (.atom .snd) (dup1 v)) (dup1 x) (dget (dup1 T) (.atom .snd)))

variable {h}

theorem fst_ok {s x y : Ty} {g : Code false r s (p x y)} {X : s.T} {v : (p x y).T} {k cap : ℕ}
    (hg : (g.run h X).OK v k cap) : ((dfst g).run h X).OK v.1 (k + 1 + 1) cap :=
  comp_ok h hg (afst_ok h v cap)

theorem snd_ok {s x y : Ty} {g : Code false r s (p x y)} {X : s.T} {v : (p x y).T} {k cap : ℕ}
    (hg : (g.run h X).OK v k cap) : ((dsnd g).run h X).OK v.2 (k + 1 + 1) cap :=
  comp_ok h hg (asnd_ok h v cap)

theorem len_ok {s t : Ty} {g : Code false r s (a t)} {X : s.T} {T : Tape t.T} {k cap : ℕ}
    (hg : (g.run h X).OK T k cap) (hl : T.len ≤ cap) : ((dlen g).run h X).OK T.len (k + 1 + 1) cap :=
  comp_ok h hg ⟨rfl, le_rfl, hl, trivial⟩

theorem get_ok {s t : Ty} {g : Code false r s (a t)} {i : Code false r s w} {X : s.T}
    {T : Tape t.T} {n k l cap : ℕ} (hg : (g.run h X).OK T k cap) (hi : (i.run h X).OK n l cap) :
    ((dget g i).run h X).OK (T.look n t.blank) (k + (l + 1) + 1 + 1) cap :=
  comp_ok h (fork_ok h hg hi) (Bill.one_ok _ _)

theorem lit_ok {s : Ty} (X : s.T) (n cap : ℕ) (hn : n ≤ cap) :
    ((dlit n : Code false r s w).run h X).OK n 1 cap := ⟨rfl, le_rfl, hn, trivial⟩

theorem up1_ok {s u t : Ty} {g : Code false r s t} {X : (p s u).T} {v : t.T} {k cap : ℕ}
    (hg : (g.run h X.1).OK v k cap) : ((dup1 g : Code false r (p s u) t).run h X).OK v (1 + k + 1) cap :=
  comp_ok h (afst_ok h X cap) hg

def nval : NOp → ℕ → ℕ → ℕ
  | .add, i, j => i + j
  | .sub, i, j => i - j
  | .mul, i, j => i * j
  | .div, i, j => i / j
  | .mod, i, j => i % j
  | .lt, i, j => if i < j then 1 else 0

theorem op_ok {s : Ty} (o : NOp) {x y : Code false r s w} {X : s.T} {i j k l cap : ℕ}
    (hx : (x.run h X).OK i k cap) (hy : (y.run h X).OK j l cap) (hv : nval o i j ≤ cap) :
    ((dop o x y).run h X).OK (nval o i j) (k + (l + 1) + 1 + 1) cap := by
  refine comp_ok h (fork_ok h hx hy) ?_
  cases o <;> exact ⟨rfl, le_rfl, hv, trivial⟩

theorem dist_ok {s : Ty} {x y : Code false r s w} {X : s.T} {i j k l cap : ℕ}
    (hx : (x.run h X).OK i k cap) (hy : (y.run h X).OK j l cap) (hi : i ≤ cap) (hj : j ≤ cap) :
    ((ddist x y).run h X).OK ((i - j) + (j - i)) (2 * k + 2 * l + 15) cap := by
  have h1 := op_ok .sub hx hy (by simp [nval]; omega)
  have h2 := op_ok .sub hy hx (by simp [nval]; omega)
  have h3 := op_ok .add h1 h2 (by simp [nval]; omega)
  exact h3.mono (by omega) le_rfl

theorem bit_ok {s : Ty} {x : Code false r s w} {X : s.T} {i k cap : ℕ} (b : ℕ)
    (hx : (x.run h X).OK i k cap) (hi : i ≤ cap) (hb : 2 ^ b ≤ cap) (h2 : 2 ≤ cap) :
    ((dbit x b).run h X).OK (i / 2 ^ b % 2) (k + 10) cap := by
  have h1 := op_ok .div hx (lit_ok X (2 ^ b) cap hb) (by simp only [nval]; exact (Nat.div_le_self _ _).trans hi)
  have h3 := op_ok .mod h1 (lit_ok X 2 cap h2) (by simp only [nval]; have := Nat.mod_lt (i / 2 ^ b) (show 2 > 0 by omega); omega)
  exact h3.mono (by omega) le_rfl

/-- One tape rebuild: `len T` pointer copies, `x` evaluated only at the matching index. -/
theorem update_ok {s t : Ty} {T : Code false r s (a t)} {v : Code false r s w}
    {x : Code false r s t} {X : s.T} {T0 : Tape t.T} {v0 : ℕ} {x0 : t.T} {wT wv wx cap : ℕ}
    (hT : (T.run h X).OK T0 wT cap) (hv : (v.run h X).OK v0 wv cap)
    (hx : v0 < T0.len → (x.run h X).OK x0 wx cap) (hlen : T0.len ≤ cap) (hv0 : v0 ≤ cap) :
    ((dupdate T v x).run h X).OK (Tape.tab T0.len fun i => if i = v0 then x0 else T0.look i t.blank)
      (wT + wx + 10 + T0.len * (2 * wv + wT + 40)) cap := by
  have hn := len_ok hT hlen
  let W : ℕ → ℕ := fun i => 2 * wv + wT + 30 + (if i = v0 then wx else 0)
  have hb : ∀ i, i < T0.len →
      ((Code.ifz (ddist (.atom .snd) (dup1 v)) (dup1 x) (dget (dup1 T) (.atom .snd))).run h (X, i)).OK
        (if i = v0 then x0 else T0.look i t.blank) (W i) cap := by
    intro i hi
    have hq := dist_ok (asnd_ok h (X, i) cap) (up1_ok (u := w) (X := (X, i)) hv) (by simp; omega) hv0
    have := ifz_ok h hq (f := dup1 x) (g := dget (dup1 T) (.atom .snd))
      (y := if i = v0 then x0 else T0.look i t.blank)
      (fun hz => by
        have hiv : i = v0 := by simp at hz; omega
        rw [if_pos hiv]; exact up1_ok (u := w) (X := (X, i)) (hx (hiv ▸ hi)))
      (fun hz => by
        have hiv : i ≠ v0 := by simp at hz; omega
        rw [if_neg hiv]
        have hg := get_ok (up1_ok (u := w) (X := (X, i)) hT) (asnd_ok (s := s) (t := w) h (X, i) cap)
        exact hg)
    refine this.mono ?_ le_rfl
    simp only [W]
    split_ifs <;> omega
  have ht := Bill.tab_ok W T0.len cap t.blank hlen hb
  have e : (dupdate T v x).run h X = (((dlen T).run h X).pass (fun l => Bill.tab l t.blank
      (fun i => (Code.ifz (ddist (.atom .snd) (dup1 v)) (dup1 x) (dget (dup1 T) (.atom .snd))).run h
        (X, i)))).pay 1 0 := rfl
  rw [e]
  have hall := (hn.pass (f := fun l => Bill.tab l t.blank
      (fun i => (Code.ifz (ddist (.atom .snd) (dup1 v)) (dup1 x) (dget (dup1 T) (.atom .snd))).run h
        (X, i))) ht).pay (t := 1) (Nat.zero_le cap)
  refine hall.mono ?_ le_rfl
  have hsum : ∑ i ∈ range T0.len, (W i + 3) ≤ T0.len * (2 * wv + wT + 33) + wx := by
    have e1 : ∑ i ∈ range T0.len, (W i + 3) =
        ∑ i ∈ range T0.len, (2 * wv + wT + 33) + ∑ i ∈ range T0.len, (if i = v0 then wx else 0) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; simp only [W]; omega
    rw [e1, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_ite_eq']
    split_ifs <;> omega
  nlinarith [hsum]

end Eval

/-! ## The event body -/

variable {Pl C A : Ty}

section Body
variable {r : Port}

def cplan : Code false r (Ctx Pl C A) Pl := dfst (dfst (.atom .fst))
def cevs : Code false r (Ctx Pl C A) (a Ev) := dsnd (dfst (.atom .fst))
def cidx : Code false r (Ctx Pl C A) w := dfst (.atom .snd)
def crows : Code false r (Ctx Pl C A) (a RowBank) := dfst (dsnd (.atom .snd))
def ccaches : Code false r (Ctx Pl C A) (a C) := dfst (dsnd (dsnd (.atom .snd)))
def caccs : Code false r (Ctx Pl C A) (a A) := dsnd (dsnd (dsnd (.atom .snd)))
def cev : Code false r (Ctx Pl C A) Ev := dget cevs cidx
def csrc : Code false r (Ctx Pl C A) w := dfst (dfst cev)
def cdst : Code false r (Ctx Pl C A) w := dsnd (dfst cev)
def csym : Code false r (Ctx Pl C A) w := dfst (dsnd cev)
def cflags : Code false r (Ctx Pl C A) w := dsnd (dsnd cev)

/-- Stage 1: the source cache. -/
def stage1 (prep : Code false r (p Pl RowBank) C) : Code false r (Ctx Pl C A) (a C) :=
  .ifz (dbit cflags 0) ccaches (dupdate ccaches csrc (.comp (.fork cplan (dget crows csrc)) prep))

def L2 {t : Ty} (g : Code false r (Ctx Pl C A) t) : Code false r (p (p (Ctx Pl C A) (a C)) A) t :=
  dup1 (dup1 g)

/-- Stage 2: the event contribution and the new accumulator. -/
def stage2 (mix : Code false r (p (p Pl w) C) A) (add : Code false r (p A A) A) :
    Code false r (p (Ctx Pl C A) (a C)) A :=
  let cnew : Code false r (p (Ctx Pl C A) (a C)) C := dget (.atom .snd) (dup1 csrc)
  let out : Code false r (p (Ctx Pl C A) (a C)) A :=
    .comp (.fork (.fork (dup1 cplan) (dup1 csym)) cnew) mix
  .ifz (dbit (dup1 cflags) 1) (.comp (.fork (dget (dup1 caccs) (dup1 cdst)) out) add) out

/-- Stage 3: write back; finish the destination at dstEnd. -/
def stage3 (fin : Code false r (p Pl (p RowBank A)) RowBank) :
    Code false r (p (p (Ctx Pl C A) (a C)) A) (St C A) :=
  let aNew : Code false r (p (p (Ctx Pl C A) (a C)) A) A := .atom .snd
  let rows' := .ifz (dbit (L2 cflags) 2) (L2 crows)
    (dupdate (L2 crows) (L2 cdst) (.comp (.fork (L2 cplan) (.fork (dget (L2 crows) (L2 cdst)) aNew)) fin))
  .fork rows' (.fork (dsnd (.atom .fst)) (dupdate (L2 caccs) (L2 cdst) aNew))

def cbody (prep : Code false r (p Pl RowBank) C) (mix : Code false r (p (p Pl w) C) A)
    (add : Code false r (p A A) A) (fin : Code false r (p Pl (p RowBank A)) RowBank) :
    Code false r (Ctx Pl C A) (St C A) :=
  (Code.fork (.atom .id) (stage1 prep)).comp
    ((Code.fork (.atom .id) (stage2 mix add)).comp (stage3 fin))

theorem body_eq (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank) :
    body prep mix add fin = cbody prep mix add fin := rfl

end Body

/-! Pieces of `stepVal`. -/

def cachesV (prepV : Pl.T → RowBank.T → C.T) (pl : Pl.T) (e : Ev.T) (s : (St C A).T) : Tape C.T :=
  if e.2.2 % 2 = 0 then s.2.1 else
    Tape.tab s.2.1.len fun v => if v = e.1.1 then prepV pl (s.1.look e.1.1 RowBank.blank)
      else s.2.1.look v C.blank

def outV (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T) (pl : Pl.T) (e : Ev.T)
    (s : (St C A).T) : A.T :=
  mixV pl e.2.1 ((cachesV prepV pl e s).look e.1.1 C.blank)

def accV (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (pl : Pl.T) (e : Ev.T) (s : (St C A).T) : A.T :=
  if e.2.2 / 2 % 2 = 0 then addV (s.2.2.look e.1.2 A.blank) (outV prepV mixV pl e s)
    else outV prepV mixV pl e s

theorem stepVal_eq (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (finV : Pl.T → RowBank.T → A.T → RowBank.T)
    (pl : Pl.T) (e : Ev.T) (s : (St C A).T) :
    stepVal prepV mixV addV finV pl e s =
      ((if e.2.2 / 4 % 2 = 0 then s.1 else
        Tape.tab s.1.len fun v => if v = e.1.2 then
          finV pl (s.1.look e.1.2 RowBank.blank) (accV prepV mixV addV pl e s)
          else s.1.look v RowBank.blank),
        cachesV prepV pl e s,
        Tape.tab s.2.2.len fun v => if v = e.1.2 then accV prepV mixV addV pl e s
          else s.2.2.look v A.blank) := rfl

/-- Corrected per-event bill: `100 (n+1)` per rebuilt tape and `1000` fixed. -/
def eventWork' (n wPrep wMix wAdd wFin : ℕ) (srcStart dstStart dstEnd : Bool) : ℕ :=
  (if srcStart then wPrep + 100 * (n + 1) else 0) + wMix + (if dstStart then 0 else wAdd) +
    100 * (n + 1) + (if dstEnd then wFin + 100 * (n + 1) else 0) + 1000

theorem cevs_ok (h : Handler ChildPort) (x : (PassIn Pl C A).T) (i : ℕ) (s : (St C A).T) (cap : ℕ) :
    ((cevs : Program (Ctx Pl C A) (a Ev)).run h (x, (i, s))).OK x.1.2 5 cap :=
  snd_ok (fst_ok (afst_ok h _ cap))

theorem cidx_ok (h : Handler ChildPort) (x : (PassIn Pl C A).T) (i : ℕ) (s : (St C A).T) (cap : ℕ) :
    ((cidx : Program (Ctx Pl C A) w).run h (x, (i, s))).OK i 3 cap :=
  fst_ok (asnd_ok h _ cap)

section BodyOK
variable (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (finV : Pl.T → RowBank.T → A.T → RowBank.T)
    (h : Handler ChildPort)

/-- The per-event contract, with the stage hypotheses at the actual arguments (the event
entry is named `((src, dst), (j, fl))`). -/
theorem body_ok' (x : (PassIn Pl C A).T) (i : ℕ) (s : (St C A).T) (cap n : ℕ)
    (wPrep wMix wAdd wFin : ℕ) (src dst j fl : ℕ)
    (he : x.1.2.look i Ev.blank = ((src, dst), (j, fl)))
    (hn : s.1.len = n ∧ s.2.1.len = n ∧ s.2.2.len = n)
    (hcap : n + src + dst + j + fl + x.1.2.len + 8 ≤ cap)
    (hprep : fl % 2 = 1 → src < n →
      (prep.run h (x.1.1, s.1.look src RowBank.blank)).OK
        (prepV x.1.1 (s.1.look src RowBank.blank)) wPrep cap)
    (hmix : (mix.run h ((x.1.1, j),
        (cachesV prepV x.1.1 ((src, dst), (j, fl)) s).look src C.blank)).OK
      (outV prepV mixV x.1.1 ((src, dst), (j, fl)) s) wMix cap)
    (hadd : fl / 2 % 2 = 0 →
      (add.run h (s.2.2.look dst A.blank, outV prepV mixV x.1.1 ((src, dst), (j, fl)) s)).OK
        (addV (s.2.2.look dst A.blank) (outV prepV mixV x.1.1 ((src, dst), (j, fl)) s)) wAdd cap)
    (hfin : fl / 4 % 2 = 1 → dst < n →
      (fin.run h (x.1.1, (s.1.look dst RowBank.blank,
        accV prepV mixV addV x.1.1 ((src, dst), (j, fl)) s))).OK
        (finV x.1.1 (s.1.look dst RowBank.blank)
          (accV prepV mixV addV x.1.1 ((src, dst), (j, fl)) s)) wFin cap) :
    ((body prep mix add fin).run h (x, (i, s))).OK
      (stepVal prepV mixV addV finV x.1.1 ((src, dst), (j, fl)) s)
      (eventWork' n wPrep wMix wAdd wFin (fl % 2 = 1) (fl / 2 % 2 = 1) (fl / 4 % 2 = 1)) cap := by
  obtain ⟨hn1, hn2, hn3⟩ := hn
  rw [body_eq, stepVal_eq]
  let ev0 : Ev.T := ((src, dst), (j, fl))
  let X : (Ctx Pl C A).T := (x, (i, s))
  -- projections
  have hX1 : ((Code.atom .fst : Program (Ctx Pl C A) (PassIn Pl C A)).run h X).OK x 1 cap :=
    afst_ok h X cap
  have hX2 : ((Code.atom .snd : Program (Ctx Pl C A) (p w (St C A))).run h X).OK (i, s) 1 cap :=
    asnd_ok h X cap
  have hplan : ((cplan : Program (Ctx Pl C A) Pl).run h X).OK x.1.1 5 cap := fst_ok (fst_ok hX1)
  have hevs : ((cevs : Program (Ctx Pl C A) (a Ev)).run h X).OK x.1.2 5 cap := snd_ok (fst_ok hX1)
  have hidx : ((cidx : Program (Ctx Pl C A) w).run h X).OK i 3 cap := fst_ok hX2
  have hrows : ((crows : Program (Ctx Pl C A) (a RowBank)).run h X).OK s.1 5 cap := fst_ok (snd_ok hX2)
  have hcaches : ((ccaches : Program (Ctx Pl C A) (a C)).run h X).OK s.2.1 7 cap :=
    fst_ok (snd_ok (snd_ok hX2))
  have haccs : ((caccs : Program (Ctx Pl C A) (a A)).run h X).OK s.2.2 7 cap :=
    snd_ok (snd_ok (snd_ok hX2))
  have hev : ((cev : Program (Ctx Pl C A) Ev).run h X).OK ev0 11 cap := by
    have := get_ok hevs hidx
    rw [he] at this
    exact this
  have hsrc : ((csrc : Program (Ctx Pl C A) w).run h X).OK src 15 cap := fst_ok (fst_ok hev)
  have hdst : ((cdst : Program (Ctx Pl C A) w).run h X).OK dst 15 cap := snd_ok (fst_ok hev)
  have hsym : ((csym : Program (Ctx Pl C A) w).run h X).OK j 15 cap := fst_ok (snd_ok hev)
  have hflags : ((cflags : Program (Ctx Pl C A) w).run h X).OK fl 15 cap := snd_ok (snd_ok hev)
  -- stage 1
  let c' := cachesV prepV x.1.1 ev0 s
  have h1 : ((stage1 prep : Program (Ctx Pl C A) (a C)).run h X).OK c'
      (if fl % 2 = 0 then 40 else wPrep + 100 * (n + 1) + 60) cap := by
    have hb := bit_ok 0 hflags (by omega) (by simp; omega) (by omega)
    rw [pow_zero, Nat.div_one] at hb
    have := ifz_ok h hb (f := ccaches) (g := dupdate ccaches csrc (.comp (.fork cplan (dget crows csrc)) prep))
      (y := c')
      (fun hz => by simp only [c', cachesV, ev0]; rw [if_pos hz]; exact hcaches)
      (fun hz => by
        simp only [c', cachesV, ev0]; rw [if_neg hz]
        have hz1 : fl % 2 = 1 := by omega
        exact update_ok hcaches hsrc (x0 := prepV x.1.1 (s.1.look src RowBank.blank))
          (fun hl => comp_ok h (fork_ok h hplan (get_ok hrows hsrc))
            (hprep hz1 (hn2 ▸ hl))) (by omega) (by omega))
    refine this.mono ?_ le_rfl
    by_cases hz : fl % 2 = 0
    · rw [if_pos hz, if_pos hz]; omega
    · rw [if_neg hz, if_neg hz, hn2]; nlinarith
  -- stage 2
  let Y : (p (Ctx Pl C A) (a C)).T := (X, c')
  let o := outV prepV mixV x.1.1 ev0 s
  let acc := accV prepV mixV addV x.1.1 ev0 s
  have h2 : ((stage2 mix add : Program (p (Ctx Pl C A) (a C)) A).run h Y).OK acc
      ((if fl / 2 % 2 = 0 then wAdd else 0) + wMix + 200) cap := by
    have hcnew : ((dget (.atom .snd) (dup1 csrc) : Program (p (Ctx Pl C A) (a C)) C).run h Y).OK
        (c'.look src C.blank) 21 cap :=
      get_ok (asnd_ok h Y cap) (up1_ok (u := a C) (X := Y) hsrc)
    have hout : ((Code.comp (.fork (.fork (dup1 cplan) (dup1 csym))
        (dget (.atom .snd) (dup1 csrc))) mix : Program (p (Ctx Pl C A) (a C)) A).run h Y).OK
        o (48 + wMix) cap := by
      have := comp_ok h (fork_ok h (fork_ok h (up1_ok (u := a C) (X := Y) hplan)
        (up1_ok (u := a C) (X := Y) hsym)) hcnew) hmix
      exact this.mono (by omega) le_rfl
    have hb := bit_ok 1 (up1_ok (u := a C) (X := Y) hflags) (by omega) (by simp; omega) (by omega)
    rw [pow_one] at hb
    have := ifz_ok h hb (y := acc)
      (f := .comp (.fork (dget (dup1 caccs) (dup1 cdst)) (.comp (.fork (.fork (dup1 cplan) (dup1 csym))
        (dget (.atom .snd) (dup1 csrc))) mix)) add)
      (g := .comp (.fork (.fork (dup1 cplan) (dup1 csym)) (dget (.atom .snd) (dup1 csrc))) mix)
      (fun hz => by
        simp only [acc, accV, ev0]; rw [if_pos hz]
        exact comp_ok h (fork_ok h (get_ok (up1_ok (u := a C) (X := Y) haccs)
          (up1_ok (u := a C) (X := Y) hdst)) hout) (hadd hz))
      (fun hz => by simp only [acc, accV, ev0]; rw [if_neg hz]; exact hout)
    refine this.mono ?_ le_rfl
    by_cases hz : fl / 2 % 2 = 0
    · rw [if_pos hz, if_pos hz]; omega
    · rw [if_neg hz, if_neg hz]; omega
  -- stage 3
  let Z : (p (p (Ctx Pl C A) (a C)) A).T := (Y, acc)
  have L2_ok {t : Ty} {g : Program (Ctx Pl C A) t} {v : t.T} {k : ℕ} (hg : (g.run h X).OK v k cap) :
      ((L2 g : Program (p (p (Ctx Pl C A) (a C)) A) t).run h Z).OK v (k + 4) cap := by
    have := up1_ok (u := A) (X := Z) (up1_ok (u := a C) (X := Y) hg)
    exact this.mono (by omega) le_rfl
  have haNew : ((Code.atom .snd : Program (p (p (Ctx Pl C A) (a C)) A) A).run h Z).OK acc 1 cap :=
    asnd_ok h Z cap
  let rows' := if fl / 4 % 2 = 0 then s.1 else
    Tape.tab s.1.len fun v => if v = dst then finV x.1.1 (s.1.look dst RowBank.blank) acc
      else s.1.look v RowBank.blank
  have hr : ((Code.ifz (dbit (L2 cflags) 2) (L2 crows)
      (dupdate (L2 crows) (L2 cdst) (.comp (.fork (L2 cplan) (.fork (dget (L2 crows) (L2 cdst))
        (.atom .snd))) fin)) : Program (p (p (Ctx Pl C A) (a C)) A) (a RowBank)).run h Z).OK rows'
      ((if fl / 4 % 2 = 0 then 0 else wFin + 100 * (n + 1)) + 100) cap := by
    have hb := bit_ok 2 (L2_ok hflags) (by omega) (by simp; omega) (by omega)
    rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hb
    have := ifz_ok h hb (y := rows')
      (f := L2 crows)
      (g := dupdate (L2 crows) (L2 cdst) (.comp (.fork (L2 cplan) (.fork (dget (L2 crows) (L2 cdst))
        (.atom .snd))) fin))
      (fun hz => by simp only [rows']; rw [if_pos hz]; exact L2_ok hrows)
      (fun hz => by
        simp only [rows']; rw [if_neg hz]
        have hz1 : fl / 4 % 2 = 1 := by omega
        exact update_ok (L2_ok hrows) (L2_ok hdst) (x0 := finV x.1.1 (s.1.look dst RowBank.blank) acc)
          (fun hl => comp_ok h (fork_ok h (L2_ok hplan) (fork_ok h (get_ok (L2_ok hrows) (L2_ok hdst))
            haNew)) (hfin hz1 (hn1 ▸ hl))) (by omega) (by omega))
    refine this.mono ?_ le_rfl
    by_cases hz : fl / 4 % 2 = 0
    · rw [if_pos hz, if_pos hz]; omega
    · rw [if_neg hz, if_neg hz, hn1]; nlinarith
  have hupd : ((dupdate (L2 caccs) (L2 cdst) (.atom .snd) :
      Program (p (p (Ctx Pl C A) (a C)) A) (a A)).run h Z).OK
      (Tape.tab s.2.2.len fun v => if v = dst then acc else s.2.2.look v A.blank)
      (100 * (n + 1) + 30) cap := by
    have := update_ok (L2_ok haccs) (L2_ok hdst) (x0 := acc) (fun _ => haNew) (by omega) (by omega)
    refine this.mono ?_ le_rfl
    rw [hn3]; nlinarith
  have hc' : ((dsnd (.atom .fst) : Program (p (p (Ctx Pl C A) (a C)) A) (a C)).run h Z).OK c' 3 cap :=
    snd_ok (afst_ok h Z cap)
  have h3 : ((stage3 fin : Program (p (p (Ctx Pl C A) (a C)) A) (St C A)).run h Z).OK
      (rows', c', Tape.tab s.2.2.len fun v => if v = dst then acc else s.2.2.look v A.blank)
      ((if fl / 4 % 2 = 0 then 0 else wFin + 100 * (n + 1)) + 100 * (n + 1) + 300) cap := by
    have := fork_ok h hr (fork_ok h hc' hupd)
    exact this.mono (by omega) le_rfl
  have hall := comp_ok h (fork_ok h (id_ok h X cap) h1)
    (comp_ok h (fork_ok h (id_ok h Y cap) h2) h3)
  refine hall.mono ?_ le_rfl
  unfold eventWork'
  rcases Nat.mod_two_eq_zero_or_one fl with b0 | b0 <;>
  rcases Nat.mod_two_eq_zero_or_one (fl / 2) with b1 | b1 <;>
  rcases Nat.mod_two_eq_zero_or_one (fl / 4) with b2 | b2 <;>
    simp [b0, b1, b2] <;> omega

/-- The skeleton statement `Cube.Design.body_ok`, with the corrected bill `eventWork'`. -/
theorem body_ok_skeleton (x : (PassIn Pl C A).T) (i : ℕ) (s : (St C A).T) (cap n : ℕ)
    (wPrep wMix wAdd wFin : ℕ)
    (hn : s.1.len = n ∧ s.2.1.len = n ∧ s.2.2.len = n)
    (hcap : n + (x.1.2.look i Ev.blank).1.1 + (x.1.2.look i Ev.blank).1.2 +
      (x.1.2.look i Ev.blank).2.1 + (x.1.2.look i Ev.blank).2.2 + x.1.2.len + 8 ≤ cap)
    (hprep : ∀ r, (prep.run h (x.1.1, r)).OK (prepV x.1.1 r) wPrep cap)
    (hmix : ∀ c, (mix.run h ((x.1.1, (x.1.2.look i Ev.blank).2.1), c)).OK
      (mixV x.1.1 (x.1.2.look i Ev.blank).2.1 c) wMix cap)
    (hadd : ∀ u v, (add.run h (u, v)).OK (addV u v) wAdd cap)
    (hfin : ∀ r u, (fin.run h (x.1.1, (r, u))).OK (finV x.1.1 r u) wFin cap) :
    let e := x.1.2.look i Ev.blank
    ((body prep mix add fin).run h (x, (i, s))).OK (stepVal prepV mixV addV finV x.1.1 e s)
      (eventWork' n wPrep wMix wAdd wFin (e.2.2 % 2 = 1) (e.2.2 / 2 % 2 = 1) (e.2.2 / 4 % 2 = 1))
      cap :=
  body_ok' prep mix add fin prepV mixV addV finV h x i s cap n wPrep wMix wAdd wFin _ _ _ _ rfl hn hcap
    (fun _ _ => hprep _) (hmix _) (fun _ => hadd _ _) (fun _ _ => hfin _ _)

end BodyOK

/-! ## The pass: trace, decoding, and the cube semantics -/

section Pass
variable (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (finV : Pl.T → RowBank.T → A.T → RowBank.T)

/-- The state trace of a pass: `trace x k` after the first `k` table entries. -/
def trace (x : (PassIn Pl C A).T) : ℕ → (St C A).T
  | 0 => x.2
  | k + 1 => stepVal prepV mixV addV finV x.1.1 (x.1.2.look k Ev.blank) (trace x k)

theorem pass_trace (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (h : Handler ChildPort) (x : (PassIn Pl C A).T) (cap : ℕ) (W : ℕ → ℕ) (hN : x.1.2.len ≤ cap)
    (hb : ∀ i < x.1.2.len, ((body prep mix add fin).run h (x, (i, trace prepV mixV addV finV x i))).OK
      (trace prepV mixV addV finV x (i + 1)) (W i) cap) :
    ((pass prep mix add fin).run h x).OK (trace prepV mixV addV finV x x.1.2.len)
      (5 + (1 + (1 + ∑ i ∈ range x.1.2.len, (W i + 1))) + 1) cap :=
  Cube.Design.pass_ok prep mix add fin h x (trace prepV mixV addV finV x) W cap rfl hN hb

open Cube.Schedule (mask Event events)
open Cube.DelayedProofs (CStages cstep)

theorem mask_inj {m : ℕ} : Function.Injective (mask m) := by
  intro Y Y' h
  have h' : ∑ k ∈ Y.map Fin.valEmbedding, 2 ^ k = ∑ k ∈ Y'.map Fin.valEmbedding, 2 ^ k := by
    simpa [Finset.sum_map, mask] using h
  exact Finset.map_injective Fin.valEmbedding (Finset.geomSum_injective le_rfl h')

theorem mask_lt {m : ℕ} (S : Finset (Fin m)) : mask m S < 2 ^ m := by
  have := Nat.geomSum_lt (le_refl 2) (s := S.map Fin.valEmbedding) (n := m) (by simp)
  simpa [Finset.sum_map, mask] using this

/-- Decode the three tapes to functions on subsets (row `mask S`). -/
def decode (m : ℕ) (s : (St C A).T) : Cube.Delayed.St (Finset (Fin m)) RowBank.T C.T A.T :=
  ⟨fun S => s.1.look (mask m S) RowBank.blank, fun S => s.2.1.look (mask m S) C.blank,
    fun S => s.2.2.look (mask m S) A.blank⟩

/-- The concrete stages of the RAM values at a fixed plan. -/
def cst (m : ℕ) (pl : Pl.T) : CStages RowBank.T C.T A.T (Fin m) :=
  ⟨prepV pl, fun j c => mixV pl j.val c, addV, finV pl⟩

def evOf {m : ℕ} (e : Event (Fin m)) : Cube.Delayed.Ev (Finset (Fin m)) (Fin m) :=
  ⟨e.edge.src, e.edge.dst, e.edge.sym, e.srcStart, e.dstStart, e.dstEnd⟩

theorem ofEvents_eq {m : ℕ} (es : List (Event (Fin m))) : Cube.Delayed.ofEvents id es = es.map evOf := rfl

theorem flag0 {m : ℕ} (e : Event (Fin m)) : decide (Cube.Design.flagCode e % 2 = 1) = e.srcStart := by
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem flag1 {m : ℕ} (e : Event (Fin m)) : decide (Cube.Design.flagCode e / 2 % 2 = 1) = e.dstStart := by
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem flag2 {m : ℕ} (e : Event (Fin m)) : decide (Cube.Design.flagCode e / 4 % 2 = 1) = e.dstEnd := by
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem flagCode_le {m : ℕ} (e : Event (Fin m)) : Cube.Design.flagCode e ≤ 7 := by
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem fz0 {m : ℕ} (e : Event (Fin m)) : (Cube.Design.encode e).2.2 % 2 = 0 ↔ e.srcStart = false := by
  show Cube.Design.flagCode e % 2 = 0 ↔ _
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem fz1 {m : ℕ} (e : Event (Fin m)) : (Cube.Design.encode e).2.2 / 2 % 2 = 0 ↔ e.dstStart = false := by
  show Cube.Design.flagCode e / 2 % 2 = 0 ↔ _
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

theorem fz2 {m : ℕ} (e : Event (Fin m)) : (Cube.Design.encode e).2.2 / 4 % 2 = 0 ↔ e.dstEnd = false := by
  show Cube.Design.flagCode e / 4 % 2 = 0 ↔ _
  unfold Cube.Design.flagCode
  cases e.srcStart <;> cases e.dstStart <;> cases e.dstEnd <;> decide

/-- All three tapes have length `n`. -/
def Lens (n : ℕ) (s : (St C A).T) : Prop := s.1.len = n ∧ s.2.1.len = n ∧ s.2.2.len = n

theorem step_lens {n : ℕ} (pl : Pl.T) (e : Ev.T) (s : (St C A).T) (hs : Lens n s) :
    Lens n (stepVal prepV mixV addV finV pl e s) := by
  obtain ⟨h1, h2, h3⟩ := hs
  rw [stepVal_eq]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> simp [h1]
  · unfold cachesV; split_ifs <;> simp [h2]
  · simp [h3]

theorem look_upd {α : Type*} {m : ℕ} (T : Tape α) (hT : T.len = 2 ^ m) (z : α) (v0 : Finset (Fin m))
    (k : ℕ) (hk : k = mask m v0) (x0 : α) (S : Finset (Fin m)) :
    (Tape.tab T.len fun v => if v = k then x0 else T.look v z).look (mask m S) z =
      Function.update (fun S => T.look (mask m S) z) v0 x0 S := by
  subst hk
  rw [Tape.look_tab, if_pos (hT ▸ mask_lt S)]
  by_cases hS : S = v0
  · subst hS; simp
  · rw [if_neg (fun h' => hS (mask_inj h')), Function.update_of_ne hS]

theorem cachesV_look {m : ℕ} (pl : Pl.T) (e : Event (Fin m)) (s : (St C A).T) (hs : Lens (2 ^ m) s) :
    (cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank =
      if e.srcStart then prepV pl (s.1.look (mask m e.edge.src) RowBank.blank)
        else s.2.1.look (mask m e.edge.src) C.blank := by
  unfold cachesV
  cases h : e.srcStart
  · rw [if_pos ((fz0 e).2 h)]; rfl
  · rw [if_neg (by rw [fz0, h]; decide)]
    simp only [if_true]
    rw [Tape.look_tab, if_pos (hs.2.1 ▸ mask_lt _)]
    exact if_pos rfl

theorem accV_eq {m : ℕ} (pl : Pl.T) (e : Event (Fin m)) (s : (St C A).T) (c : C.T)
    (hc : (cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank = c) :
    accV prepV mixV addV pl (Cube.Design.encode e) s =
      if e.dstStart then mixV pl e.edge.sym.val c
        else addV (s.2.2.look (mask m e.edge.dst) A.blank) (mixV pl e.edge.sym.val c) := by
  unfold accV outV
  change (if (Cube.Design.encode e).2.2 / 2 % 2 = 0 then
      addV (s.2.2.look (mask m e.edge.dst) A.blank) (mixV pl e.edge.sym.val
        ((cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank))
      else mixV pl e.edge.sym.val
        ((cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank)) = _
  rw [hc]
  cases h : e.dstStart
  · rw [if_pos ((fz1 e).2 h)]; rfl
  · rw [if_neg (by rw [fz1, h]; decide)]; rfl

theorem step_decode {m : ℕ} (pl : Pl.T) (e : Event (Fin m)) (s : (St C A).T) (hs : Lens (2 ^ m) s) :
    decode m (stepVal prepV mixV addV finV pl (Cube.Design.encode e) s) =
      cstep (cst prepV mixV addV finV m pl) (decode m s) (evOf e) := by
  have hcache := cachesV_look prepV pl e s hs
  have hacc := accV_eq prepV mixV addV pl e s _ hcache
  obtain ⟨h1, h2, h3⟩ := hs
  rw [stepVal_eq]
  unfold decode cstep cst evOf
  simp only [Cube.Delayed.St.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext S
    rw [hacc]
    cases h : e.dstEnd
    · rw [if_pos ((fz2 e).2 h)]; rfl
    · rw [if_neg (by rw [fz2, h]; decide)]
      simp only [if_true]
      erw [look_upd _ h1 _ e.edge.dst _ rfl]
      rfl
  · funext S
    unfold cachesV
    cases h : e.srcStart
    · rw [if_pos ((fz0 e).2 h)]
      simp only [Bool.false_eq_true, if_false]
      by_cases hS : S = e.edge.src
      · subst hS; simp only [Function.update_self]
      · rw [Function.update_of_ne hS]
    · rw [if_neg (by rw [fz0, h]; decide)]
      simp only [if_true]
      erw [look_upd _ h2 _ e.edge.src _ rfl]
      rfl
  · funext S
    rw [hacc]; erw [look_upd _ h3 _ e.edge.dst _ rfl]


theorem table_len {m : ℕ} (es : List (Cube.Algebra.Edge (Fin m))) :
    (Cube.Design.table es).len = es.length := by
  simp [Cube.Design.table, Cube.DelayedProofs.events_length]

theorem table_look {m : ℕ} (es : List (Cube.Algebra.Edge (Fin m))) (k : ℕ)
    (hk : k < (events es).length) :
    (Cube.Design.table es).look k Ev.blank = Cube.Design.encode (events es)[k] := by
  unfold Cube.Design.table
  rw [Tape.look_tab, if_pos (by simpa using hk)]
  simp [hk]

theorem trace_decode {m : ℕ} (es : List (Cube.Algebra.Edge (Fin m))) (pl : Pl.T) (s0 : (St C A).T)
    (hs : Lens (2 ^ m) s0) (k : ℕ) (hk : k ≤ (events es).length) :
    Lens (2 ^ m) (trace prepV mixV addV finV ((pl, Cube.Design.table es), s0) k) ∧
    decode m (trace prepV mixV addV finV ((pl, Cube.Design.table es), s0) k) =
      (((events es).map evOf).take k).foldl (cstep (cst prepV mixV addV finV m pl)) (decode m s0) := by
  induction k with
  | zero => exact ⟨hs, by simp [trace]⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hk' : k < (events es).length := by omega
    have ht : trace prepV mixV addV finV ((pl, Cube.Design.table es), s0) (k + 1) =
        stepVal prepV mixV addV finV pl (Cube.Design.encode (events es)[k])
          (trace prepV mixV addV finV ((pl, Cube.Design.table es), s0) k) := by
      rw [trace]; rw [table_look es k hk']
    rw [ht]
    refine ⟨step_lens prepV mixV addV finV _ _ _ ih1, ?_⟩
    rw [step_decode prepV mixV addV finV pl _ _ ih1, ih2, List.take_add_one,
      List.getElem?_eq_getElem (by simpa using hk')]
    simp

/-- Per-event bill of a cube event. -/
def evBill (n wPrep wMix wAdd wFin : ℕ) {ι : Type*} (e : Event ι) : ℕ :=
  eventWork' n wPrep wMix wAdd wFin e.srcStart e.dstStart e.dstEnd

/-- The bill of a pass, event by event. -/
def passW {m : ℕ} (wPrep wMix wAdd wFin : ℕ) (es : List (Cube.Algebra.Edge (Fin m))) (i : ℕ) : ℕ :=
  ((events es)[i]?).elim 0 (evBill (2 ^ m) wPrep wMix wAdd wFin)

open Cube.DelayedProofs (Closed Inv) in
/-- One RAM pass over the event table of `es`: OK with the per-event bills, the tape lengths
and the row predicate are kept, and the decoded rows are the sequential schedule
(`Delayed.seqStep` over `ofEvents id (events es)`). -/
theorem pass_cube {m : ℕ} (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (h : Handler ChildPort) {M : Type*} [AddCommGroup M] (dR : RowBank.T → M) (fA : A.T → M)
    (apply : Fin m → M → M) (PR : RowBank.T → Prop) (PA : A.T → Prop) (pl : Pl.T)
    (hc : Closed (cst prepV mixV addV finV m pl) dR fA apply PR PA)
    (es : List (Cube.Algebra.Edge (Fin m))) (hv : ∀ e ∈ es, e.Valid)
    (s0 : (St C A).T) (hs : Lens (2 ^ m) s0) (hR : ∀ S, PR (s0.1.look (mask m S) RowBank.blank))
    (cap wPrep wMix wAdd wFin : ℕ) (hcap : 4 * 2 ^ m + m + es.length + 16 ≤ cap)
    (hprep : ∀ r, PR r → (prep.run h (pl, r)).OK (prepV pl r) wPrep cap)
    (hmix : ∀ j : Fin m, ∀ r, PR r →
      (mix.run h ((pl, j.val), prepV pl r)).OK (mixV pl j.val (prepV pl r)) wMix cap)
    (hadd : ∀ u v, PA u → PA v → (add.run h (u, v)).OK (addV u v) wAdd cap)
    (hfin : ∀ r u, PR r → PA u → (fin.run h (pl, (r, u))).OK (finV pl r u) wFin cap) :
    let x : (PassIn Pl C A).T := ((pl, Cube.Design.table es), s0)
    let v := trace prepV mixV addV finV x es.length
    ((pass prep mix add fin).run h x).OK v
        (5 + (1 + (1 + ∑ i ∈ range es.length, (passW wPrep wMix wAdd wFin es i + 1))) + 1) cap ∧
      Lens (2 ^ m) v ∧ (∀ S, PR (v.1.look (mask m S) RowBank.blank)) ∧
      ∀ S, dR (v.1.look (mask m S) RowBank.blank) =
        (Cube.Delayed.ofEvents id (events es)).foldl (Cube.Delayed.seqStep apply)
          (fun S => dR (s0.1.look (mask m S) RowBank.blank)) S := by
  intro x v
  have hlen : (events es).length = es.length := Cube.DelayedProofs.events_length es
  have hf := Cube.DelayedProofs.events_flagsOK' id es hv
  rw [ofEvents_eq] at hf
  set evs := (events es).map evOf with hevs
  have hevl : evs.length = es.length := by simp [hevs, hlen]
  have hInv (k : ℕ) (hk : k ≤ es.length) :
      Inv (cst prepV mixV addV finV m pl) dR fA PR PA evs k (decode m (trace prepV mixV addV finV x k))
        ((evs.take k).foldl (Cube.Delayed.seqStep apply) (fun S => dR ((decode m s0).rows S))) := by
    rw [(trace_decode prepV mixV addV finV es pl s0 hs k (by omega)).2]
    exact Cube.DelayedProofs.inv_prefix hc evs hf (decode m s0) hR k (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hN : x.1.2.len = es.length := table_len es
    rw [show v = trace prepV mixV addV finV x x.1.2.len by rw [hN]]
    rw [hN]
    have := pass_trace prepV mixV addV finV prep mix add fin h x cap
      (passW wPrep wMix wAdd wFin es) (by rw [hN]; omega)
    rw [hN] at this
    refine this fun i hi => ?_
    have hi' : i < (events es).length := by omega
    have hie : i < evs.length := by omega
    set e := (events es)[i] with he
    obtain ⟨hl, -⟩ := trace_decode prepV mixV addV finV es pl s0 hs i (by omega)
    have hI := hInv i (by omega)
    set s := trace prepV mixV addV finV x i with hsdef
    have hevi : evs[i] = evOf e := by simp [hevs, he]
    have hcu := Cube.DelayedProofs.cache_used hf hie hI
    have han := Cube.DelayedProofs.acc_new hc hf hie hI
    rw [hevi] at hcu han
    simp only [evOf, decode, cst] at hcu han
    have hcl : (cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank =
        prepV pl (s.1.look (mask m e.edge.src) RowBank.blank) :=
      (cachesV_look prepV pl e s hl).trans hcu
    have hav := accV_eq prepV mixV addV pl e s _ hcl
    have hPRs : PR (s.1.look (mask m e.edge.src) RowBank.blank) := hI.rows e.edge.src
    have hPRd : PR (s.1.look (mask m e.edge.dst) RowBank.blank) := hI.rows e.edge.dst
    have hW : passW wPrep wMix wAdd wFin es i =
        eventWork' (2 ^ m) wPrep wMix wAdd wFin (decide (Cube.Design.flagCode e % 2 = 1))
          (decide (Cube.Design.flagCode e / 2 % 2 = 1)) (decide (Cube.Design.flagCode e / 4 % 2 = 1)) := by
      rw [flag0, flag1, flag2]
      simp [passW, List.getElem?_eq_getElem hi', he, evBill]
    have hstep : trace prepV mixV addV finV x (i + 1) =
        stepVal prepV mixV addV finV pl (Cube.Design.encode e) s := by
      rw [trace, hsdef]
      show stepVal prepV mixV addV finV pl ((Cube.Design.table es).look i Ev.blank) _ = _
      rw [table_look es i hi']
    rw [hstep, hW]
    have hsym := e.edge.sym.isLt
    have hfl := flagCode_le e
    have hms := mask_lt e.edge.src
    have hmd := mask_lt e.edge.dst
    refine body_ok' prep mix add fin prepV mixV addV finV h x i s cap (2 ^ m) wPrep wMix wAdd wFin
      (mask m e.edge.src) (mask m e.edge.dst) e.edge.sym.val (Cube.Design.flagCode e)
      (table_look es i hi') hl (by rw [table_len]; omega) (fun _ _ => hprep _ hPRs) ?_ ?_ ?_
    · show (mix.run h ((pl, e.edge.sym.val), (cachesV prepV pl (Cube.Design.encode e) s).look
        (mask m e.edge.src) C.blank)).OK (mixV pl e.edge.sym.val ((cachesV prepV pl
        (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank)) wMix cap
      rw [hcl]
      exact hmix e.edge.sym _ hPRs
    · intro hz
      have hd : e.dstStart = false := by
        have := flag1 e; rw [hz] at this; simpa using this.symm
      have hPA := Cube.DelayedProofs.acc_used hf hie hI (by rw [hevi]; exact hd)
      rw [hevi] at hPA
      simp only [evOf, decode] at hPA
      show (add.run h (s.2.2.look (mask m e.edge.dst) A.blank, mixV pl e.edge.sym.val
        ((cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank))).OK
        (addV (s.2.2.look (mask m e.edge.dst) A.blank) (mixV pl e.edge.sym.val
        ((cachesV prepV pl (Cube.Design.encode e) s).look (mask m e.edge.src) C.blank))) wAdd cap
      rw [hcl]
      exact hadd _ _ hPA (hc.mixOK e.edge.sym _ hPRs)
    · intro _ _
      have hPA' : PA (accV prepV mixV addV pl (Cube.Design.encode e) s) := by rw [hav]; exact han
      exact hfin _ _ hPRd hPA'
  · exact (trace_decode prepV mixV addV finV es pl s0 hs es.length (by omega)).1
  · intro S
    have := (hInv es.length le_rfl).rows S
    exact this
  · intro S
    have hI := hInv es.length le_rfl
    have hval := hI.val S
    rw [if_neg (by
      rintro ⟨-, h2⟩
      simp [Cube.DelayedProofs.nextAt, ← hevl] at h2)] at hval
    rw [ofEvents_eq, ← hevs]
    have : evs.take es.length = evs := by rw [← hevl, List.take_length]
    rw [this] at hval
    exact hval.symm

/-- The decoded rows after a pass are the edge-ordered algorithm `runRows`. -/
theorem pass_runRows {m : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (Q : Fin m → R) (c : ℤ) (dR : RowBank.T → M) (es : List (Cube.Algebra.Edge (Fin m)))
    (s0 : (St C A).T) (v : (St C A).T)
    (hv : ∀ S, dR (v.1.look (mask m S) RowBank.blank) =
        (Cube.Delayed.ofEvents id (events es)).foldl (Cube.Delayed.seqStep fun j r => c • (Q j • r))
          (fun S => dR (s0.1.look (mask m S) RowBank.blank)) S) (S : Finset (Fin m)) :
    dR (v.1.look (mask m S) RowBank.blank) =
      Cube.Algebra.runRows Q c es (fun S => dR (s0.1.look (mask m S) RowBank.blank)) S := by
  rw [hv, Cube.DelayedProofs.seq_events]

end Pass

end
end Cube.LoopProofs


