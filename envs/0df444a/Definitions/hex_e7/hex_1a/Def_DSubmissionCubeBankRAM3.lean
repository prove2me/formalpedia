-- Prove2me | Definitions.hex_e7.hex_1a.Def_DSubmissionCubeBankRAM3
-- name    : DSubmissionCubeBankRAM3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:49:15.739171+00:00
-- url     : https://prove2.me/theorems/e71a7bb6-f4d4-5711-bf6b-edaaa6ee78e4
-- title:
--   D module Submission.Cube.BankRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_39.hex_02.Def_DSubmissionCubeLoopProofs3
import Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The cube bank program: gauge, split, (G, up, G, down, G, up), merge, readout

The bank program of one packed bank `U` (`W` labels × `2^m` grade rows × `V` coordinates):
1. `X0 = image 0 1 P G U` (ingress gauge sign);
2. `split`: the vertex tape, row `r` is the `W × 1 × V` bank `l ↦ [X0[l][r]]`, plus empty
   caches and accumulators (`zeroProg`);
3. `G` (row sign by the parity tape), up pass, `G`, down pass, `G`, up pass
   (`Cube.Design.pass` on the up table, the down table, the up table);
4. `merge`: back to `W × 2^m × V`;
5. readout `image 1 (2^e) P G`.

The plan is `((stagePlan, (upTable, downTable)), ((e, parity), (P, G)))`. -/

namespace Cube.BankRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data)
open Cube.Design (Ev St RowBank pass Program)
open Cube.LoopProofs
open AdaptiveDFT
noncomputable section

/-! ## Generic helpers -/

section Helpers
variable {r : Port} {h : Handler r}

theorem tab_ok' {s t : Ty} {n : Code false r s w} {body : Code false r (p s w) t} {X : s.T}
    {L wn cap : ℕ} (hn : (n.run h X).OK L wn cap) (hL : L ≤ cap) (f : ℕ → t.T) (wb : ℕ)
    (hb : ∀ i < L, (body.run h (X, i)).OK (f i) wb cap) :
    ((Code.tab n body).run h X).OK (Tape.tab L f) (wn + L * (wb + 4) + 4) cap := by
  have ht := Bill.tab_ok (fun _ => wb) L cap t.blank hL hb
  have e : (Code.tab n body).run h X =
      ((n.run h X).pass (fun l => Bill.tab l t.blank (fun i => body.run h (X, i)))).pay 1 0 := rfl
  rw [e]
  refine ((hn.pass (f := fun l => Bill.tab l t.blank (fun i => body.run h (X, i))) ht).pay
    (t := 1) (Nat.zero_le cap)).mono ?_ le_rfl
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  nlinarith

theorem import_ok {s t : Ty} {f : Prog false s t} {X : s.T} {y : t.T} {k cap : ℕ}
    (hf : (run f X).OK y k cap) : ((Code.importClosed f : Code false r s t).run h X).OK y (k + 1) cap :=
  hf.pay (Nat.zero_le cap)

theorem pfst_ok (F X : Ty) (fr : F.T) (x : X.T) (cap : ℕ) :
    ((Code.atom .fst : Code false r (p F X) F).run h (fr, x)).OK fr 1 cap := Bill.one_ok _ _

theorem psnd_ok (F X : Ty) (fr : F.T) (x : X.T) (cap : ℕ) :
    ((Code.atom .snd : Code false r (p F X) X).run h (fr, x)).OK x 1 cap := Bill.one_ok _ _

theorem cz_ok {s : Ty} (cl : Paint) (X : s.T) (cap : ℕ) :
    ((Code.atom (.cz cl) : Code false r s (c cl)).run h X).OK (0 : ℂ) 1 cap := Bill.one_ok _ _

theorem cone_ok {s : Ty} (X : s.T) (cap : ℕ) :
    ((Code.atom .cone : Code false r s sc).run h X).OK (1 : ℂ) 1 cap := Bill.one_ok _ _

theorem csub_ok (cl : Paint) (x y : ℂ) (cap : ℕ) :
    ((Code.atom (.sub cl) : Code false r (p (c cl) (c cl)) (c cl)).run h (x, y)).OK (x - y) 1 cap :=
  Bill.one_ok _ _

/-- The step `x ↦ (frame, g (frame, x))`. -/
def thn {F X Y : Ty} (g : Code false r (p F X) Y) : Code false r (p F X) (p F Y) := .fork (.atom .fst) g

theorem thn_ok {F X Y : Ty} {g : Code false r (p F X) Y} {fr : F.T} {x : X.T} {y : Y.T} {k cap : ℕ}
    (hg : (g.run h (fr, x)).OK y k cap) : ((thn g).run h (fr, x)).OK (fr, y) (k + 2) cap :=
  (fork_ok h (afst_ok h (fr, x) cap) hg).mono (by omega) le_rfl

end Helpers

/-! ## Value-level pieces -/

/-- The vertex tape of a bank: row `r` is `l ↦ [X[l][r]]`. -/
def splitV (n : ℕ) (X : Data) : Tape Data :=
  Tape.tab n fun r => Tape.tab X.len fun l => Tape.tab 1 fun _ => (X.look l (Tape.empty _)).look r (Tape.empty _)

/-- Back from the vertex tape to a `W × n × V` bank. -/
def mergeV (W : ℕ) (R : Tape Data) : Data :=
  Tape.tab W fun l => Tape.tab R.len fun r =>
    ((R.look r (Tape.empty _)).look l (Tape.empty _)).look 0 (Tape.empty _)

/-- The negation configuration `(0, -1, [0], [(0,0)]^V)`. -/
def negCfg (V : ℕ) : (MiddleGaugeReadoutRAM.Cfg).T := (0, (0 - 1 : ℂ), Tape.tab 1 (fun _ => 0), Tape.tab V (fun _ => (0, 0)))

def negV (V : ℕ) (x : Data) : Data :=
  MiddleGaugeReadoutRAM.image 0 (0 - 1) (Tape.tab 1 (fun _ => 0)) (Tape.tab V (fun _ => (0, 0))) x

/-- The grade sign on the vertex tape (parity tape `par`). -/
def signV (V : ℕ) (par : Tape ℕ) (R : Tape Data) : Tape Data :=
  Tape.tab R.len fun k => if par.look k 0 = 0 then R.look k (Tape.empty _) else negV V (R.look k (Tape.empty _))

/-! ## Empty initial caches and accumulators -/

/-- A fixed value of every type, built by a closed program. -/
def zeroProg {r : Port} : (s t : Ty) → Code false r s t
  | _, .w => .atom (.lit 0)
  | _, .c cl => .atom (.cz cl)
  | s, .p u v => .fork (zeroProg s u) (zeroProg s v)
  | s, .a t => .tab (.atom (.lit 0)) (zeroProg (p s w) t)

def zeroVal : (t : Ty) → t.T
  | .w => (0 : ℕ)
  | .c _ => (0 : ℂ)
  | .p u v => (zeroVal u, zeroVal v)
  | .a t => Tape.tab 0 fun _ => zeroVal t

def zeroWork : Ty → ℕ
  | .w => 1
  | .c _ => 1
  | .p u v => zeroWork u + (zeroWork v + 1)
  | .a _ => 5

theorem zero_ok {r : Port} (h : Handler r) (cap : ℕ) : ∀ (t s : Ty) (X : s.T),
    ((zeroProg s t : Code false r s t).run h X).OK (zeroVal t) (zeroWork t) cap
  | .w, _, _ => ⟨rfl, le_rfl, Nat.zero_le _, trivial⟩
  | .c _, _, _ => Bill.one_ok _ _
  | .p u v, s, X => fork_ok h (zero_ok h cap u s X) (zero_ok h cap v s X)
  | .a t, s, X => by
    have := tab_ok' (h := h) (n := .atom (.lit 0)) (body := zeroProg (p s w) t) (X := X)
      (L := 0) (wn := 1) (cap := cap) ⟨rfl, le_rfl, Nat.zero_le _, trivial⟩ (Nat.zero_le _)
      (fun _ => zeroVal t) 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact this.mono (by simp [zeroWork]) le_rfl

/-! ## The bank program -/

abbrev Gauge := MiddleGaugeReadoutRAM.Gauge
abbrev Cfg := MiddleGaugeReadoutRAM.Cfg
/-- `((stage plan, (up table, down table)), ((e, parity), (P, G)))`. -/
abbrev BPlan (Pl : Ty) := p (p Pl (p (a Ev) (a Ev))) (p (p w (a w)) (p (a w) Gauge))
/-- The frame carried through the bank: plan, negation configuration, input bank. -/
abbrev Frame (Pl : Ty) := p (BPlan Pl) (p Cfg (Bank .left))

variable {Pl C A : Ty}

section Programs
variable {r : Port}

def negProg : Code false r (p (BPlan Pl) (Bank .left)) Cfg :=
  .fork (dlit 0) (.fork (.comp (.fork (.atom (.cz .scalar)) (.atom .cone)) (.atom (.sub .scalar)))
    (.fork (.tab (dlit 1) (dlit 0)) (.tab (dlen (dsnd (dsnd (dsnd (.atom .fst)))))
      (.fork (dlit 0) (dlit 0)))))

def init : Code false r (p (BPlan Pl) (Bank .left)) (p (Frame Pl) (Bank .left)) :=
  .fork (.fork (.atom .fst) (.fork negProg (.atom .snd))) (.atom .snd)

/-- `(P, G)` from a frame context. -/
def framePG {X : Ty} : Code false r (p (Frame Pl) X) (p (a w) Gauge) := dsnd (dsnd (dfst (.atom .fst)))

def gauge0 : Code false r (p (Frame Pl) (Bank .left)) (Bank .left) :=
  .comp (.fork (.fork (dlit 0) (.fork (.atom .cone) framePG)) (.atom .snd))
    (.importClosed (MiddleGaugeReadoutRAM.applyGauge .left))

def split : Code false r (p (Frame Pl) (Bank .left)) (a RowBank) :=
  .tab (dlen (dfst framePG))
    (.tab (dlen (dsnd (.atom .fst)))
      (.tab (dlit 1)
        (dget (dget (dsnd (dfst (dfst (.atom .fst)))) (dsnd (.atom .fst))) (dsnd (dfst (.atom .fst))))))

def initSt : Code false r (p (Frame Pl) (a RowBank)) (St C A) :=
  .fork (.atom .snd) (.fork (.tab (dlen (.atom .snd)) (zeroProg _ C)) (.tab (dlen (.atom .snd)) (zeroProg _ A)))

def sign : Code false r (p (Frame Pl) (St C A)) (St C A) :=
  .fork
    (.tab (dlen (dfst (.atom .snd)))
      (.ifz (dget (dsnd (dfst (dsnd (dfst (dfst (.atom .fst)))))) (.atom .snd))
        (dget (dfst (dsnd (.atom .fst))) (.atom .snd))
        (.comp (.fork (dfst (dsnd (dfst (.atom .fst)))) (dget (dfst (dsnd (.atom .fst))) (.atom .snd)))
          (.importClosed (MiddleGaugeReadoutRAM.applyGauge .left)))))
    (dsnd (.atom .snd))

def passStage (down : Bool) (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank) :
    Program (p (Frame Pl) (St C A)) (St C A) :=
  .comp (.fork (.fork (dfst (dfst (dfst (.atom .fst))))
      (if down then dsnd (dsnd (dfst (dfst (.atom .fst)))) else dfst (dsnd (dfst (dfst (.atom .fst))))))
    (.atom .snd)) (pass prep mix add fin)

def merge : Code false r (p (Frame Pl) (St C A)) (Bank .left) :=
  .tab (dlen (dsnd (dsnd (.atom .fst))))
    (.tab (dlen (dfst (dsnd (.atom .fst))))
      (dget (dget (dget (dfst (dsnd (dfst (.atom .fst)))) (.atom .snd)) (dsnd (.atom .fst))) (dlit 0)))

def readout : Code false r (p (Frame Pl) (Bank .left)) (Bank .left) :=
  .comp (.fork (.fork (dlit 1) (.fork (.comp (dfst (dfst (dsnd (dfst (.atom .fst)))))
      (.importClosed MiddleGaugeReadoutRAM.twoPower)) framePG)) (.atom .snd))
    (.importClosed (MiddleGaugeReadoutRAM.applyGauge .left))

end Programs

/-- The cube bank program. -/
def bank (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank) :
    Program (p (BPlan Pl) (Bank .left)) (Bank .left) :=
  init.comp <| (thn gauge0).comp <| (thn split).comp <| (thn initSt).comp <| (thn sign).comp <|
    (thn (passStage false prep mix add fin)).comp <| (thn sign).comp <|
    (thn (passStage true prep mix add fin)).comp <| (thn sign).comp <|
    (thn (passStage false prep mix add fin)).comp <| (thn merge).comp readout

/-! ## Stage bills -/

section StageOK
variable (h : Handler ChildPort)

theorem init_ok (bp : (BPlan Pl).T) (U : Data) (cap : ℕ) (hc : bp.2.2.2.len + 2 ≤ cap) :
    ((init : Program (p (BPlan Pl) (Bank .left)) (p (Frame Pl) (Bank .left))).run h (bp, U)).OK
      ((bp, (negCfg bp.2.2.2.len, U)), U) (bp.2.2.2.len * 10 + 60) cap := by
  have hX1 := pfst_ok (h := h) (BPlan Pl) (Bank .left) bp U cap
  have hX2 := psnd_ok (h := h) (BPlan Pl) (Bank .left) bp U cap
  have h0 := lit_ok (h := h) (s := p (BPlan Pl) (Bank .left)) (bp, U) 0 cap (by omega)
  have hm1 : ((Code.comp (.fork (.atom (.cz .scalar)) (.atom .cone)) (.atom (.sub .scalar)) :
      Program (p (BPlan Pl) (Bank .left)) sc).run h (bp, U)).OK (0 - 1 : ℂ) 5 cap :=
    comp_ok h (fork_ok h (cz_ok (h := h) (s := p (BPlan Pl) (Bank .left)) .scalar (bp, U) cap)
      (cone_ok (h := h) (s := p (BPlan Pl) (Bank .left)) (bp, U) cap)) (csub_ok (h := h) .scalar 0 1 cap)
  have hP1 := tab_ok' (h := h) (s := p (BPlan Pl) (Bank .left)) (X := (bp, U))
    (body := (dlit 0 : Program (p (p (BPlan Pl) (Bank .left)) w) w))
    (lit_ok (h := h) (s := p (BPlan Pl) (Bank .left)) (bp, U) 1 cap (by omega)) (by omega) (fun _ => 0) 1
    (fun i _ => lit_ok (h := h) (s := p (p (BPlan Pl) (Bank .left)) w) ((bp, U), i) 0 cap (by omega))
  have hG := len_ok (snd_ok (snd_ok (snd_ok hX1))) (show bp.2.2.2.len ≤ cap by omega)
  have hG0 := tab_ok' (h := h) (s := p (BPlan Pl) (Bank .left)) (X := (bp, U))
    (body := (.fork (dlit 0) (dlit 0) : Program (p (p (BPlan Pl) (Bank .left)) w) (p w w)))
    hG (show bp.2.2.2.len ≤ cap by omega) (fun _ => ((0 : ℕ), (0 : ℕ))) 3
    (fun i _ => fork_ok h (lit_ok (h := h) (s := p (p (BPlan Pl) (Bank .left)) w) ((bp, U), i) 0 cap (by omega))
      (lit_ok (h := h) (s := p (p (BPlan Pl) (Bank .left)) w) ((bp, U), i) 0 cap (by omega)))
  have hneg := fork_ok h h0 (fork_ok h hm1 (fork_ok h hP1 hG0))
  refine Bill.OK.mono (fork_ok h (fork_ok h hX1 (fork_ok h hneg hX2)) hX2) ?_ le_rfl
  nlinarith

theorem framePG_ok {X : Ty} (fr : (Frame Pl).T) (x : X.T) (cap : ℕ) :
    ((framePG : Program (p (Frame Pl) X) (p (a w) Gauge)).run h (fr, x)).OK fr.1.2.2 7 cap :=
  snd_ok (snd_ok (fst_ok (afst_ok h _ cap)))

theorem gauge0_ok (fr : (Frame Pl).T) (U : Data) (cap : ℕ)
    (hc : U.len + fr.1.2.2.1.len + fr.1.2.2.2.len + 2 ≤ cap) :
    ((gauge0 : Program (p (Frame Pl) (Bank .left)) (Bank .left)).run h (fr, U)).OK
      (MiddleGaugeReadoutRAM.image 0 1 fr.1.2.2.1 fr.1.2.2.2 U)
      (250 * (U.len + 1) * (fr.1.2.2.1.len + 1) * (fr.1.2.2.2.len + 1) + 30) cap := by
  have hcfg := fork_ok h (fork_ok h (lit_ok (h := h) (s := p (Frame Pl) (Bank .left)) (fr, U) 0 cap (by omega))
    (fork_ok h (cone_ok (h := h) (s := p (Frame Pl) (Bank .left)) (fr, U) cap) (framePG_ok (X := Bank .left) h fr U cap))) (psnd_ok (h := h) (Frame Pl) (Bank .left) fr U cap)
  have hg := import_ok (h := h) ((MiddleGaugeReadoutRAM.applyGauge_ok .left 0 1 fr.1.2.2.1 fr.1.2.2.2 U).mono
    le_rfl hc)
  exact (comp_ok h hcfg hg).mono (by omega) le_rfl

theorem split_ok (fr : (Frame Pl).T) (X0 : Data) (cap : ℕ)
    (hc : fr.1.2.2.1.len + X0.len + 1 ≤ cap) :
    ((split : Program (p (Frame Pl) (Bank .left)) (a RowBank)).run h (fr, X0)).OK
      (splitV fr.1.2.2.1.len X0) (50 * (fr.1.2.2.1.len + 1) * (X0.len + 1)) cap := by
  let body3 : Program (p (p (p (p (Frame Pl) (Bank .left)) w) w) w) (c .left).a :=
    dget (dget (dsnd (dfst (dfst (.atom .fst)))) (dsnd (.atom .fst))) (dsnd (dfst (.atom .fst)))
  have h3 : ∀ (r l z : ℕ), (body3.run h ((((fr, X0), r), l), z)).OK
        ((X0.look l (Tape.empty _)).look r (Tape.empty _)) 21 cap := by
    intro r l z
    have hc3 := pfst_ok (h := h) (p (p (p (Frame Pl) (Bank .left)) w) w) w (((fr, X0), r), l) z cap
    exact Bill.OK.mono (get_ok (get_ok (snd_ok (fst_ok (fst_ok hc3))) (snd_ok hc3)) (snd_ok (fst_ok hc3)))
      (by omega) le_rfl
  let body2 : Program (p (p (p (Frame Pl) (Bank .left)) w) w) (c .left).a.a := Code.tab (dlit 1) body3
  have h2 : ∀ r l, (body2.run h (((fr, X0), r), l)).OK
      (Tape.tab 1 fun _ => (X0.look l (Tape.empty _)).look r (Tape.empty _)) 30 cap := by
    intro r l
    exact Bill.OK.mono (tab_ok' (s := p (p (p (Frame Pl) (Bank .left)) w) w) (X := (((fr, X0), r), l))
      (body := body3) (lit_ok (h := h) (s := p (p (p (Frame Pl) (Bank .left)) w) w) (((fr, X0), r), l) 1 cap
        (by omega)) (by omega)
      (fun _ => (X0.look l (Tape.empty _)).look r (Tape.empty _)) 21 (fun z _ => h3 r l z)) (by omega) le_rfl
  let body1 : Program (p (p (Frame Pl) (Bank .left)) w) RowBank := Code.tab (dlen (dsnd (.atom .fst))) body2
  have h1 : ∀ r, (body1.run h ((fr, X0), r)).OK
        (Tape.tab X0.len fun l => Tape.tab 1 fun _ => (X0.look l (Tape.empty _)).look r (Tape.empty _))
        (34 * X0.len + 10) cap := by
    intro r
    exact Bill.OK.mono (tab_ok' (s := p (p (Frame Pl) (Bank .left)) w) (X := ((fr, X0), r)) (body := body2)
      (len_ok (snd_ok (pfst_ok (h := h) (p (Frame Pl) (Bank .left)) w (fr, X0) r cap))
        (show X0.len ≤ cap by omega))
      (show X0.len ≤ cap by omega) _ 30 (fun l _ => h2 r l)) (by dsimp only; omega) le_rfl
  refine Bill.OK.mono (tab_ok' (s := p (Frame Pl) (Bank .left)) (X := (fr, X0)) (body := body1)
    (len_ok (fst_ok (framePG_ok (X := Bank .left) h fr X0 cap)) (show fr.1.2.2.1.len ≤ cap by omega))
    (show fr.1.2.2.1.len ≤ cap by omega) _ _ (fun r _ => h1 r)) ?_ le_rfl
  nlinarith

theorem initSt_ok (fr : (Frame Pl).T) (R : Tape Data) (cap : ℕ) (hc : R.len ≤ cap) :
    ((initSt : Program (p (Frame Pl) (a RowBank)) (St C A)).run h (fr, R)).OK
      (R, (Tape.tab R.len fun _ => zeroVal C, Tape.tab R.len fun _ => zeroVal A))
      ((R.len + 1) * (zeroWork C + zeroWork A + 20) + 30) cap := by
  have hl := len_ok (psnd_ok (h := h) (Frame Pl) (a RowBank) fr R cap) hc
  have hc' := tab_ok' (h := h) (s := p (Frame Pl) (a RowBank)) (body := zeroProg _ C) hl hc (fun _ => zeroVal C) (zeroWork C)
    (fun i _ => zero_ok h cap C _ _)
  have ha' := tab_ok' (h := h) (s := p (Frame Pl) (a RowBank)) (body := zeroProg _ A) hl hc (fun _ => zeroVal A) (zeroWork A)
    (fun i _ => zero_ok h cap A _ _)
  have := fork_ok h (psnd_ok (h := h) (Frame Pl) (a RowBank) fr R cap) (fork_ok h hc' ha')
  refine this.mono ?_ le_rfl
  nlinarith

theorem negV_ok {X : Ty} (V W : ℕ) (x : X.T) (row : Data) (hrow : row.len = W) (cap : ℕ)
    (hc : W + V + 3 ≤ cap) :
    ((Code.importClosed (MiddleGaugeReadoutRAM.applyGauge .left) : Program (p Cfg (Bank .left)) (Bank .left)).run h
      (negCfg V, row)).OK (negV V row) (500 * (W + 1) * (V + 1) + 1) cap := by
  have := import_ok (h := h) (r := ChildPort) ((MiddleGaugeReadoutRAM.applyGauge_ok .left 0 (0 - 1)
    (Tape.tab 1 (fun _ => (0 : ℕ))) (Tape.tab V (fun _ => ((0 : ℕ), (0 : ℕ)))) row).mono le_rfl
    (show row.len + (Tape.tab 1 (fun _ => (0 : ℕ))).len + (Tape.tab V (fun _ => ((0 : ℕ), (0 : ℕ)))).len + 2 ≤ cap
      by simp only [Tape.len_tab]; omega))
  refine this.mono ?_ le_rfl
  simp only [Tape.len_tab, hrow]
  nlinarith

theorem sign_ok (fr : (Frame Pl).T) (V W : ℕ) (hcfg : fr.2.1 = negCfg V) (s : (St C A).T) (cap : ℕ)
    (hW : ∀ k < s.1.len, (s.1.look k (Tape.empty _)).len = W) (hc : s.1.len + W + V + 3 ≤ cap) :
    ((sign : Program (p (Frame Pl) (St C A)) (St C A)).run h (fr, s)).OK
      (signV V fr.1.2.1.2 s.1, s.2) (s.1.len * (500 * (W + 1) * (V + 1) + 60) + 40) cap := by
  have hb : ∀ k < s.1.len, ((Code.ifz (dget (dsnd (dfst (dsnd (dfst (dfst (.atom .fst)))))) (.atom .snd))
        (dget (dfst (dsnd (.atom .fst))) (.atom .snd))
        (.comp (.fork (dfst (dsnd (dfst (.atom .fst)))) (dget (dfst (dsnd (.atom .fst))) (.atom .snd)))
          (.importClosed (MiddleGaugeReadoutRAM.applyGauge .left))) :
        Program (p (p (Frame Pl) (St C A)) w) RowBank).run h ((fr, s), k)).OK
        (if fr.1.2.1.2.look k 0 = 0 then s.1.look k (Tape.empty _) else negV V (s.1.look k (Tape.empty _)))
        (500 * (W + 1) * (V + 1) + 56) cap := by
    intro k hk
    have hk1 := pfst_ok (h := h) (p (Frame Pl) (St C A)) w (fr, s) k cap
    have hk2 := psnd_ok (h := h) (p (Frame Pl) (St C A)) w (fr, s) k cap
    have hpar := get_ok (snd_ok (fst_ok (snd_ok (fst_ok (fst_ok hk1))))) hk2
    have hrow := get_ok (fst_ok (snd_ok hk1)) hk2
    have hcf := fst_ok (snd_ok (fst_ok hk1))
    rw [hcfg] at hcf
    have := ifz_ok h hpar
      (y := if fr.1.2.1.2.look k 0 = 0 then s.1.look k (Tape.empty _) else negV V (s.1.look k (Tape.empty _)))
      (fun hz => by
        have hz' : fr.1.2.1.2.look k 0 = 0 := hz
        rw [if_pos hz']; exact hrow)
      (fun hz => by
        have hz' : ¬ fr.1.2.1.2.look k 0 = 0 := hz
        rw [if_neg hz']
        exact comp_ok h (fork_ok h hcf hrow) (negV_ok (X := p (p (Frame Pl) (St C A)) w) h V W ((fr, s), k) _ (hW k hk) cap (by omega)))
    refine this.mono ?_ le_rfl
    split_ifs <;> nlinarith
  have hl := len_ok (fst_ok (psnd_ok (h := h) (Frame Pl) (St C A) fr s cap)) (show s.1.len ≤ cap by omega)
  have ht := tab_ok' (s := p (Frame Pl) (St C A)) hl (show s.1.len ≤ cap by omega) _ _ hb
  have := fork_ok h ht (snd_ok (psnd_ok (h := h) (Frame Pl) (St C A) fr s cap))
  refine this.mono ?_ le_rfl
  nlinarith

theorem passStage_ok (down : Bool) (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (fr : (Frame Pl).T) (s v : (St C A).T) (wP cap : ℕ)
    (hp : ((pass prep mix add fin).run h ((fr.1.1.1, if down then fr.1.1.2.2 else fr.1.1.2.1), s)).OK v wP cap) :
    ((passStage down prep mix add fin).run h (fr, s)).OK v (wP + 30) cap := by
  have hT : ((if down then dsnd (dsnd (dfst (dfst (.atom .fst)))) else dfst (dsnd (dfst (dfst (.atom .fst)))) :
      Program (p (Frame Pl) (St C A)) (a Ev)).run h (fr, s)).OK
      (if down then fr.1.1.2.2 else fr.1.1.2.1) 9 cap := by
    cases down
    · exact fst_ok (snd_ok (fst_ok (fst_ok (afst_ok h _ cap))))
    · exact snd_ok (snd_ok (fst_ok (fst_ok (afst_ok h _ cap))))
  have := comp_ok h (fork_ok h (fork_ok h (fst_ok (fst_ok (fst_ok (pfst_ok (h := h) (Frame Pl) (St C A) fr s cap)))) hT)
    (psnd_ok (h := h) (Frame Pl) (St C A) fr s cap)) hp
  exact this.mono (by omega) le_rfl

theorem merge_ok (fr : (Frame Pl).T) (s : (St C A).T) (cap : ℕ)
    (hc : fr.2.2.len + s.1.len + 1 ≤ cap) :
    ((merge : Program (p (Frame Pl) (St C A)) (Bank .left)).run h (fr, s)).OK
      (mergeV fr.2.2.len s.1) (50 * (fr.2.2.len + 1) * (s.1.len + 1)) cap := by
  have h2 : ∀ l r, ((dget (dget (dget (dfst (dsnd (dfst (.atom .fst)))) (.atom .snd)) (dsnd (.atom .fst))) (dlit 0) :
      Program (p (p (p (Frame Pl) (St C A)) w) w) (c .left).a).run h (((fr, s), l), r)).OK
      (((s.1.look r (Tape.empty _)).look l (Tape.empty _)).look 0 (Tape.empty _)) 30 cap := by
    intro l r
    have hk1 := pfst_ok (h := h) (p (p (Frame Pl) (St C A)) w) w ((fr, s), l) r cap
    have hk2 := psnd_ok (h := h) (p (p (Frame Pl) (St C A)) w) w ((fr, s), l) r cap
    have := get_ok (get_ok (get_ok (fst_ok (snd_ok (fst_ok hk1))) hk2) (snd_ok hk1))
      (lit_ok (h := h) (s := p (p (p (Frame Pl) (St C A)) w) w) (((fr, s), l), r) 0 cap (by omega))
    exact this.mono (by omega) le_rfl
  have h1 : ∀ l, ((Code.tab (dlen (dfst (dsnd (.atom .fst))))
      (dget (dget (dget (dfst (dsnd (dfst (.atom .fst)))) (.atom .snd)) (dsnd (.atom .fst))) (dlit 0)) :
      Program (p (p (Frame Pl) (St C A)) w) (c .left).a.a).run h ((fr, s), l)).OK
      (Tape.tab s.1.len fun r => ((s.1.look r (Tape.empty _)).look l (Tape.empty _)).look 0 (Tape.empty _))
      (34 * s.1.len + 12) cap := by
    intro l
    have := tab_ok' (s := p (p (Frame Pl) (St C A)) w) (len_ok (fst_ok (snd_ok (pfst_ok (h := h) (p (Frame Pl) (St C A)) w (fr, s) l cap))) (show s.1.len ≤ cap by omega))
      (show s.1.len ≤ cap by omega) _ 30 (fun r _ => h2 l r)
    exact this.mono (by (try dsimp only); omega) le_rfl
  have := tab_ok' (s := p (Frame Pl) (St C A)) (len_ok (snd_ok (snd_ok (pfst_ok (h := h) (Frame Pl) (St C A) fr s cap))) (show fr.2.2.len ≤ cap by omega))
    (show fr.2.2.len ≤ cap by omega) _ _ (fun l _ => h1 l)
  refine this.mono ?_ le_rfl
  nlinarith

theorem readout_ok (fr : (Frame Pl).T) (Y0 : Data) (cap : ℕ)
    (hc : Y0.len + fr.1.2.2.1.len + fr.1.2.2.2.len + fr.1.2.1.1 + 2 ≤ cap) :
    ((readout : Program (p (Frame Pl) (Bank .left)) (Bank .left)).run h (fr, Y0)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2 : ℂ) ^ fr.1.2.1.1) fr.1.2.2.1 fr.1.2.2.2 Y0)
      (250 * (Y0.len + 1) * (fr.1.2.2.1.len + 1) * (fr.1.2.2.2.len + 1) + 15 * (fr.1.2.1.1 + 1) + 40) cap := by
  have he := comp_ok h (fst_ok (fst_ok (snd_ok (fst_ok (pfst_ok (h := h) (Frame Pl) (Bank .left) fr Y0 cap)))))
    (import_ok (h := h) (MiddleGaugeReadoutRAM.twoPower_ok fr.1.2.1.1 cap (by omega)))
  have hcfg := fork_ok h (fork_ok h (lit_ok (h := h) (s := p (Frame Pl) (Bank .left)) (fr, Y0) 1 cap (by omega))
    (fork_ok h he (framePG_ok (X := Bank .left) h fr Y0 cap))) (psnd_ok (h := h) (Frame Pl) (Bank .left) fr Y0 cap)
  have hg := import_ok (h := h) (r := ChildPort) ((MiddleGaugeReadoutRAM.applyGauge_ok .left 1 ((2 : ℂ) ^ fr.1.2.1.1)
    fr.1.2.2.1 fr.1.2.2.2 Y0).mono le_rfl
    (show Y0.len + fr.1.2.2.1.len + fr.1.2.2.2.len + 2 ≤ cap by omega))
  exact (comp_ok h hcfg hg).mono (by (try dsimp only); omega) le_rfl

end StageOK

/-! ## The bank bill -/

/-- Overhead of one bank beyond the three passes. -/
def bankWork (W n V e zc za : ℕ) : ℕ :=
  V * 10 + 60 + (250 * (W + 1) * (n + 1) * (V + 1) + 30) + 50 * (n + 1) * (W + 1) +
    ((n + 1) * (zc + za + 20) + 30) + 3 * (n * (500 * (W + 1) * (V + 1) + 60) + 40) + 90 +
    50 * (W + 1) * (n + 1) + (250 * (W + 1) * (n + 1) * (V + 1) + 15 * (e + 1) + 40) + 100

section BankOK
variable (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (h : Handler ChildPort)

/-- The frame of a bank run. -/
def frameOf (bp : (BPlan Pl).T) (U : Data) : (Frame Pl).T := (bp, (negCfg bp.2.2.2.len, U))

/-- The state entering the first pass. -/
def state0 (bp : (BPlan Pl).T) (U : Data) : (St C A).T :=
  let R0 := splitV bp.2.2.1.len (MiddleGaugeReadoutRAM.image 0 1 bp.2.2.1 bp.2.2.2 U)
  (signV bp.2.2.2.len bp.2.1.2 R0, (Tape.tab R0.len fun _ => zeroVal C, Tape.tab R0.len fun _ => zeroVal A))

/-- The grade sign on the rows of a state. -/
def signSt (bp : (BPlan Pl).T) (s : (St C A).T) : (St C A).T := (signV bp.2.2.2.len bp.2.1.2 s.1, s.2)

theorem image_len (mode : ℕ) (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U : Data) :
    (MiddleGaugeReadoutRAM.image mode c P G U).len = U.len := by
  simp [MiddleGaugeReadoutRAM.image]

theorem splitV_len (n : ℕ) (X : Data) : (splitV n X).len = n := by simp [splitV]

theorem splitV_row (n : ℕ) (X : Data) (k : ℕ) (hk : k < n) :
    ((splitV n X).look k (Tape.empty _)).len = X.len := by
  simp [splitV, Tape.look_tab, hk]

theorem signV_len (V : ℕ) (par : Tape ℕ) (R : Tape Data) : (signV V par R).len = R.len := by
  simp [signV]

theorem mergeV_len (W : ℕ) (R : Tape Data) : (mergeV W R).len = W := by simp [mergeV]

/-- The bank program is OK, given the three pass runs. -/
theorem bank_ok (bp : (BPlan Pl).T) (U : Data) (cap : ℕ) (s1 s2 s3 : (St C A).T) (w1 w2 w3 : ℕ)
    (hp1 : ((pass prep mix add fin).run h ((bp.1.1, bp.1.2.1), state0 bp U)).OK s1 w1 cap)
    (hp2 : ((pass prep mix add fin).run h ((bp.1.1, bp.1.2.2), signSt bp s1)).OK s2 w2 cap)
    (hp3 : ((pass prep mix add fin).run h ((bp.1.1, bp.1.2.1), signSt bp s2)).OK s3 w3 cap)
    (hl1 : s1.1.len = bp.2.2.1.len) (hl2 : s2.1.len = bp.2.2.1.len) (hl3 : s3.1.len = bp.2.2.1.len)
    (hw1 : ∀ k < s1.1.len, (s1.1.look k (Tape.empty _)).len = U.len)
    (hw2 : ∀ k < s2.1.len, (s2.1.look k (Tape.empty _)).len = U.len)
    (hcap : U.len + bp.2.2.1.len + bp.2.2.2.len + bp.2.1.1 + 3 ≤ cap) :
    ((bank prep mix add fin).run h (bp, U)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2 : ℂ) ^ bp.2.1.1) bp.2.2.1 bp.2.2.2 (mergeV U.len s3.1))
      (bankWork U.len bp.2.2.1.len bp.2.2.2.len bp.2.1.1 (zeroWork C) (zeroWork A) + w1 + w2 + w3) cap := by
  set fr := frameOf bp U with hfr
  set n := bp.2.2.1.len
  set V := bp.2.2.2.len
  set X0 := MiddleGaugeReadoutRAM.image 0 1 bp.2.2.1 bp.2.2.2 U
  have hX0 : X0.len = U.len := image_len _ _ _ _ _
  set R0 := splitV n X0
  have hR0 : R0.len = n := splitV_len _ _
  have e1 := init_ok (Pl := Pl) h bp U cap (by omega)
  have e2 := thn_ok (gauge0_ok h fr U cap (by simp only [fr, frameOf]; omega))
  have e3 := thn_ok (split_ok h fr X0 cap (by simp only [fr, frameOf]; omega))
  have e4 := thn_ok (initSt_ok (C := C) (A := A) h fr R0 cap (by omega))
  have e5 := thn_ok (sign_ok h fr V U.len rfl
    (R0, (Tape.tab R0.len fun _ => zeroVal C, Tape.tab R0.len fun _ => zeroVal A)) cap
    (fun k hk => by rw [splitV_row _ _ _ (by simpa [R0, hR0] using hk), hX0]) (by simp only [R0, hR0]; omega))
  have e6 := thn_ok (passStage_ok h false prep mix add fin fr _ _ w1 cap hp1)
  have e7 := thn_ok (sign_ok h fr V U.len rfl s1 cap hw1 (by omega))
  have e8 := thn_ok (passStage_ok h true prep mix add fin fr _ _ w2 cap hp2)
  have e9 := thn_ok (sign_ok h fr V U.len rfl s2 cap hw2 (by omega))
  have e10 := thn_ok (passStage_ok h false prep mix add fin fr _ _ w3 cap hp3)
  have e11 := thn_ok (merge_ok h fr s3 cap (by simp only [fr, frameOf]; omega))
  have e12 := readout_ok h fr (mergeV U.len s3.1) cap (by simp only [fr, frameOf, mergeV_len]; omega)
  have := comp_ok h e1 (comp_ok h e2 (comp_ok h e3 (comp_ok h e4 (comp_ok h e5 (comp_ok h e6
    (comp_ok h e7 (comp_ok h e8 (comp_ok h e9 (comp_ok h e10 (comp_ok h e11 e12))))))))))
  refine this.mono ?_ le_rfl
  simp only [fr, frameOf, mergeV_len, hl1, hl2, hl3, hR0, hX0, bankWork]
  nlinarith

end BankOK

end
end Cube.BankRAM


