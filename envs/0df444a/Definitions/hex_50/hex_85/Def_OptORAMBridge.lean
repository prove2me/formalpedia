-- Prove2me | Definitions.hex_50.hex_85.Def_OptORAMBridge
-- name    : OptORAMBridge
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-12T18:21:56.575006+00:00
-- url     : https://prove2.me/theorems/50852d10-a204-51e2-b76b-c2d3698fbd77
-- title:
--   OptORAMa headline: data controller, its law and the world/controller relation
-- statement:
--   the controller as plain data (`PData.VAccM/νAccM/progAccM`), its law `cLaw`, the world/controller relation `RelA`, the step predicate `WSim.StepRel`, and `Headline.Pub.{MI,VI,νI,progI, cLawI,RelI,StepI}`, and `fPv` (P's fuel).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld

-- Definitions for the OptORAMa headline split: the controller as plain data (`PData.νAccM`/`progAccM`),
-- the controller law `cLaw`, the world/controller relation `RelA`, and the step relation `WSim.StepRel`
-- (abbreviations `Headline.Pub.*`).
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def Sorted (xs : List (Ent w)) : Prop := xs.Pairwise fun a b => key a ≤ key b
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def SortedL (m : Mem w) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n + 1, i, c => (c % 2 = 1 → Sorted (arr m (lA i) (2 ^ i))) ∧ SortedL m n (i + 1) (c / 2)
def DInv (m : Mem w) (lv c bB nB : ℕ) : Prop := SortedL m lv 0 c ∧ Sorted (arr m bB nB)
def dview (m : Mem w) (lv c bB nB : ℕ) : List (Ent w) := viewL m lv 0 c ++ arr m bB nB
def Rep (m : Mem w) (lv c bB nB : ℕ) (L : List (Ent w)) : Prop :=
  DInv m lv c bB nB ∧ ∀ k, (dview m lv c bB nB).find? (fk k) = L.find? (fk k)
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.PProc
open OblivRAM Headline.Dict Headline.PExec
variable {w : ℕ} {σ : Type}
inductive PIns (σ : Type) (w : ℕ) where
  | acc (q : σ → LReq w) (u : σ → Word w → Trace → σ)
  | up (u : σ → σ)
def cntQ : List (PIns σ w) → ℕ
  | [] => 0
  | .acc _ _ :: p => cntQ p + 1
  | .up _ :: p => cntQ p
end Headline.PProc
end
section
set_option autoImplicit false
namespace CombX.Call
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap
variable {w : ℕ}
def setCnt (r : Regs w 990) (x : ℕ) : Regs w 990 :=
  Function.update (Function.update r iLo (Word.ofNat w x)) iHi (Word.ofNat w (x / 2 ^ w))
def view (b Sp : ℕ) (mem : Mem w) : Mem w := fun a => if a < Sp then mem (b + a) else Word.zero w
def merge (b Sp : ℕ) (mem mi : Mem w) : Mem w :=
  fun x => if b ≤ x ∧ x < b + Sp then mi (x - b) else mem x
structure CallS (w : ℕ) where
  M : Machine w 960
  base : ℕ
  Sp : ℕ
  C : ℕ
  ret : Regs w 990 → Regs w 990
def post (c : CallS w) (r : Regs w 990) (ri : Regs w 960) (k : ℕ) : Regs w 990 :=
  c.ret (setCnt (ext r ri) (cnt r + k))
end CombX.Call
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap
variable {w : ℕ}
section K
variable {K : ℕ}
def gpost (c : GCallS w K) (r : Regs w 1021) (ri : Regs w K) (k : ℕ) : Regs w 1021 :=
  c.ret (setG (ext r ri) (gcnt r + k))
end K
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.DOpP
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec
variable {w : ℕ}
def dstepR (r : Regs w 1021) (s : DS w) (g k : ℕ) : Regs w 1021 :=
  setMd (setPc (setDS (setG r g) s) k) 0
def dctl : List (LIns (DS w) w) → Regs w 1021 → Hist w → Regs w 1021
  | [], r, _ => r
  | .up u :: q, r, hs => dctl q (setPc (setDS r (u (getDS r))) (pcOf r + 1)) hs
  | .rd _ u :: q, r, hs => dctl q (dstepR r (u (getDS r) (hs.headD (Word.zero w, [])).1)
      (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)) hs.tail
  | .wr _ _ u :: q, r, hs => dctl q (dstepR r (u (getDS r))
      (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)) hs.tail
def gok (Sp C : ℕ) : ℕ → Hist w → Bool
  | _, [] => true
  | g, x :: hs => decide (∀ e ∈ x.2, e.2 < Sp) && decide (g + x.2.length ≤ C) &&
      gok Sp C (g + x.2.length) hs
def trs (hs : Hist w) : Trace := (hs.map Prod.snd).flatten
end Headline.DOpP
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall
variable {w : ℕ}
def ldW (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (k : ℕ) : Regs w 1021 := fun j =>
  if 3 ≤ j.val ∧ j.val < 3 + k then mem (sb + (j.val - 3)) else r j
def svMem (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (k : ℕ) : Mem w := fun x =>
  if sb ≤ x ∧ x < sb + k then r (wI (x - sb)) else mem x
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.Flat
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop
variable {w : ℕ}
def glS : GOp w → ℕ → Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace
  | .rd a u, j, R, pm => (nxL R j (u (getDS R) (pm a)), pm, [(false, a)])
  | .wr a v, j, R, pm => (nxL R j (getDS R), Function.update pm a (v (getDS R)), [(true, a)])
  | .nop, j, R, pm => (nxL R j (getDS R), pm, [])
end Headline.Flat
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
def zW (r : Regs w 1021) (k : ℕ) : Regs w 1021 := ldW 0 r (fun _ => Word.zero w) k
end Headline.BCall
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat
variable {w : ℕ}
def Halted (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 0 ∧ (r 1).val = 2 ^ w - 1 ∧ Ok c r
end Headline.Access
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
abbrev CS (w : ℕ) := Option (Regs w 1021 × Mem w × Trace) × DS w × Hist w
section form
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
def detU (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (x : CS w) : CS w :=
  (x.1.map fun z => ((d z.1 z.2.1).1, (d z.1 z.2.1).2.1, z.2.2 ++ (d z.1 z.2.1).2.2), x.2)
def liftD : LIns (DS w) w → PIns (CS w) w
  | .rd a u => .acc (fun x => (false, a x.2.1, Word.zero w)) (fun x v t => (x.1, u x.2.1 v, x.2.2 ++ [(v, t)]))
  | .wr a v u => .acc (fun x => (true, a x.2.1, v x.2.1)) (fun x b t => (x.1, u x.2.1, x.2.2 ++ [(b, t)]))
  | .up u => .up fun x => (x.1, u x.2.1, x.2.2)
def startU (x : CS w) : CS w := (x.1, (x.1.map fun z => getDS z.1).getD x.2.1, [])
def finD (p : List (LIns (DS w) w)) (C : ℕ) (x : CS w) : CS w :=
  match x.1 with
  | some (rh, mh, t) =>
    if gok SpP C (gcnt rh) x.2.2 = true then
      (some (dctl p rh x.2.2, mh, t ++ relT bP (trs x.2.2)), x.2)
    else (none, x.2)
  | none => x
def dopProg (p : List (LIns (DS w) w)) (C : ℕ) : List (PIns (CS w) w) :=
  PIns.up startU :: (p.map liftD ++ [PIns.up (finD bP SpP p C)])
variable (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
include hdis
end form
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
noncomputable def ccD (c : GCallS w 990) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
    (t : Fin f → Tape.Coin c.M) (rh : Regs w 1021) (mh : Mem w) : Option (Regs w 1021 × Mem w × Trace) :=
  match Tape.detRun c.M O f t (rd hC9 (nxt (setLx (ldW sb rh mh 990) 990))) (view c.base c.Sp mh) with
  | none => none
  | some (ri, mi, ti) =>
    if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt (nxt (setLx (ldW sb rh mh 990) 990)) + ti.length ≤ c.C then
      some (nxt2 (setLx (gpost c (nxt (setLx (ldW sb rh mh 990) 990)) ri ti.length) 990),
        svMem sb (gpost c (nxt (setLx (ldW sb rh mh 990) 990)) ri ti.length) (merge c.base c.Sp mh mi) 990,
        ldTr sb 990 ++ (relT c.base ti ++ svTr sb 990))
    else none
noncomputable def ccU (c : GCallS w 990) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
    (t : Fin f → Tape.Coin c.M) (x : CS w) : CS w :=
  (x.1.bind fun z => (ccD O c sb f nxt nxt2 t z.1 z.2.1).map fun y => (y.1, y.2.1, z.2.2 ++ y.2.2), x.2)
end ccall
end Headline.PForm
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall
variable {w : ℕ}
section mrun
open Headline.Access Headline.Rebuild
abbrev MS (w : ℕ) := Hist w × CS w
def liftH : PIns (CS w) w → PIns (MS w) w
  | .acc q u => .acc (fun x => q x.2) (fun x v t => (x.1, u x.2 v t))
  | .up u => .up fun x => (x.1, u x.2)
def reqU {NL : ℕ} (A : Adversary w NL) (x : MS w) : MS w :=
  (x.1, x.2.1.map (fun z => (setIn z.1 (A x.1).encode, z.2.1, [])), x.2.2)
open Classical in
noncomputable def endU (c : ℕ) (x : MS w) : MS w :=
  match x.2.1 with
  | some (rh, _, t) => if Halted (c + 1) rh then (x.1 ++ [(rh 0, t)], x.2) else (x.1, none, x.2.2)
  | none => x
def VT (V : ℕ → Type) : ℕ → ℕ → Type
  | 0, _ => Unit
  | T + 1, c => V c × VT V T (c + 1)
def pairVT {V : ℕ → Type} {T c : ℕ} (a : V c) (b : VT V T (c + 1)) : VT V (T + 1) c := (a, b)
noncomputable def muT {V : ℕ → Type} (ν : ∀ c, PMF (V c)) : ∀ T c, PMF (VT V T c)
  | 0, _ => PMF.pure ()
  | T + 1, c => (ν c).bind fun a => (muT ν T (c + 1)).map (pairVT a)
noncomputable def progM {V : ℕ → Type} (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL) :
    ∀ T c, VT V T c → List (PIns (MS w) w)
  | 0, _, _ => []
  | T + 1, c, v => PIns.up (reqU A) :: ((prog c v.1).map liftH ++ PIns.up (endU c) :: progM prog A T (c + 1) v.2)
noncomputable def s0 : MS w :=
  ([], some (fun _ => Word.zero w, fun _ => Word.zero w, []), (getDS (fun _ => Word.zero w), []))
end mrun
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.BCall
variable {w : ℕ}
section pcall
noncomputable def pcD (O : Oracle w) (c : GCallS w 990) (f : ℕ)
    (pre post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (t : Fin f → Tape.Coin c.M)
    (rh : Regs w 1021) (mh : Mem w) : Option (Regs w 1021 × Mem w × Trace) :=
  match Tape.detRun c.M O f t (rd hC9 (pre rh mh).1) (view c.base c.Sp (pre rh mh).2.1) with
  | none => none
  | some (ri, mi, ti) =>
    if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt (pre rh mh).1 + ti.length ≤ c.C then
      some ((post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).1,
        (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.1,
        (pre rh mh).2.2 ++ (relT c.base ti ++
          (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.2))
    else none
noncomputable def pcU (O : Oracle w) (c : GCallS w 990) (f : ℕ)
    (pre post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (t : Fin f → Tape.Coin c.M)
    (x : CS w) : CS w :=
  (x.1.bind fun z => (pcD O c f pre post t z.1 z.2.1).map fun y => (y.1, y.2.1, z.2.2 ++ y.2.2), x.2)
end pcall
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Access Headline.DOp Headline.DOpP
variable {w : ℕ}
def mkS (s : ℕ → Bool) (e : Ent w) : Ent w := if s (key e) = true then stampE e else e
def lvM {m₁ m₂ : ℕ} (i : ℕ) (s : ℕ → Bool) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    List (Ent w) :=
  (lvE i S₁ S₂).map (mkS s)
def lvCnt (i : ℕ) (B : List (Ent w)) : ℕ :=
  B.countP fun e => realE e && decide (tagLev (e 1) = i)
section inv
variable {m₁ m₂ : ℕ} (L : ℕ) (live : ℕ → Bool) (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
def LS (σ : ℕ → ℕ → Bool) (e : Ent w) : Prop :=
  ∃ i < L, live i = true ∧ e ∈ lvM i (σ i) (St i).1 (St i).2
structure BOk (σ : ℕ → ℕ → Bool) (B : List (Ent w)) : Prop where
  sorted : Dict.Sorted B
  memb : ∀ e, key e < 2 ^ w - 1 → (e ∈ B ↔ LS L live St σ e)
  first : ∀ k e, B.find? (fk k) = some e → k < 2 ^ w - 1 →
    ∀ e', LS L live St σ e' → key e' = k → (e 1).val ≤ (e' 1).val
  cnt : ∀ i, lvCnt i B ≤ m₁ + m₂
end inv
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
noncomputable def fPv : ℕ := Classical.choose (Classical.choose_spec (pex (N := N) (lam := lam) hC h))
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section run
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def fBv (i : ℕ) : ℕ := if i < KK N lam then fCv hX h i else 0
end run
end Headline.HBud
end
section
set_option autoImplicit false
namespace Headline.WIdeal
open OblivRAM Headline.Dict Headline.PExec Headline.PProc
variable {w : ℕ}
section ievl
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
def iD (r : Req w NP) (D : Fin NP → Word w) : Fin NP → Word w :=
  if r.isWrite then Function.update D r.addr r.data else D
def ievl : List (PIns σ w) → σ → (Fin NP → Word w) → (ℕ → Trace) → ℕ →
    σ × (Fin NP → Word w) × Hist w × List (LReq w)
  | [], s, D, _, _ => (s, D, [], [])
  | .up u :: p, s, D, S, i => ievl p (u s) D S i
  | .acc q u :: p, s, D, S, i =>
    ((ievl p (u s (D (toReq NP hNP (q s)).addr) (S i)) (iD NP (toReq NP hNP (q s)) D) S (i + 1)).1,
     (ievl p (u s (D (toReq NP hNP (q s)).addr) (S i)) (iD NP (toReq NP hNP (q s)) D) S (i + 1)).2.1,
     (D (toReq NP hNP (q s)).addr, S i) ::
       (ievl p (u s (D (toReq NP hNP (q s)).addr) (S i)) (iD NP (toReq NP hNP (q s)) D) S (i + 1)).2.2.1,
     q s :: (ievl p (u s (D (toReq NP hNP (q s)).addr) (S i)) (iD NP (toReq NP hNP (q s)) D) S (i + 1)).2.2.2)
end ievl
section multi
open Headline.PRun Headline.PForm
variable (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type} (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w))
  {NL : ℕ} (A : Adversary w NL) (S : ℕ → Trace)
def kO (x : MS w) : Option (Hist w) :=
  match x with
  | (h, some _, _) => some h
  | _ => none
abbrev CSt (w NP : ℕ) := MS w × (Fin NP → Word w) × ℕ
noncomputable def cacc (c : ℕ) (a : V c) (x : CSt w NP) : CSt w NP :=
  (endU c (ievl NP hNP ((prog c a).map liftH) (reqU A x.1) x.2.1 S x.2.2).1,
   (ievl NP hNP ((prog c a).map liftH) (reqU A x.1) x.2.1 S x.2.2).2.1,
   x.2.2 + cntQ (prog c a))
noncomputable def cLaw (T c : ℕ) (x : CSt w NP) : PMF (Option (Hist w)) :=
  (muT ν T c).map fun v => kO (ievl NP hNP (progM prog A T c v) x.1 x.2.1 S x.2.2).1
end multi
end Headline.WIdeal
end
section
set_option autoImplicit false
namespace Headline.WSim
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
variable {w K m₁ m₂ : ℕ}
section flag
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
def Bad (ω : P.St) : Prop := ω.dead = true ∨ ω.flag = true
end flag
section sim
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type}
  (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL)
  (S : ℕ → Trace) (accW : ℕ → List (Ev P.Lab)) (Rel : ℕ → P.St → CSt w NP → Prop)
def StepRel (c : ℕ) : Prop :=
  ∀ ω x, Rel c ω x → ¬ Bad P ω →
    ∀ (f : P.St → PMF (Option (Hist w × Bool))) (g : CSt w NP → PMF (Option (Hist w))) (h : Hist w),
      (∀ ω' x', Rel (c + 1) ω' x' → ¬ Bad P ω' → f ω' (some (h, false)) ≤ g x' (some h)) →
      (∀ ω', Bad P ω' → f ω' (some (h, false)) = 0) →
      ((runF P 0 O (accW c) ω).bind f) (some (h, false)) ≤
        ((ν c).bind fun a => g (cacc NP hNP prog A S c a x)) (some h)
end sim
end Headline.WSim
end
section
set_option autoImplicit false
namespace Headline.WDoom
open OblivRAM OblivHT OblivHT2 Headline.WOram Headline.WSim Headline.WIdeal Headline.PProc Headline.PRun
variable {w K m₁ m₂ : ℕ}
section doom
variable (P : WPar w K m₁ m₂) (O : Oracle w)
def Doom (l : List (Ev P.Lab)) (ω : P.St) : Prop := ∀ ω' ∈ (runF P 0 O l ω).support, Bad P ω'
end doom
end Headline.WDoom
end
section
set_option autoImplicit false
namespace Headline.WReach
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.WOram Headline.WSim Headline.WDoom
variable {w K m₁ m₂ : ℕ}
section lk
variable {n : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
def advQ (I : Fin n → Elem w) (qs : List (Option (Word w))) : OblivHT.Adversary w n :=
  ⟨I, fun h => qs.getD h.length none⟩
end lk
section reach
variable (P : WPar w K m₁ m₂) (O : Oracle w)
def Reach (X : ℕ) (x : WSys.XSt w K m₁ m₂) : Prop :=
  ∃ (I : Fin (P.n X) → Elem w) (qs : List (Option (Word w))) (r1 : Regs w K) (mem1 : Mem w),
    some (r1, mem1, x.tb) ∈ ((P.M X).run O (P.fu X) (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support ∧
    x.S₁ = readArrAt (3 * P.n X) m₁ mem1 ∧ x.S₂ = readArrAt (3 * P.n X + 3 * m₁) m₂ mem1 ∧
    some (x.r, x.mem, x.h) ∈
      (realLookupsX (P.M X) (P.fu X) O (advQ I qs) x.S₁ x.S₂ qs.length r1 mem1 []).support
end reach
end Headline.WReach
end
section
set_option autoImplicit false
namespace Headline.WMark
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WOL Headline.Rebuild
variable {w : ℕ}
def MarkInv (P : Pub w) (X : ℕ) (lg : List (ℕ × ℕ)) (t : ℕ) (s : ℕ → Bool) : Prop :=
  ∀ k, k < 2 ^ w - 1 → (s k = true ↔ ∃ q ∈ lg, X * P.p0 ≤ q.1 ∧ q.1 < t ∧ q.2 = k)
end Headline.WMark
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section sched
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
def restA (c : ℕ) : List (Ev Lab) := (List.range' c (T - c)).flatMap (acc P0 K G T)
end sched
def sumLen (L : List Trace) (i : ℕ) : ℕ := ((List.range i).map fun k => (L.getD k []).length).sum
structure BP where
  P0 : ℕ
  KL : ℕ
  T : ℕ
  L : List Trace
  lv : ℕ
  bB : ℕ
  cDf : ℕ → ℕ
  nEf : ℕ → ℕ
  ipF : ℕ → ℕ
section rel
open Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec
variable {w m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (P : WPar w 990 m₁ m₂)
  (ρ : P.R → WOL.WR w) (O : Oracle w)
def DVG (c : ℕ) (ω : P.St) (D : Fin a.NP → Word w) (Φ : List (Ent w) → Prop) : Prop :=
  ∃ (mL : Mem w) (σ : ℕ → ℕ → Bool) (St : ℕ → (Fin m₁ → OblivHT.Elem w) × (Fin m₂ → OblivHT.Elem w)),
    (∀ j : Fin a.NP, D j = mL j) ∧
    Rep mL b.lv (b.cDf c) b.bB (b.nEf c) ((ρ ω.r).V ++ arr mL b.bB (b.nEf c)) ∧
    (∀ e ∈ (ρ ω.r).V, tagSt (e 1) = 0) ∧
    BOk a.L (a.full c) St σ (arr mL b.bB (b.nEf c)) ∧
    (∀ j < a.L, a.full c j = true → ∀ x, ω.sl (bt b.KL (c / b.P0) j) = .real x → St j = (x.S₁, x.S₂)) ∧
    (∀ j < a.L, a.full c j = true →
      MarkInv Pb (bt b.KL (c / b.P0) j) (ρ ω.r).lg (c / b.P0 * b.P0) (σ j)) ∧
    Φ ((ρ ω.r).V ++ arr mL b.bB (b.nEf c))
def SlotG (c j : ℕ) (ω : P.St) (mh : Mem w) : Prop :=
  ∃ x, ω.sl (bt b.KL (c / b.P0) j) = .real x ∧
    (∀ k : Fin (990 + 3), 3 ≤ k.val → x.r k = mh (a.csb j + (k.val - 3))) ∧
    x.mem = view (a.cbase j) (a.cSp j) mh ∧ WReach.Reach P O (bt b.KL (c / b.P0) j) x ∧
    badX (ω.gl (bt b.KL (c / b.P0) j)) x.S₁ x.S₂ = false
def VL (P0 c e : ℕ) (r : WOL.WR w) : Prop :=
  ∀ k, k < 2 ^ w - 1 → ((∃ x ∈ r.V, key x = k) ↔ ∃ q ∈ r.lg, c / P0 * P0 ≤ q.1 ∧ q.1 < e ∧ q.2 = k)
def GoodB (c : ℕ) (ω : P.St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = (ρ ω.r).h ∧ (ρ ω.r).c = c ∧ phOf rh = 0 ∧ Ok c rh ∧
    x.2.2 = (ρ ω.r).ip ∧ (ρ ω.r).ip = b.ipF c ∧ (ρ ω.r).L = b.L ∧ gcnt rh ≤ sumLen b.L x.2.2 ∧
    DVG a Pb b P ρ c ω x.2.1 (fun _ => True) ∧
    (∀ j < a.L, a.full c j = true → c < b.T → SlotG a b P O c j ω mh) ∧
    (∀ q ∈ (ρ ω.r).lg, q.1 < c) ∧ (ρ ω.r).wt = [] ∧ VL b.P0 c c (ρ ω.r)
def RelA (G : Glue P.Lab) (c : ℕ) (ω : P.St) (x : CSt w a.NP) : Prop :=
  Doom P O (restA b.P0 b.KL G b.T c) ω ∨ GoodB a Pb b P ρ O c ω x
end rel
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section gen
variable {w : ℕ} (I : Inst.IPar w)
def bpG (T : ℕ) (L : List Trace) (ip : ℕ → ℕ) : BP where
  P0 := I.P0
  KL := I.K
  T := T
  L := L
  lv := I.lv
  bB := I.bB
  cDf := cDs (due I.P0)
  nEf := nEs (due I.P0) I.nE
  ipF := ip
end gen
section data
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev bpI (T : ℕ) (L : List Trace) : BP := bpG (hJ hX hC h) T L (ipI hX hC h)
end data
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.PData
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Access Headline.BCall Headline.Rebuild Headline.PProc Headline.PForm Headline.PRun
variable {w : ℕ}
abbrev DD (w : ℕ) : Type 1 := Σ V : Type, PMF V × (V → List (PIns (CS w) w))
noncomputable def ddDet (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) : DD w :=
  ⟨Unit, PMF.pure (), fun _ => [PIns.up (detU d)]⟩
noncomputable def ddSkip (u : Regs w 1021 → Regs w 1021) : DD w := ddDet fun r m => (u r, m, [])
noncomputable def ddBot : DD w := ⟨Unit, PMF.pure (), fun _ => [PIns.up fun x => (none, x.2)]⟩
noncomputable def ddId : DD w := ⟨Unit, PMF.pure (), fun _ => []⟩
noncomputable def ddComp (x y : DD w) : DD w :=
  ⟨x.1 × y.1, x.2.1.bind fun a => y.2.1.map fun b => (a, b), fun v => x.2.2 v.1 ++ y.2.2 v.2⟩
noncomputable def ddDop (bP SpP : ℕ) (p : List (LIns (DS w) w)) (C : ℕ) : DD w :=
  ⟨Unit, PMF.pure (), fun _ => dopProg bP SpP p C⟩
noncomputable def ddCC (O : Oracle w) (c : GCallS w 990) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) :
    DD w :=
  ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _, fun t => [PIns.up (ccU O c sb f nxt nxt2 t)]⟩
noncomputable def ddPC (O : Oracle w) (c : GCallS w 990) (f : ℕ)
    (pre post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) : DD w :=
  ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _, fun t => [PIns.up (pcU O c f pre post t)]⟩
noncomputable def ddCirc (c : PerfORAM.EmbedR.Circ w) (d : Regs w 1021 → Mem w → Regs w 1021 × Trace) : DD w :=
  ⟨OblivCircuit.Circuit.Tape c, PMF.uniformOfFintype _, fun t => [PIns.up (detU fun r m =>
    (PerfORAM.EmbedR.setIdx (d r m).1 c.length, OblivCircuit.Circuit.run c t m,
      (d r m).2 ++ PerfORAM.EmbedR.circTrace c))]⟩
noncomputable def ddChain (s : ℕ → DD w) : ℕ → DD w
  | 0 => ddId
  | n + 1 => ddComp (ddChain s n) (s n)
noncomputable def ddLoop (bP SpP C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (n : ℕ) : DD w :=
  ddChain (fun j => if j < n then ddComp (ddDop bP SpP (q j) C) (ddDet fun r m => glS (g j) j r m)
    else ddBot) n
section acc
variable (a : APar w) (O : Oracle w) (fC : ℕ → ℕ)
noncomputable def ddLev (c j : ℕ) : DD w :=
  if j < a.L then
    (if a.full c j = true then ddComp (ddSkip (lvU a)) (ddCC O (cLev a c j) (a.csb j) (fC j) ldU svU)
    else ddSkip (lvU a))
  else ddBot
noncomputable def ddAccSL (c : ℕ) (L : DD w) : DD w :=
  ddComp (ddSkip entU)
    (ddComp (ddDop a.baseP a.SpP (a.pL c) (a.CP c))
      (ddComp (ddSkip lkU)
        (ddComp (ddDet fun r m => (spU (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
          (ddComp L
            (ddComp (ddDet fun r m => (riU (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
              (ddComp (ddDop a.baseP a.SpP (a.pI c) (a.CP c)) (ddSkip finU)))))))
noncomputable def ddLoopL (c : ℕ) : DD w := ddComp (ddChain (ddLev a O fC c) a.L) (ddSkip (lvU a))
noncomputable def ddAccS (c : ℕ) : DD w := ddAccSL a c (ddLoopL a O fC c)
noncomputable def ddAccF (c : ℕ) : DD w :=
  ddComp (ddAccS a O fC c) (ddComp (ddSkip (dueU a)) (ddSkip ansU))
end acc
section reb
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB fE fC : ℕ → ℕ)
noncomputable def ddLevX (c j : ℕ) : DD w :=
  if j < a.L then
    (if p.xl c j = true then
      ddComp (ddSkip (xlU a p))
        (ddPC O (cExt a p c j) (fE j) (fun r m => (ldE (setLx (ldW (a.csb j) r m 990) 990), m, ldTr (a.csb j) 990))
          (fun r m => (r, m, [])))
    else ddSkip (xlU a p))
  else ddBot
noncomputable def ddZ (k : ℕ) : Regs w 1021 → Mem w → Regs w 1021 × Trace :=
  fun r _ => (setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1), [])
noncomputable def ddRbL (c : ℕ) (X E B : DD w) : DD w :=
  ddComp (ddSkip r10U)
  (ddComp X
  (ddComp (ddSkip fun r => setLx (setPh r 13) 0)
  (ddComp (ddDet fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))
  (ddComp (ddCirc (p.cA c) (ddZ 14))
  (ddComp (ddSkip fun r => setLv (setLx (setPh r 16) 0) 0)
  (ddComp E
  (ddComp (ddSkip (xlU a p))
  (ddComp (ddCirc (p.cB c) (ddZ 19))
  (ddComp (ddSkip fun r => setLx (setPh r 21) 0)
  (ddComp (ddPC O (cBld a p c) (fB (p.tj c)) (fun r m => (bnx (setLx (zW r 990) 990), m, []))
      (fun r m => ((fun r => setLx (setPh r 24) 0) (setLx r 990), svMem (a.csb (p.tj c)) r m 990,
        svTr (a.csb (p.tj c)) 990)))
  (ddComp (ddCirc (p.cC c) (ddZ 24))
  (ddComp (ddSkip fun r => setLx (setPh r 26) 0)
  (ddComp (ddDet fun r m => (bI (setLx (ldW a.sbP r m 990) 990), m, ldTr a.sbP 990))
  (ddComp B
    (ddSkip fun r => setPh r 11)))))))))))))))
noncomputable def ddRb (c : ℕ) : DD w :=
  ddRbL a p O fB c (ddLoop a.baseP a.SpP (p.CX c) (qX p.xa0) (gX p.xout) p.nX) (ddChain (ddLevX a p O fE c) a.L)
    (ddLoop a.baseP a.SpP (p.CB c) (qB p.bB) (gB p.src) (p.nB c + 1))
noncomputable def ddAccR (c : ℕ) : DD w :=
  ddComp (ddAccS (withR a p) O fC c)
    (ddComp (ddSkip (dueU (withR a p))) (ddComp (ddRb a p O fB fE (c + 1)) (ddSkip ansU)))
open Classical in
noncomputable def ddAcc (c : ℕ) : DD w :=
  if AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)) then
    (if a.due (c + 1) = true then ddAccR a p O fB fE fC c else ddAccF (withR a p) O fC c)
  else ddBot
noncomputable def VAccM (c : ℕ) : Type := (ddAcc a p O fB fE fC c).1
noncomputable def νAccM (c : ℕ) : PMF (VAccM a p O fB fE fC c) := (ddAcc a p O fB fE fC c).2.1
noncomputable def progAccM (c : ℕ) : VAccM a p O fB fE fC c → List (PIns (CS w) w) :=
  (ddAcc a p O fB fE fC c).2.2
end reb
end Headline.PData
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev MI : Machine w 1021 := oramM (withR (aJ hX hC h) (pJ hX hC h))
noncomputable abbrev VI (O : Oracle w) : ℕ → Type :=
  VAccM (aJ hX hC h) (pJ hX hC h) O (fBv hX h) (fCv hX h) (fCv hX h)
noncomputable abbrev νI (O : Oracle w) : ∀ c, PMF (VI hX hC h O c) :=
  νAccM (aJ hX hC h) (pJ hX hC h) O (fBv hX h) (fCv hX h) (fCv hX h)
noncomputable abbrev progI (O : Oracle w) : ∀ c, VI hX hC h O c → List (PProc.PIns (PForm.CS w) w) :=
  progAccM (aJ hX hC h) (pJ hX hC h) O (fBv hX h) (fCv hX h) (fCv hX h)
noncomputable abbrev cLawI (O : Oracle w) (A : Adversary w N) (L : List Trace) (T : ℕ) : PMF (Option (Hist w)) :=
  cLaw (aJ hX hC h).NP (aJ hX hC h).hNP (νI hX hC h O) (progI hX hC h O) A (fun i => L.getD i []) T 0
    (s0, fun _ => Word.zero w, 0)
noncomputable abbrev RelI (A : Adversary w N) (T : ℕ) (L : List Trace) (O : Oracle w) :
    ℕ → (WI hX hC h A T).St → CSt w (aJ hX hC h).NP → Prop :=
  RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h (WRelQ.QI hX hC h)) (bpI hX hC h T L) (WI hX hC h A T)
    (fun r => r) O WOL.glue
noncomputable abbrev StepI (A : Adversary w N) (T : ℕ) (L : List Trace) (O : Oracle w) (c : ℕ) : Prop :=
  WSim.StepRel (WI hX hC h A T) O (aJ hX hC h).NP (aJ hX hC h).hNP (νI hX hC h O) (progI hX hC h O) A
    (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T) (RelI hX hC h A T L O) c
end Headline.Pub
end


