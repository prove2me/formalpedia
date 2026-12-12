-- Prove2me | Definitions.hex_e5.hex_1f.Def_OptORAMMachine
-- name    : OptORAMMachine
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-12T18:19:58.365019+00:00
-- url     : https://prove2.me/theorems/e51f35cd-245e-5d57-80c6-18dace38e2a4
-- title:
--   OptORAMa headline: the concrete machine, circuits and instance parameters
-- statement:
--   the 1021-register OptORAMa machine `oramM (withR a p)` with its access phases (dictionary lookups/inserts via the inner perfect ORAM `P`, hash-table calls), rebuild phases and the rebuild circuits (`cA`, `cB`, `cC`); instance parameters `IPar/APar/RPar`, `hJ`, `aJ`, `pJ`; `Headline.CombXAStmt` (statement of `OptHT.comb_ht_xa` as a Prop), `Headline.RInst.AccC` (statements of the accepted circuit theorems + `perfect_oram_960` as Prop fields); `Headline.HInst.Hard` (hard-regime record); `MPv` (P's machine, `Classical.choose` of `AccC.p960`); `Headline.costBound`, `Headline.err`.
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

-- Definitions for the OptORAMa headline split (`OptORAM.optorama_hard`): the concrete
-- 1021-register OptORAMa machine (dispatcher, access/rebuild phases, circuits, instance parameters),
-- the hypothesis bundles `Headline.CombXAStmt` / `Headline.RInst.AccC` (statements of accepted
-- theorems, as Props) and the hard-regime record `Headline.HInst.Hard`.
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
inductive LIns (σ : Type) (w : ℕ) where
  | rd (a : σ → ℕ) (u : σ → Word w → σ)
  | wr (a : σ → ℕ) (v : σ → Word w) (u : σ → σ)
  | up (u : σ → σ)
abbrev LReq (w : ℕ) := Bool × ℕ × Word w
abbrev Ent (w : ℕ) := Fin 3 → Word w
def key (e : Ent w) : ℕ := (e 0).val
def entAt (m : Mem w) (base j : ℕ) : Ent w := fun c => m (base + 3 * j + c)
def arr (m : Mem w) (base len : ℕ) : List (Ent w) := (List.range len).map (entAt m base)
structure DS (w : ℕ) where
  key : ℕ
  pos : ℕ
  j : ℕ
  fl : Bool
  hx : Ent w
  hy : Ent w
  res : Option (Ent w)
  ne : Ent w
def probe (base len b : ℕ) : LIns (DS w) w :=
  .rd (fun s => base + 3 * min (s.pos + 2 ^ b - 1) (len - 1))
    (fun s v => if s.pos + 2 ^ b - 1 < len ∧ v.val < s.key then { s with pos := s.pos + 2 ^ b }
      else s)
def probes (base len : ℕ) : ℕ → List (LIns (DS w) w)
  | 0 => []
  | b + 1 => probe base len b :: probes base len b
def accum (len : ℕ) (s : DS w) : DS w :=
  if s.res = none ∧ s.pos < len ∧ key s.hx = s.key then { s with res := some s.hx } else s
def fetch (base len : ℕ) : List (LIns (DS w) w) :=
  [.rd (fun s => base + 3 * min s.pos (len - 1) + 0)
      (fun s v => { s with hx := Function.update s.hx 0 v }),
    .rd (fun s => base + 3 * min s.pos (len - 1) + 1)
      (fun s v => { s with hx := Function.update s.hx 1 v }),
    .rd (fun s => base + 3 * min s.pos (len - 1) + 2)
      (fun s v => accum len { s with hx := Function.update s.hx 2 v })]
def srch (base len nb : ℕ) : List (LIns (DS w) w) :=
  .up (fun s => { s with pos := 0 }) :: (probes base len nb ++ fetch base len)
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def rdX (a la : ℕ) (c : Fin 3) : LIns (DS w) w :=
  .rd (fun s => a + 3 * min s.pos (la - 1) + c) (fun s v => { s with hx := Function.update s.hx c v })
def rdY (b lb : ℕ) (c : Fin 3) : LIns (DS w) w :=
  .rd (fun s => b + 3 * min s.j (lb - 1) + c) (fun s v => { s with hy := Function.update s.hy c v })
def takeX (la lb : ℕ) (s : DS w) : Bool := decide (s.pos < la ∧ (lb ≤ s.j ∨ key s.hx ≤ key s.hy))
def outE (la lb : ℕ) (s : DS w) : Ent w := if takeX la lb s then s.hx else s.hy
def emitW (d la lb : ℕ) (c : Fin 3) : LIns (DS w) w :=
  .wr (fun s => d + 3 * (s.pos + s.j) + c) (fun s => outE la lb s c) id
def advS (la lb : ℕ) (s : DS w) : DS w :=
  if takeX la lb s then { s with pos := s.pos + 1, fl := true } else { s with j := s.j + 1, fl := false }
def rdH (a la b lb : ℕ) (c : Fin 3) : LIns (DS w) w :=
  .rd (fun s => if s.fl then a + 3 * min s.pos (la - 1) + c else b + 3 * min s.j (lb - 1) + c)
    (fun s v => if s.fl then { s with hx := Function.update s.hx c v }
      else { s with hy := Function.update s.hy c v })
def mStep (a la b lb d : ℕ) : List (LIns (DS w) w) :=
  [emitW d la lb 0, emitW d la lb 1, emitW d la lb 2, .up (advS la lb),
    rdH a la b lb 0, rdH a la b lb 1, rdH a la b lb 2]
def mSteps (a la b lb d : ℕ) : ℕ → List (LIns (DS w) w)
  | 0 => []
  | t + 1 => mStep a la b lb d ++ mSteps a la b lb d t
def mInit (a la b lb : ℕ) : List (LIns (DS w) w) :=
  [.up fun s => { s with pos := 0, j := 0 }, rdX a la 0, rdX a la 1, rdX a la 2,
    rdY b lb 0, rdY b lb 1, rdY b lb 2]
def mergeP (a la b lb d : ℕ) : List (LIns (DS w) w) :=
  mInit a la b lb ++ mSteps a la b lb d (la + lb)
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def lA (i : ℕ) : ℕ := 6 * (2 ^ i - 1)
def sA (i : ℕ) : ℕ := 6 * (2 ^ i - 1) + 3 * 2 ^ i
def viewL (m : Mem w) : ℕ → ℕ → ℕ → List (Ent w)
  | 0, _, _ => []
  | n + 1, i, c => (if c % 2 = 1 then arr m (lA i) (2 ^ i) else []) ++ viewL m n (i + 1) (c / 2)
def copyP (i : ℕ) : List (LIns (DS w) w) := mergeP (sA i) (2 ^ i) (lA i) 0 (lA i)
def insP : ℕ → ℕ → ℕ → List (LIns (DS w) w)
  | 0, _, _ => []
  | n + 1, i, c =>
    if c % 2 = 1 then mergeP (sA i) (2 ^ i) (lA i) (2 ^ i) (sA (i + 1)) ++ insP n (i + 1) (c / 2)
    else copyP i
def insW (c : Fin 3) : LIns (DS w) w := .wr (fun _ => sA 0 + c) (fun s => s.ne c) id
def insertP (lv c : ℕ) : List (LIns (DS w) w) := [insW 0, insW 1, insW 2] ++ insP lv 0 c
def lookL : ℕ → ℕ → ℕ → List (LIns (DS w) w)
  | 0, _, _ => []
  | n + 1, i, c => srch (lA i) (if c % 2 = 1 then 2 ^ i else 0) (i + 1) ++ lookL n (i + 1) (c / 2)
def lookupP (lv c bB nB nbB : ℕ) : List (LIns (DS w) w) :=
  .up (fun s => { s with res := none }) :: (lookL lv 0 c ++ srch bB nB nbB)
def lkc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => (i + 4) + lkc n (i + 1)
def icnt : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, i, c => if c % 2 = 1 then (6 + 6 * (2 ^ i + 2 ^ i)) + icnt n (i + 1) (c / 2)
    else 6 + 6 * 2 ^ i
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
def toReq (NP : ℕ) (hNP : 0 < NP) (q : LReq w) : Req w NP :=
  ⟨q.1, ⟨q.2.1 % NP, Nat.mod_lt _ hNP⟩, q.2.2⟩
def dReq (w : ℕ) : LReq w := (false, 0, Word.zero w)
end Headline.Dict
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
variable (hK : K ≤ K')
def rd (r' : Regs w K') : Regs w K := fun i => r' (Fin.castLE (by omega) i)
def ext (r' : Regs w K') (r : Regs w K) : Regs w K' := fun i =>
  if h : (i : ℕ) < K + 3 then r ⟨i, h⟩ else r' i
end CombX.Wrap
end
section
set_option autoImplicit false
namespace Headline.Regmap
open OblivRAM Headline.Dict
variable {w : ℕ}
def cR (i : ℕ) (h : i < 27) : Fin (1021 + 3) := ⟨993 + i, by omega⟩
def deadR : Fin (1021 + 3) := cR 26 (by norm_num)
def dR (i : Fin 17) : Fin (1021 + 3) := ⟨963 + i, by omega⟩
def encDS (s : DS w) : Fin 17 → Word w := fun i =>
  if i.val = 0 then Word.ofNat w s.key
  else if i.val = 1 then Word.ofNat w s.pos
  else if i.val = 2 then Word.ofNat w s.j
  else if i.val = 3 then Word.ofNat w (if s.fl then 1 else 0)
  else if h : i.val < 7 then s.hx ⟨i.val - 4, by omega⟩
  else if h : i.val < 10 then s.hy ⟨i.val - 7, by omega⟩
  else if i.val = 10 then Word.ofNat w (if s.res.isSome then 1 else 0)
  else if h : i.val < 14 then (match s.res with | some e => e ⟨i.val - 11, by omega⟩ | none => Word.zero w)
  else s.ne ⟨i.val - 14, by omega⟩
def decDS (x : Fin 17 → Word w) : DS w where
  key := (x 0).val
  pos := (x 1).val
  j := (x 2).val
  fl := decide ((x 3).val ≠ 0)
  hx := fun c => x ⟨4 + c.val, by omega⟩
  hy := fun c => x ⟨7 + c.val, by omega⟩
  res := if (x 10).val = 0 then none else some fun c => x ⟨11 + c.val, by omega⟩
  ne := fun c => x ⟨14 + c.val, by omega⟩
def setDS (r : Regs w 1021) (s : DS w) : Regs w 1021 := fun i =>
  if h : 963 ≤ i.val ∧ i.val < 980 then encDS s ⟨i.val - 963, by omega⟩ else r i
def getDS (r : Regs w 1021) : DS w := decDS fun i => r (dR i)
theorem hP : 960 ≤ 1021 := by norm_num
def IsDead (r : Regs w 1021) : Prop := (r deadR).val ≠ 0
instance instDecidableIsDead (r : Regs w 1021) : Decidable (IsDead r) := inferInstanceAs (Decidable (_ ≠ _))
def deadM (M : Machine w 1021) : Machine w 1021 where
  step r := if IsDead r then .halt else M.step r
end Headline.Regmap
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM CombX.Wrap Headline.Regmap
variable {w : ℕ}
def gLo : Fin (1021 + 3) := cR 24 (by norm_num)
def gHi : Fin (1021 + 3) := cR 25 (by norm_num)
def gcnt (r : Regs w 1021) : ℕ := (r gHi).val * 2 ^ w + (r gLo).val
def setG (r : Regs w 1021) (x : ℕ) : Regs w 1021 :=
  Function.update (Function.update r gLo (Word.ofNat w x)) gHi (Word.ofNat w (x / 2 ^ w))
def setDead (r : Regs w 1021) : Regs w 1021 := Function.update r deadR (Word.ofNat w 1)
section K
variable {K : ℕ}
variable (hK : K ≤ 1021)
structure GCallS (w K : ℕ) where
  M : Machine w K
  base : ℕ
  Sp : ℕ
  C : ℕ
  ret : Regs w 1021 → Regs w 1021
def deadOp (r : Regs w 1021) : Op w 1021 := .sample 1 Nat.one_pos (fun _ => setDead r)
def gcallOp (c : GCallS w K) (r : Regs w 1021) : Op w 1021 :=
  match c.M.step (rd hK r) with
  | .halt => .sample 1 Nat.one_pos (fun _ => c.ret r)
  | .read a nx =>
    if a < c.Sp ∧ gcnt r < c.C then .read (c.base + a) (fun v => setG (ext r (nx v)) (gcnt r + 1))
    else deadOp r
  | .write a v nx =>
    if a < c.Sp ∧ gcnt r < c.C then .write (c.base + a) v (setG (ext r nx) (gcnt r + 1))
    else deadOp r
  | .sample m hm nx => .sample m hm (fun i => ext r (nx i))
  | .query x nx => .query x (fun v => ext r (nx v))
end K
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.DOp
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict
variable {w : ℕ}
def pcR : Fin (1021 + 3) := cR 0 (by norm_num)
def mdR : Fin (1021 + 3) := cR 1 (by norm_num)
def pcOf (r : Regs w 1021) : ℕ := (r pcR).val
def mdOf (r : Regs w 1021) : ℕ := (r mdR).val
def setPc (r : Regs w 1021) (k : ℕ) : Regs w 1021 := Function.update r pcR (Word.ofNat w k)
def setMd (r : Regs w 1021) (b : ℕ) : Regs w 1021 := Function.update r mdR (Word.ofNat w b)
def retU : LIns (DS w) w → DS w → Word w → DS w
  | .rd _ u, s, v => u s v
  | .wr _ _ u, s, _ => u s
  | .up u, s, _ => u s
def reqOf : LIns (DS w) w → DS w → LReq w
  | .rd a _, s => (false, a s, Word.zero w)
  | .wr a v _, s => (true, a s, v s)
  | .up _, _ => dReq w
def pRet (p : List (LIns (DS w) w)) (r : Regs w 1021) : Regs w 1021 :=
  setMd (setPc (setDS r (retU (p.getD (pcOf r) (.up id)) (getDS r) (r 0))) (pcOf r + 1)) 0
def pCall (MP : Machine w 960) (base Sp C : ℕ) (p : List (LIns (DS w) w)) : GCallS w 960 :=
  ⟨MP, base, Sp, C, pRet p⟩
def dopOp (MP : Machine w 960) (base Sp C NP : ℕ) (hNP : 0 < NP) (p : List (LIns (DS w) w))
    (r : Regs w 1021) : Op w 1021 :=
  if mdOf r = 1 then gcallOp hP (pCall MP base Sp C p) r
  else match p[pcOf r]? with
    | some (.up u) => .sample 1 Nat.one_pos (fun _ => setPc (setDS r (u (getDS r))) (pcOf r + 1))
    | some i => .sample 1 Nat.one_pos
        (fun _ => setMd (setIn r (toReq NP hNP (reqOf i (getDS r))).encode) 1)
    | none => .halt
end Headline.DOp
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem hC9 : 990 ≤ 1021 := by norm_num
def lxR : Fin (1021 + 3) := cR 3 (by norm_num)
def lxOf (r : Regs w 1021) : ℕ := (r lxR).val
def setLx (r : Regs w 1021) (i : ℕ) : Regs w 1021 := Function.update r lxR (Word.ofNat w i)
def wI (i : ℕ) : Fin (1021 + 3) := ⟨(3 + i) % 1024, Nat.mod_lt _ (by norm_num)⟩
def ldOp (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : Op w 1021 :=
  if lxOf r < 990 then
    .read (sb + lxOf r) (fun v => setLx (Function.update r (wI (lxOf r)) v) (lxOf r + 1))
  else .sample 1 Nat.one_pos (fun _ => nxt r)
def svOp (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : Op w 1021 :=
  if lxOf r < 990 then .write (sb + lxOf r) (r (wI (lxOf r))) (setLx r (lxOf r + 1))
  else .sample 1 Nat.one_pos (fun _ => nxt r)
def phR : Fin (1021 + 3) := cR 2 (by norm_num)
def setPh (r : Regs w 1021) (k : ℕ) : Regs w 1021 := Function.update r phR (Word.ofNat w k)
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall
variable {w : ℕ}
inductive GOp (w : ℕ) where
  | rd (a : ℕ) (u : DS w → Word w → DS w)
  | wr (a : ℕ) (v : DS w → Word w)
  | nop
def nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : Regs w 1021 := setPc (setLx (setDS r s) (j + 1)) 0
def glOp : GOp w → ℕ → Regs w 1021 → Op w 1021
  | .rd a u, j, r => .read a (fun v => nxL r j (u (getDS r) v))
  | .wr a v, j, r => .write a (v (getDS r)) (nxL r j (getDS r))
  | .nop, j, r => .sample 1 Nat.one_pos (fun _ => nxL r j (getDS r))
def qX (a0 : ℕ) (j : ℕ) : List (LIns (DS w) w) :=
  [.rd (fun _ => a0 + j) (fun s v => { s with hx := fun _ => v })]
def gX (out : ℕ) (j : ℕ) : GOp w := .wr (out + j) (fun s => s.hx 0)
def gB (src : ℕ) (j : ℕ) : GOp w := .rd (src + j) (fun s v => { s with hx := fun _ => v })
def qB (bB : ℕ) : ℕ → List (LIns (DS w) w)
  | 0 => []
  | j + 1 => [.wr (fun _ => bB + j) (fun s => s.hx 0) id]
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
def zOp (nxt : Regs w 1021 → Regs w 1021) (r : Regs w 1021) : Op w 1021 :=
  if lxOf r < 990 then
    .sample 1 Nat.one_pos (fun _ => setLx (Function.update r (wI (lxOf r)) (Word.zero w)) (lxOf r + 1))
  else .sample 1 Nat.one_pos (fun _ => nxt r)
end Headline.BCall
end
section
namespace PerfORAM.EmbedR
open OblivRAM
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 1021
def iR : Fin (1021 + 3) := 1020
def iGh : Fin (1021 + 3) := 1021
def iJ : Fin (1021 + 3) := 1022
def iG : Fin (1021 + 3) := 1023
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (1021 + 3) := ⟨(3 + j) % 1024, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (1021 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instDecidablePredFinHAddNatOfNatScratch : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 1021 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)
end PerfORAM.EmbedR
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem gate_apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem gate_apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
def renGate (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) : Gate W where
  k := g.k
  addr := fun i => f (g.addr i)
  addr_inj := hf.comp g.addr_inj
  m := g.m
  m_pos := g.m_pos
  f := g.f
def renC (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) : Circuit W :=
  c.map fun g => renGate g f hf
def tapeRen (f : ℕ → ℕ) (hf : Function.Injective f) : (c : Circuit W) → Circuit.Tape (renC c f hf) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeRen f hf c)
theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]
theorem renC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxArity K := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_det {c : Circuit W} (h : c.Deterministic) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).Deterministic := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renGate_apply_img (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) (mem : ℕ → W)
    (ρ : Fin g.m) (b : ℕ) : (renGate g f hf).apply mem ρ (f b) = g.apply (fun b => mem (f b)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := gate_apply_addr (renGate g f hf) mem ρ i
    have e2 := gate_apply_addr g (fun b => mem (f b)) ρ i
    exact e1.trans e2.symm
  · rw [gate_apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply gate_apply_of_not_mem
    intro i hi; exact h ⟨i, hf hi⟩
theorem run_renC_img (f : ℕ → ℕ) (hf : Function.Injective f) : ∀ (c : Circuit W)
    (t : (renC c f hf).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (renC c f hf) t mem (f b)) = Circuit.run c (tapeRen f hf c t) (fun b => mem (f b))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (renC c f hf) t ((renGate g f hf).apply mem ρ) (f b)) =
        Circuit.run c (tapeRen f hf c t) (g.apply (fun b => mem (f b)) ρ)
      rw [run_renC_img f hf c t]
      congr 1; funext b; exact renGate_apply_img g f hf mem ρ b
theorem run_untouched : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ),
    (∀ g ∈ c, ∀ i, g.addr i ≠ a) → Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      rw [run_untouched c t _ a (fun g' hg' => ha g' (by simp [hg'])),
        gate_apply_of_not_mem g mem ρ a (ha g (by simp))]
theorem run_local (B : Set ℕ) : ∀ (c : Circuit W), (∀ g ∈ c, ∀ i, g.addr i ∈ B) →
    ∀ (t : c.Tape) (m1 m2 : ℕ → W), (∀ a ∈ B, m1 a = m2 a) →
      ∀ a ∈ B, Circuit.run c t m1 a = Circuit.run c t m2 a
  | [], _, _, _, _, h => h
  | g :: c, hB, t, m1, m2, h => by
      obtain ⟨ρ, t⟩ := t
      show ∀ a ∈ B, Circuit.run c t (g.apply m1 ρ) a = Circuit.run c t (g.apply m2 ρ) a
      apply run_local B c (fun g' hg' => hB g' (by simp [hg']))
      intro a ha
      by_cases hx : ∃ i, g.addr i = a
      · obtain ⟨i, rfl⟩ := hx
        rw [gate_apply_addr, gate_apply_addr]
        congr 1; funext j; exact h _ (hB g (by simp) j)
      · rw [gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩),
          gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩)]
        exact h a ha
def addrs (c : Circuit W) : Finset ℕ := (c.flatMap fun g => List.ofFn g.addr).toFinset
theorem mem_addrs {c : Circuit W} {g : Gate W} (hg : g ∈ c) (i : Fin g.k) : g.addr i ∈ addrs c := by
  simp only [addrs, List.mem_toFinset, List.mem_flatMap, List.mem_ofFn]
  exact ⟨g, hg, i, rfl⟩
theorem card_addrs_le (c : Circuit W) : (addrs c).card ≤ c.cost := by
  unfold addrs
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  simp [Circuit.cost, Function.comp_def]
def cmpMap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  if a < m then a else if a ∈ A then m + (A.filter fun b => m ≤ b ∧ b < a).card else m + A.card + a
theorem rank_lt (m : ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.filter fun b => m ≤ b ∧ b < a).card < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
    have := h ha; simp at this⟩
theorem rank_strict (m : ℕ) (A : Finset ℕ) (a a' : ℕ) (ha : a ∈ A) (hm : m ≤ a) (h : a < a') :
    (A.filter fun b => m ≤ b ∧ b < a).card < (A.filter fun b => m ≤ b ∧ b < a').card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩
  · have : a ∈ A.filter fun b => m ≤ b ∧ b < a := hsub (by simp [ha, hm, h])
    simp at this
theorem cmpMap_inj (m : ℕ) (A : Finset ℕ) : Function.Injective (cmpMap m A) := by
  have key : ∀ a a', a < a' → cmpMap m A a ≠ cmpMap m A a' := by
    intro a a' h
    have r1 : a ∈ A → (A.filter fun b => m ≤ b ∧ b < a).card < A.card := rank_lt m A a
    have r2 : a' ∈ A → (A.filter fun b => m ≤ b ∧ b < a').card < A.card := rank_lt m A a'
    have r3 : a ∈ A → m ≤ a → (A.filter fun b => m ≤ b ∧ b < a).card <
        (A.filter fun b => m ≤ b ∧ b < a').card := fun h3 hm => rank_strict m A a a' h3 hm h
    unfold cmpMap
    by_cases h1 : a < m <;> by_cases h2 : a' < m <;> by_cases h3 : a ∈ A <;> by_cases h4 : a' ∈ A <;>
      simp only [h1, h2, h3, h4, if_true, if_false, true_implies, false_implies, not_lt] at r1 r2 r3 ⊢ <;>
      omega
  intro a a' h
  rcases lt_trichotomy a a' with h' | h' | h'
  · exact absurd h (key a a' h')
  · exact h'
  · exact absurd h.symm (key a' a h')
def cmpC (c : Circuit W) (m : ℕ) : Circuit W := renC c (cmpMap m (addrs c)) (cmpMap_inj m _)
theorem cmpC_cost (c : Circuit W) (m : ℕ) : (cmpC c m).cost = c.cost := renC_cost _ _ _
theorem cmpC_addr_lt (c : Circuit W) (m : ℕ) : ∀ g ∈ cmpC c m, ∀ i, g.addr i < m + c.cost := by
  intro g hg i
  simp only [cmpC, renC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  show cmpMap m (addrs c) (g'.addr i) < _
  unfold cmpMap
  have hA := mem_addrs hg' i
  have := card_addrs_le c
  split_ifs with h
  · omega
  · have := rank_lt m _ _ hA; omega
theorem cmpC_spec (c : Circuit W) (m : ℕ) (z : W) (t : (cmpC c m).Tape) (mem : ℕ → W)
    (hz : ∀ a, m ≤ a → a < m + c.cost → mem a = z) (a : ℕ) (ha : a < m) :
    Circuit.run (cmpC c m) t mem a =
      Circuit.run c (tapeRen _ _ c t) (fun b => if b < m then mem b else z) a := by
  have h1 := congrFun (run_renC_img (cmpMap m (addrs c)) (cmpMap_inj m _) c t mem) a
  have hfa : cmpMap m (addrs c) a = a := by simp [cmpMap, ha]
  simp only [hfa] at h1
  refine h1.trans ?_
  apply run_local ({b | b < m} ∪ ↑(addrs c)) c (fun g hg i => Or.inr (mem_addrs hg i))
  · intro b hb
    by_cases hbm : b < m
    · simp [cmpMap, hbm]
    · have hbA : b ∈ addrs c := by
        rcases hb with hb | hb
        · exact absurd hb hbm
        · exact hb
      rw [if_neg hbm]
      apply hz
      · simp [cmpMap, hbm, hbA]
      · simp only [cmpMap, if_neg hbm, if_pos hbA]
        have := rank_lt m _ _ hbA; have := card_addrs_le c; omega
  · exact Or.inl ha
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace Headline.CPhase
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.CCall Headline.BCall PerfORAM.EmbedR
variable {w : ℕ}
def cpre (r : Regs w 1021) : Regs w 1021 :=
  setIdx (Function.update (Function.update r iR (Word.zero w)) iJ (Word.zero w)) 0
end Headline.CPhase
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall Headline.XLoop
variable {w : ℕ}
def lvR : Fin (1021 + 3) := cR 4 (by norm_num)
def ctLo : Fin (1021 + 3) := cR 5 (by norm_num)
def ctHi : Fin (1021 + 3) := cR 6 (by norm_num)
def opR : Fin (1021 + 3) := cR 7 (by norm_num)
def adR : Fin (1021 + 3) := cR 8 (by norm_num)
def daR : Fin (1021 + 3) := cR 9 (by norm_num)
def fdR : Fin (1021 + 3) := cR 10 (by norm_num)
def anR : Fin (1021 + 3) := cR 11 (by norm_num)
def rhR : Fin (1021 + 3) := cR 12 (by norm_num)
def rtR : Fin (1021 + 3) := cR 13 (by norm_num)
def rvR : Fin (1021 + 3) := cR 14 (by norm_num)
def pgLo : Fin (1021 + 3) := cR 15 (by norm_num)
def pgHi : Fin (1021 + 3) := cR 16 (by norm_num)
def phOf (r : Regs w 1021) : ℕ := (r phR).val
def lvOf (r : Regs w 1021) : ℕ := (r lvR).val
def ctrOf (r : Regs w 1021) : ℕ := (r ctHi).val * 2 ^ w + (r ctLo).val
def setLv (r : Regs w 1021) (k : ℕ) : Regs w 1021 := Function.update r lvR (Word.ofNat w k)
def setCtr (r : Regs w 1021) (x : ℕ) : Regs w 1021 :=
  Function.update (Function.update r ctLo (Word.ofNat w x)) ctHi (Word.ofNat w (x / 2 ^ w))
structure APar (w : ℕ) where
  MP : Machine w 960
  baseP : ℕ
  SpP : ℕ
  NP : ℕ
  hNP : 0 < NP
  CP : ℕ → ℕ
  pL : ℕ → List (LIns (DS w) w)
  pI : ℕ → List (LIns (DS w) w)
  sbP : ℕ
  L : ℕ
  full : ℕ → ℕ → Bool
  Mc : ℕ → ℕ → Machine w 990
  cbase : ℕ → ℕ
  cSp : ℕ → ℕ
  cC : ℕ → ℕ
  csb : ℕ → ℕ
  due : ℕ → Bool
  rb : Regs w 1021 → Op w 1021
def cLev (a : APar w) (c i : ℕ) : GCallS w 990 :=
  ⟨a.Mc c i, a.cbase i, a.cSp i, a.cC i, fun r => setLx (setPh r 6) 0⟩
def tagLev (t : Word w) : ℕ := t.val / 8
def tagSt (t : Word w) : ℕ := t.val % 4
def skipOp (r : Regs w 1021) : Op w 1021 := .sample 1 Nat.one_pos (fun _ => r)
def entU (r : Regs w 1021) : Regs w 1021 :=
  setPc (setMd (setPh (setDS (Function.update (Function.update (Function.update r opR (r 0)) adR
    (r 1)) daR (r 2)) { getDS r with key := (r 1).val }) 1) 0) 0
def foundD (s : DS w) : Prop := ∃ e, s.res = some e ∧ tagSt (e 1) = 0
instance instDecidableFoundD (s : DS w) : Decidable (foundD s) := by
  unfold foundD
  cases s.res with
  | none => exact isFalse (by simp)
  | some e => exact decidable_of_iff (tagSt (e 1) = 0) (by simp)
def lkU (r : Regs w 1021) : Regs w 1021 :=
  let s := getDS r
  let e := s.res.getD (fun _ => Word.zero w)
  setPh (setLx (setLv (Function.update (Function.update (Function.update (Function.update
    (Function.update r rhR (Word.ofNat w (if s.res.isSome then 1 else 0))) rtR (e 1)) rvR (e 2))
    fdR (Word.ofNat w (if foundD s then 1 else 0))) anR (if foundD s then e 2 else Word.zero w))
    0) 0) 2
def saveG (r : Regs w 1021) : Regs w 1021 :=
  Function.update (Function.update r pgLo (r gLo)) pgHi (r gHi)
def restoreG (r : Regs w 1021) : Regs w 1021 :=
  Function.update (Function.update r gLo (r pgLo)) gHi (r pgHi)
def spU (r : Regs w 1021) : Regs w 1021 := setPh (setLx (saveG r) 0) 3
def lvU (a : APar w) (r : Regs w 1021) : Regs w 1021 :=
  if lvOf r < a.L then (if a.full (ctrOf r) (lvOf r) then setPh r 4 else setLv r (lvOf r + 1))
  else setLx (setPh r 7) 0
def flagK (r : Regs w 1021) (k : ℕ) : Prop :=
  (r rhR).val = 1 ∧ tagLev (r rtR) = lvOf r ∧ tagSt (r rtR) = k
instance instDecidableFlagK (r : Regs w 1021) (k : ℕ) : Decidable (flagK r k) := by unfold flagK; infer_instance
noncomputable def cmdOf (r : Regs w 1021) : Fin 3 → Word w :=
  if (r fdR).val = 1 then OblivHT.lookupCmd none
  else if flagK r 1 then ![Word.ofNat w 1, r adR, Word.ofNat w 2]
  else if flagK r 2 then ![Word.ofNat w 1, r adR, Word.ofNat w 3]
  else OblivHT.lookupCmd (some (r adR))
noncomputable def ldU (r : Regs w 1021) : Regs w 1021 := setG (setPh (setIn r (cmdOf r)) 5) 0
def ansL (r : Regs w 1021) : Regs w 1021 :=
  if (r fdR).val = 1 then r
  else if flagK r 1 ∨ flagK r 2 then
    Function.update (Function.update r fdR (Word.ofNat w 1)) anR (r rvR)
  else if r 0 = Word.ofNat w 1 then
    Function.update (Function.update r fdR (Word.ofNat w 1)) anR (r 1)
  else r
def svU (r : Regs w 1021) : Regs w 1021 := setPh (setLx (setLv (ansL r) (lvOf r + 1)) 0) 3
def neOf (r : Regs w 1021) : Ent w :=
  ![r adR, Word.zero w, if (r opR).val = 1 then r daR else r anR]
def riU (r : Regs w 1021) : Regs w 1021 :=
  setPc (setMd (setPh (setDS (restoreG r) { getDS r with ne := neOf r }) 8) 0) 0
def finU (r : Regs w 1021) : Regs w 1021 := setPh (setCtr r (ctrOf r + 1)) 9
def dueU (a : APar w) (r : Regs w 1021) : Regs w 1021 :=
  if a.due (ctrOf r) then setPh r 10 else setPh r 11
def ansU (r : Regs w 1021) : Regs w 1021 :=
  setPh (Function.update (Function.update r 0 (r anR)) 1 (Word.ofNat w (2 ^ w - 1))) 0
noncomputable def accStep (a : APar w) (r : Regs w 1021) : Op w 1021 :=
  if phOf r = 0 then (if (r 1).val = 2 ^ w - 1 then .halt else skipOp (entU r))
  else if phOf r = 1 then
    (if pcOf r < (a.pL (ctrOf r)).length ∨ mdOf r = 1 then
      dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pL (ctrOf r)) r
    else skipOp (lkU r))
  else if phOf r = 2 then svOp a.sbP spU r
  else if phOf r = 3 then skipOp (lvU a r)
  else if phOf r = 4 then ldOp (a.csb (lvOf r)) ldU r
  else if phOf r = 5 then gcallOp hC9 (cLev a (ctrOf r) (lvOf r)) r
  else if phOf r = 6 then svOp (a.csb (lvOf r)) svU r
  else if phOf r = 7 then ldOp a.sbP riU r
  else if phOf r = 8 then
    (if pcOf r < (a.pI (ctrOf r)).length ∨ mdOf r = 1 then
      dopOp a.MP a.baseP a.SpP (a.CP (ctrOf r)) a.NP a.hNP (a.pI (ctrOf r)) r
    else skipOp (finU r))
  else if phOf r = 9 then skipOp (dueU a r)
  else if phOf r = 11 then skipOp (ansU r)
  else a.rb r
noncomputable def accB (a : APar w) : Machine w 1021 where
  step := accStep a
noncomputable def oramM (a : APar w) : Machine w 1021 := deadM (accB a)
def Ok (c : ℕ) (r : Regs w 1021) : Prop := ¬ IsDead r ∧ ctrOf r = c
def P0 (c : ℕ) (r : Regs w 1021) : Prop := phOf r = 0 ∧ (r 1).val ≠ 2 ^ w - 1 ∧ Ok c r
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.CCall Headline.XLoop Headline.Access Headline.BCall
variable {w : ℕ}
structure RPar (w : ℕ) where
  CX : ℕ → ℕ
  xa0 : ℕ
  xout : ℕ
  nX : ℕ
  cA : ℕ → PerfORAM.EmbedR.Circ w
  cB : ℕ → PerfORAM.EmbedR.Circ w
  cC : ℕ → PerfORAM.EmbedR.Circ w
  xl : ℕ → ℕ → Bool
  tj : ℕ → ℕ
  cCE : ℕ → ℕ
  cCB : ℕ → ℕ
  CB : ℕ → ℕ
  bB : ℕ
  src : ℕ
  nB : ℕ → ℕ
def cExt (a : APar w) (p : RPar w) (c i : ℕ) : GCallS w 990 :=
  ⟨a.Mc (c - 1) i, a.cbase i, a.cSp i, p.cCE i, fun r => setLx (setLv (setPh r 16) (lvOf r + 1)) 0⟩
def cBld (a : APar w) (p : RPar w) (c : ℕ) : GCallS w 990 :=
  ⟨a.Mc c (p.tj c), a.cbase (p.tj c), a.cSp (p.tj c), p.cCB (p.tj c), fun r => setLx (setPh r 23) 0⟩
def ldE (r : Regs w 1021) : Regs w 1021 := setG (setPh (setIn r OblivHT.extractCmd) 18) 0
def bnx (r : Regs w 1021) : Regs w 1021 := setG (setPh (setIn r OblivHT.buildCmd) 22) 0
def bI (r : Regs w 1021) : Regs w 1021 := setMd (setPc (setLx (restoreG (setPh r 27)) 0) 0) 0
def spR (r : Regs w 1021) : Regs w 1021 := setPh (setLx (saveG r) 0) 14
def r10U (r : Regs w 1021) : Regs w 1021 := setMd (setPc (setLx (setPh r 12) 0) 0) 0
def xlU (a : APar w) (p : RPar w) (r : Regs w 1021) : Regs w 1021 :=
  if lvOf r < a.L then (if p.xl (ctrOf r) (lvOf r) then setPh r 17 else setLv r (lvOf r + 1))
  else setLx (setPh r 19) 0
noncomputable def cOp (c : PerfORAM.EmbedR.Circ w) (nx : Regs w 1021 → Regs w 1021)
    (r : Regs w 1021) : Op w 1021 :=
  if (PerfORAM.EmbedR.gateAt c (PerfORAM.EmbedR.idx r)).isSome then PerfORAM.EmbedR.embedStep c r
  else skipOp (nx r)
def zC (k : ℕ) (r : Regs w 1021) : Op w 1021 := zOp (fun r => setPh (CPhase.cpre r) (k + 1)) r
noncomputable def rbStep (a : APar w) (p : RPar w) (r : Regs w 1021) : Op w 1021 :=
  if phOf r = 10 then skipOp (r10U r)
  else if phOf r = 12 then
    (if lxOf r < p.nX then
      (if pcOf r < (qX (w := w) p.xa0 (lxOf r)).length ∨ mdOf r = 1 then
        dopOp a.MP a.baseP a.SpP (p.CX (ctrOf r)) a.NP a.hNP (qX p.xa0 (lxOf r)) r
      else glOp (gX p.xout (lxOf r)) (lxOf r) r)
    else skipOp (setLx (setPh r 13) 0))
  else if phOf r = 13 then svOp a.sbP spR r
  else if phOf r = 14 then zC 14 r
  else if phOf r = 15 then cOp (p.cA (ctrOf r)) (fun r => setLv (setLx (setPh r 16) 0) 0) r
  else if phOf r = 16 then skipOp (xlU a p r)
  else if phOf r = 17 then ldOp (a.csb (lvOf r)) ldE r
  else if phOf r = 18 then gcallOp hC9 (cExt a p (ctrOf r) (lvOf r)) r
  else if phOf r = 19 then zC 19 r
  else if phOf r = 20 then cOp (p.cB (ctrOf r)) (fun r => setLx (setPh r 21) 0) r
  else if phOf r = 21 then zOp bnx r
  else if phOf r = 22 then gcallOp hC9 (cBld a p (ctrOf r)) r
  else if phOf r = 23 then svOp (a.csb (p.tj (ctrOf r))) (fun r => setLx (setPh r 24) 0) r
  else if phOf r = 24 then zC 24 r
  else if phOf r = 25 then cOp (p.cC (ctrOf r)) (fun r => setLx (setPh r 26) 0) r
  else if phOf r = 26 then ldOp a.sbP bI r
  else if phOf r = 27 then
    (if lxOf r < p.nB (ctrOf r) + 1 then
      (if pcOf r < (qB (w := w) p.bB (lxOf r)).length ∨ mdOf r = 1 then
        dopOp a.MP a.baseP a.SpP (p.CB (ctrOf r)) a.NP a.hNP (qB p.bB (lxOf r)) r
      else glOp (gB p.src (lxOf r)) (lxOf r) r)
    else skipOp (setPh r 11))
  else .halt
noncomputable def withR (a : APar w) (p : RPar w) : APar w := { a with rb := rbStep a p }
def Z (k c : ℕ) (r : Regs w 1021) : Prop := phOf r = k ∧ lxOf r = 0 ∧ Ok c r
end Headline.Rebuild
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivHT OblivHT2 CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Access Headline.DOp
variable {w : ℕ}
def stampE (e : Ent w) : Ent w :=
  if (e 1).val / 4 % 2 = 1 then e else ![e 0, Word.ofNat w ((e 1).val + 4), e 2]
def realE (e : Ent w) : Bool := decide (key e < 2 ^ w - 1)
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Contr
open OblivRAM OblivHT OblivHT2 Headline.Dict Headline.Access Headline.Rebuild Headline.DView
variable {w : ℕ}
def lexLE (e e' : Ent w) : Prop := key e < key e' ∨ (key e = key e' ∧ (e 1).val ≤ (e' 1).val)
def keepL (p : RPar w) (c i : ℕ) : Prop := p.xl c i = false ∧ i ≠ p.tj c
instance instDecidableKeepL (p : RPar w) (c i : ℕ) : Decidable (keepL p c i) := by unfold keepL; infer_instance
def kpS (p : RPar w) (c : ℕ) (e : Ent w) : Bool :=
  realE e && decide (tagSt (e 1) ≠ 0) && decide (keepL p c (tagLev (e 1)))
def staleB (t : Word w) : Bool := decide (t.val / 4 % 2 = 1)
def drpS (p : RPar w) (c : ℕ) (e : Ent w) : Bool :=
  decide (tagSt (e 1) ≠ 0) && (decide (keepL p c (tagLev (e 1))) || staleB (e 1))
end Headline.Contr
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten
end Basic
section GateOf
variable {W : Type} [Inhabited W]
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]
noncomputable def cswapG (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ) :
    (ℕ → W) → (ℕ → W) := fun mem x =>
  if P (ctrl.map mem) then (if x = a then mem b else if x = b then mem a else mem x) else mem x
noncomputable def cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool)
    (a b : ℕ) : Circuit W := opC L hL (cswapG ctrl P a b)
end GateOf
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit
@[reducible] def instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩
section RecSwap
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
def pred2 (P : Word w → Word w → Bool) : List (Word w) → Bool := fun l =>
  P (l.getD 0 default) (l.getD 1 default)
def cellsJ (s i k j : ℕ) : List ℕ :=
  if j = 0 then [s * i, s * k] else [s * i, s * k, s * i + j, s * k + j]
theorem cellsJ_nodup {s i k j : ℕ} (hik : i ≠ k) (hj : j < s) : (cellsJ s i k j).Nodup := by
  unfold cellsJ
  have hs : 0 < s := by omega
  have hne : s * i ≠ s * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hs h)
  split_ifs with h0
  · simp [hne]
  · have a1 : s * i ≠ s * i + j := by omega
    have a2 : s * i ≠ s * k + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a3 : s * k ≠ s * i + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a4 : s * k ≠ s * k + j := by omega
    have a5 : s * i + j ≠ s * k + j := by omega
    simp [hne, a1, a2, a3, a4, a5, h0]
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def wordSwapC (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) : Circuit (Word w) :=
  if h : i ≠ k ∧ j < s then
    cswapC (cellsJ s i k j) (cellsJ_nodup h.1 h.2) [s * i, s * k] (pred2 P) (s * i + j) (s * k + j)
  else []
noncomputable def recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) : Circuit (Word w) :=
  seqC ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC s i k P j.val))
end RecSwap
end OptCompactLib
end
section
namespace OptCompactLib
open OblivCircuit OptCompact
section SortNet
variable {w s n : ℕ}
noncomputable def compC (s : ℕ) (key : Word w → ℕ) (c : Comparator n) : Circuit (Word w) :=
  recSwapC s c.i c.j (fun a b => decide (key b < key a))
noncomputable def netC (s : ℕ) (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit (Word w) := seqC (cs.map (compC s key))
end SortNet
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
def shiftGate (g : Gate W) (d : ℕ) : Gate W where
  k := g.k
  addr := fun i => g.addr i + d
  addr_inj := fun i j h => g.addr_inj (by simpa using h)
  m := g.m
  m_pos := g.m_pos
  f := g.f
def shiftC (c : Circuit W) (d : ℕ) : Circuit W := c.map fun g => shiftGate g d
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
structure CG (W : Type) where
  t : ℕ
  src : List ℕ
  φ : W → List W → W
noncomputable def cellC (g : CG W) : Circuit W :=
  opC (g.t :: g.src).dedup (List.nodup_dedup _)
    (fun mem x => if x = g.t then g.φ (mem g.t) (g.src.map mem) else mem x)
noncomputable def passC (gs : List (CG W)) : Circuit W := seqC (gs.map cellC)
end Pass
end OblivRAMLib.CExt
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := fun _ => a
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ _ => v
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) :
    (setGate a v).apply mem ρ = Function.update mem a v := by
  funext b
  by_cases h : b = a
  · subst h; rw [Function.update_self]
    exact gate_apply_addr (setGate b v) mem ρ ⟨0, Nat.one_pos⟩
  · rw [Function.update_of_ne h]
    exact gate_apply_of_not_mem _ _ _ _ (fun _ h' => h h'.symm)
def fillC (lo len : ℕ) (z : W) : Circuit W := (List.range len).map fun i => setGate (lo + i) z
theorem fillC_cost (lo len : ℕ) (z : W) : (fillC lo len z).cost = len := by
  simp [fillC, Circuit.cost, setGate, Function.comp_def]
theorem fillC_det (lo len : ℕ) (z : W) : (fillC lo len z).Deterministic := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
theorem fillC_arity (lo len : ℕ) (z : W) : (fillC lo len z).MaxArity 1 := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl
theorem fillC_addr (lo len : ℕ) (z : W) : ∀ g ∈ fillC lo len z, ∀ i, lo ≤ g.addr i ∧ g.addr i < lo + len := by
  intro g hg i; simp only [fillC, List.mem_map, List.mem_range] at hg; obtain ⟨j, hj, rfl⟩ := hg
  simp [setGate]; omega
theorem run_fillC (lo z) : ∀ (len : ℕ) (t : (fillC lo len z).Tape) (mem : ℕ → W),
    Circuit.run (fillC lo len z) t mem = fun a => if lo ≤ a ∧ a < lo + len then z else mem a := by
  intro len
  induction len with
  | zero => intro t mem; funext a; simp only [fillC, List.range_zero, List.map_nil]; rw [if_neg (by omega)]; rfl
  | succ len ih =>
    intro t mem
    have hsplit : fillC lo (len + 1) z = fillC lo len z ++ [setGate (lo + len) z] := by
      simp [fillC, List.range_succ]
    revert t; rw [hsplit]; intro t
    rw [run_append, ih]
    obtain ⟨ρ, u⟩ := (tapeAppend (fillC lo len z) [setGate (lo + len) z] t).2
    show (setGate (lo + len) z).apply _ ρ = _
    rw [setGate_apply]
    funext a
    by_cases ha : a = lo + len
    · subst ha; rw [Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne ha]
      by_cases h : lo ≤ a ∧ a < lo + len
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
end PerfORAM.Circ
namespace PerfORAM
open OblivCircuit Circ
def ORPStmt : Prop := ∀ (w s n : ℕ), 0 < s → n < 2 ^ w →
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y)
def writeRecs {w s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) : ℕ → Word w :=
  fun a => if h : S ≤ a ∧ a < S + s * n then
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    y ⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩ ⟨(a - S) % s, Nat.mod_lt _ hs⟩
  else mem a
end PerfORAM
namespace PerfORAM
open OblivCircuit Circ
instance tapeNe {W : Type} : (c : Circuit W) → Nonempty c.Tape
  | [] => ⟨PUnit.unit⟩
  | g :: c => ⟨(⟨0, g.m_pos⟩, (tapeNe c).some)⟩
theorem readRecs_view_load {w s n S : ℕ} (hs : 0 < s) (mem : ℕ → Word w) :
    (fun b => if b < s * n then mem (b + S) else Word.zero w) = loadRecs (readRecs w s n S mem) := by
  funext b
  unfold loadRecs readRecs
  by_cases hb : b < s * n
  · rw [if_pos hb, dif_pos hb]
    congr 1
    have := Nat.div_add_mod b s
    simp only; omega
  · rw [if_neg hb, dif_neg hb]
end PerfORAM
end
section
namespace PerfORAM
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
noncomputable def sortS (s n d : ℕ) (key : Word w → ℕ) : Circuit (Word w) :=
  OptShuffleAux.shiftC (netC s key (network n).comparators) d
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
def tg (e : Ent w) : ℕ := (e 1).val
def sw (x y : Ent w) : Bool := decide (key x = key y ∧ tg y < tg x)
open OblivCircuit OptCompactLib
def six (d : ℕ) : List ℕ := [d, d + 1, d + 2, d + 3, d + 4, d + 5]
theorem six_nodup (d : ℕ) : (six d).Nodup := by
  simp only [six, List.nodup_cons, List.mem_cons, or_false, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true]
  omega
def cxG (d : ℕ) (mem : Mem w) : Mem w :=
  if sw (entAt mem d 0) (entAt mem d 1) then
    fun x => if d ≤ x ∧ x < d + 3 then mem (x + 3) else if d + 3 ≤ x ∧ x < d + 6 then mem (x - 3) else mem x
  else mem
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def cxC (d : ℕ) : Circuit (OblivRAM.Word w) := opC (six d) (six_nodup d) (cxG d)
noncomputable def bpC (d : ℕ) : ℕ → Circuit (OblivRAM.Word w)
  | 0 => []
  | 1 => []
  | n + 2 => bpC (d + 3) (n + 1) ++ cxC d
def dumW : OblivRAM.Word w := Word.ofNat w (2 ^ w - 1)
def stTag (t m₁ p : ℕ) : ℕ := if p < m₁ then 8 * t + 1 else 8 * t + 2
def cpG (d2 n2 sc t m₁ src a : ℕ) : CExt.CG (OblivRAM.Word w) :=
  if a / 3 < n2 then ⟨src + a, [d2 + a], fun _ l => l.headD (OblivRAM.Word.zero w)⟩
  else if a % 3 = 0 then
    ⟨src + a, [sc + 3 * (a / 3 - n2), sc + 3 * (a / 3 - n2) + 1], fun _ l =>
      if l.headD (OblivRAM.Word.zero w) = Word.ofNat w 1 then l.getD 1 (OblivRAM.Word.zero w) else dumW⟩
  else if a % 3 = 1 then ⟨src + a, [], fun _ _ => Word.ofNat w (stTag t m₁ (a / 3 - n2))⟩
  else ⟨src + a, [sc + 3 * (a / 3 - n2) + 2], fun _ l => l.headD (OblivRAM.Word.zero w)⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def cpC (d2 n2 sc t m₁ m₂ src : ℕ) : Circuit (OblivRAM.Word w) :=
  CExt.passC ((List.range (3 * (n2 + m₁ + m₂))).map (cpG d2 n2 sc t m₁ src))
noncomputable def cCc (d2 n2 sc t m₁ m₂ src : ℕ) : Circuit (OblivRAM.Word w) :=
  cpC d2 n2 sc t m₁ m₂ src ++
    (PerfORAM.sortS 3 (n2 + m₁ + m₂) src (fun x => x.val) ++ bpC src (n2 + m₁ + m₂))
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.Access OblivCircuit OptCompactLib
variable {w : ℕ}
def dumE : Ent w := ![dumW, OblivRAM.Word.zero w, OblivRAM.Word.zero w]
end Headline.CircA
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
def ldRec (dr : Ent w → Bool) (j : ℕ) (e : Ent w) : Ent w :=
  ![e 0, Word.ofNat w (2 * j + (dr e).toNat), e 2]
def vAdL : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, i, c => (if c % 2 = 1 then (List.range (2 ^ i)).map (fun j => lA i + 3 * j) else []) ++
      vAdL n (i + 1) (c / 2)
def vAd (lv c bB nB : ℕ) : List ℕ := vAdL lv 0 c ++ (List.range nB).map (fun j => bB + 3 * j)
open OblivCircuit OptCompactLib
def ldG (A : List ℕ) (W : ℕ) (dr : Ent w → Bool) (a : ℕ) : CExt.CG (OblivRAM.Word w) :=
  ⟨W + a, [A.getD (a / 3) 0, A.getD (a / 3) 0 + 1, A.getD (a / 3) 0 + 2], fun _ l =>
    ldRec dr (a / 3) ![l.getD 0 (OblivRAM.Word.zero w), l.getD 1 (OblivRAM.Word.zero w),
      l.getD 2 (OblivRAM.Word.zero w)] ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def ldC (A : List ℕ) (W : ℕ) (dr : Ent w → Bool) : Circuit (OblivRAM.Word w) :=
  CExt.passC ((List.range (3 * A.length)).map (ldG A W dr))
def otF (i : ℕ) (k t v pk : OblivRAM.Word w) : Elem w :=
  if (i = 0 ∨ pk.val ≠ k.val) ∧ t.val % 2 = 0 ∧ k.val < 2 ^ w - 1 then some (k, v) else none
def otG (W d1 : ℕ) (a : ℕ) : CExt.CG (OblivRAM.Word w) :=
  ⟨d1 + a, [W + 3 * (a / 3), W + 3 * (a / 3) + 1, W + 3 * (a / 3) + 2, W + 3 * (a / 3 - 1)], fun _ l =>
    encElem (otF (a / 3) (l.getD 0 (OblivRAM.Word.zero w)) (l.getD 1 (OblivRAM.Word.zero w))
      (l.getD 2 (OblivRAM.Word.zero w)) (l.getD 3 (OblivRAM.Word.zero w))) ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def otC (W n d1 : ℕ) : Circuit (OblivRAM.Word w) :=
  CExt.passC ((List.range (3 * n)).map (otG W d1))
noncomputable def cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : Circuit (OblivRAM.Word w) :=
  ldC A W dr ++ (PerfORAM.sortS 3 A.length W (fun x => x.val) ++ (bpC W A.length ++ otC W A.length d1))
def vA (p : Rebuild.RPar w) (lvD xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) : List ℕ :=
  (vAd lvD (cD c) xB (nEo c)).map (p.xout + ·)
end Headline.CircA1
end
section
namespace PerfORAM
open OblivCircuit Circ
def CompactStmt : Prop := ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => mark (OptCompact.header hs (x i))) ∧
        OptCompact.IsTightCompaction (fun r => mark (OptCompact.header hs r)) x
          (readRecs w s n 0 (c.run t (loadRecs x)))
def placeMap (m B S Q : ℕ) (a : ℕ) : ℕ :=
  if a < m then S + a else if a < m + B then Q + (a - m) else S + Q + m + B + a
theorem placeMap_inj (m B S Q : ℕ) (h : S + m ≤ Q ∨ Q + B ≤ S) : Function.Injective (placeMap m B S Q) := by
  intro a b hab
  unfold placeMap at hab
  split_ifs at hab <;> omega
theorem compact_place (hC : CompactStmt) (w s n S Q : ℕ) (hs : 0 < s) (mark : Word w → Bool)
    (hn : n < 2 ^ w) (hd : S + s * n ≤ Q ∨ Q + 2 ^ 1000 * s * n ≤ S) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 2 * (2 ^ 1000 * s * n) ∧
      (∀ g ∈ c, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + s * n) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * s * n)) ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      (∀ x : Fin n → Rec w s, OptCompact.IsTightCompaction (fun r => mark (OptCompact.header hs r)) x
        (x ∘ σ (fun i => mark (OptCompact.header hs (x i))))) ∧
      ∀ (mem : ℕ → Word w) (t : c.Tape),
        (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n → mem a = Word.zero w) →
        c.run t mem = writeRecs mem S (readRecs w s n S mem ∘
          σ (fun i => mark (OptCompact.header hs (readRecs w s n S mem i)))) := by
  classical
  set B := 2 ^ 1000 * s * n with hB
  obtain ⟨c0, hdet, har, hcost, σ, hsort⟩ := hC w s n hs mark hn
  have hinj := placeMap_inj (s * n) B S Q hd
  let c1 := renC (cmpC c0 (s * n)) (placeMap (s * n) B S Q) hinj
  let c2 := fillC Q B (Word.zero w)
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  refine ⟨c1 ++ c2, ?_, ?_, ?_, ?_, σ, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_det (renC_det hdet _ _) _ _ g hg
    · exact fillC_det _ _ _ g hg
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity har _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
  · rw [cost_append, fillC_cost]
    have hc1 : c1.cost = c0.cost := by
      simp only [c1]; rw [renC_cost, cmpC_cost]
    rw [hc1]; omega
  · intro g hg i
    rcases List.mem_append.mp hg with hg | hg
    · simp only [c1, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      have e : (renGate g' _ hinj).addr i = placeMap (s * n) B S Q (g'.addr i) := rfl
      rw [e]; unfold placeMap; split_ifs <;> omega
    · have := fillC_addr _ _ _ g hg i; omega
  · intro x
    obtain ⟨h1, h2⟩ := hsort x (tapeNe c0).some
    rw [h1] at h2; exact h2
  · intro mem t hz
    set x := readRecs w s n S mem with hx
    set u := tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)
    obtain ⟨h1, _⟩ := hsort x u
    rw [← h1, run_append, run_fillC]
    funext a
    unfold writeRecs
    by_cases hf : Q ≤ a ∧ a < Q + B
    · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
    rw [if_neg hf]
    by_cases hA : S ≤ a ∧ a < S + s * n
    · rw [dif_pos hA]
      obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
      have hb : b < s * n := by omega
      have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n))
        (tapeAppend c1 c2 t).1 mem) b
      have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
      simp only [hpb] at e1
      rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
        apply hz
        · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
        · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
      have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
          loadRecs x := by
        rw [← readRecs_view_load hs]
        funext b; split_ifs with h
        · simp [placeMap, h, Nat.add_comm]
        · rfl
      rw [hview]
      unfold readRecs
      congr 1
      have := Nat.div_add_mod b s
      simp only [Nat.add_sub_cancel_left]; omega
    · rw [dif_neg hA]
      apply run_untouched
      intro g hg i heq
      simp only [c1, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      revert heq
      show placeMap _ _ _ _ (g'.addr i) ≠ a
      unfold placeMap; split_ifs <;> omega
end PerfORAM
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
def prune (c : Circuit W) : Circuit W := c.filter fun g => g.k ≠ 0
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
open OblivCircuit OptCompactLib
def nrm (e : Ent w) : Ent w := encElem (decElem e)
def gG (A : List ℕ) (W : ℕ) (a : ℕ) : CExt.CG (OblivRAM.Word w) :=
  ⟨W + a, [A.getD (a / 3) 0, A.getD (a / 3) 0 + 1, A.getD (a / 3) 0 + 2], fun _ l =>
    nrm ![l.getD 0 (OblivRAM.Word.zero w), l.getD 1 (OblivRAM.Word.zero w),
      l.getD 2 (OblivRAM.Word.zero w)] ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def gC (A : List ℕ) (W : ℕ) : Circuit (OblivRAM.Word w) :=
  CExt.passC ((List.range (3 * A.length)).map (gG A W))
def mkW (h : OblivRAM.Word w) : Bool := decide (h = Word.ofNat w 1)
def CmpH (S W Q : ℕ) : Prop := S < 2 ^ w ∧ (W + 3 * S ≤ Q ∨ Q + 2 ^ 1000 * 3 * S ≤ W)
instance instDecidableCmpH (S W Q : ℕ) : Decidable (CmpH (w := w) S W Q) := by unfold CmpH; infer_instance
noncomputable def cmpK (hC : PerfORAM.CompactStmt) (S W Q : ℕ) : Circuit (OblivRAM.Word w) :=
  if h : CmpH (w := w) S W Q then
    PerfORAM.prune (Classical.choose (PerfORAM.compact_place hC w 3 S W Q (by norm_num) mkW h.1 h.2))
  else []
def cpA (W k : ℕ) : List ℕ := (List.range k).map (fun j => W + 3 * j)
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
def MultiStmt : Prop :=
  ∀ (w s k : ℕ) (ns : Fin k → ℕ) (hs : 0 < s) (hn : ∑ i, ns i < 2 ^ w),
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ (x y : Fin (∑ i, ns i) → Rec w s),
        uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y)
def RDStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * s * n ∧
      ∀ (dum : Rec w s) (x y : Fin n → Rec w s),
        (∀ i, mark (OptCompact.header hs (x i)) = false → x i = dum) →
        uprob (fun ω : {π : Equiv.Perm (Fin n) //
              ∀ i, mark (OptCompact.header hs (x i)) = false → π i = i} × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y)
noncomputable def renP (c0 : Circuit (Word w)) (m B S Q : ℕ) (h : S + m ≤ Q ∨ Q + B ≤ S) :
    Circuit (Word w) :=
  renC (cmpC c0 m) (placeMap m B S Q) (placeMap_inj m B S Q h)
noncomputable def plc (c0 : Circuit (Word w)) (m B S Q : ℕ) : Circuit (Word w) :=
  if h : S + m ≤ Q ∨ Q + B ≤ S then
    prune (fillC Q B (Word.zero w) ++ (renP c0 m B S Q h ++ fillC Q B (Word.zero w)))
  else []
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
noncomputable def orp0 (hO : PerfORAM.ORPStmt) (n : ℕ) : Circuit (OblivRAM.Word w) :=
  if h : n < 2 ^ w then Classical.choose (hO w 3 n (by norm_num) h) else []
noncomputable def mul0 (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) : Circuit (OblivRAM.Word w) :=
  if h : ∑ i, ns i < 2 ^ w then Classical.choose (hM w 3 k ns (by norm_num) h) else []
def mkR (r : Rec w 3) : Bool := mkW (OptCompact.header (by norm_num) r)
noncomputable def rd0 (hR : Shuf.RDStmt) (n : ℕ) : Circuit (OblivRAM.Word w) :=
  if h : n < 2 ^ w then Classical.choose (hR w 3 n (by norm_num) mkW h) else []
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
def adr (j : Fin (∑ i, ns i)) : ℕ := bs (finSigmaFinEquiv.symm j).1 + 3 * (finSigmaFinEquiv.symm j).2
def adrL : List ℕ := List.ofFn (adr ns bs)
end blocks
def zBlk {k : ℕ} (bs rz : Fin k → ℕ) : Circuit (OblivRAM.Word w) :=
  (List.finRange k).flatMap fun i => PerfORAM.Circ.fillC (bs i) (rz i) (OblivRAM.Word.zero w)
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
abbrev Sz : ℕ := ∑ i, ns i
def Bo : ℕ := 2 ^ 1003 * 3 * ns 0 * (Nat.clog 2 (ns 0) + 1)
def Bm : ℕ := 2 ^ 1003 * 3 * ∑ i : Fin (k + 1), (k + 1 - (i : ℕ)) * ns i
def Bc : ℕ := 2 ^ 1000 * 3 * Sz ns
def Br : ℕ := 2 ^ 1002 * 3 * nT
def Bq : ℕ := Bo ns + Bm ns + Bc ns + Br nT
noncomputable def rest : Circuit (OblivRAM.Word w) :=
  gC (adrL ns bs) W ++ (zBlk bs rz ++ (Shuf.plc (mul0 hM ns) (3 * Sz ns) (Bm ns) W Q ++
    (PerfORAM.Circ.fillC Q (Bc ns) (OblivRAM.Word.zero w) ++ (cmpK hC (Sz ns) W Q ++
    (PerfORAM.Circ.fillC tb tSp (OblivRAM.Word.zero w) ++ (gC (cpA W (min nT (Sz ns))) tb ++
    (Shuf.plc (rd0 hR nT) (3 * nT) (Br nT) tb Q ++
    (PerfORAM.Circ.fillC Q (Bq ns nT) (OblivRAM.Word.zero w) ++
    PerfORAM.Circ.fillC W (3 * Sz ns) (OblivRAM.Word.zero w)))))))))
noncomputable def cBs : Circuit (OblivRAM.Word w) :=
  Shuf.plc (orp0 hO (ns 0)) (3 * ns 0) (Bo ns) (bs 0) Q ++ rest hM hC hR ns bs rz W Q tb tSp nT
end circ
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
def blk (x0 : ℕ) (f : ℕ → ℕ) (l : List ℕ) : Fin (l.length + 1) → ℕ :=
  Fin.cons x0 (fun j => f (l.get j))
def xsF (a : Access.APar w) (p : Rebuild.RPar w) (c : ℕ) : List ℕ := (List.range a.L).filter (fun i => p.xl c i)
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.GRun
open OblivRAM OblivRAMLib CombX.Wrap Headline.Regmap Headline.Dict Headline.DOp Headline.GCall Headline.XLoop Headline.Access Headline.DView Headline.CCall Headline.Rebuild
def cDs (due : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | c + 1 => if due (c + 1) then 0 else cDs due c + 1
def nEs (due : ℕ → Bool) (nE : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => if due (c + 1) then nE (c + 1) else nEs due nE c
end Headline.GRun
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
def tgt (K r : ℕ) : ℕ := min (padicValNat 2 r) (K - 1)
def fullR (K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | r + 1, i => (fullR K r i && decide (tgt K (r + 1) < i)) || decide (i = tgt K (r + 1))
def xlR (K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | r + 1, i => fullR K r i &&
      (decide (i < tgt K (r + 1)) || decide (i = tgt K (r + 1) ∧ tgt K (r + 1) + 1 = K))
section counter
variable (P0 K : ℕ)
def due (c : ℕ) : Bool := decide (0 < c ∧ c % P0 = 0)
def tj (c : ℕ) : ℕ := tgt K (c / P0)
def full (c i : ℕ) : Bool := fullR K (c / P0) i
def xl (c i : ℕ) : Bool := xlR K (c / P0) i
end counter
def bt (K r i : ℕ) : ℕ := Nat.findGreatest (fun r' => 1 ≤ r' ∧ tgt K r' = i) r
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib Headline.Regmap Headline.Dict Headline.DOp Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
structure IPar (w : ℕ) where
  MP : Machine w 960
  NP : ℕ
  hNP : 0 < NP
  SpP : ℕ
  CP : ℕ → ℕ
  lv : ℕ
  nbB : ℕ
  nE : ℕ → ℕ
  P0 : ℕ
  K : ℕ
  Mlev : ℕ → ℕ → Machine w 990
  cSp : ℕ → ℕ
  cCL : ℕ → ℕ
  Z : ℕ
  nX : ℕ
  CX : ℕ → ℕ
  CB : ℕ → ℕ
  cA : ℕ → PerfORAM.EmbedR.Circ w
  cB : ℕ → PerfORAM.EmbedR.Circ w
  cC : ℕ → PerfORAM.EmbedR.Circ w
  cCE : ℕ → ℕ
  cCB : ℕ → ℕ
namespace IPar
variable (I : IPar w)
def zb : ℕ := I.SpP + 990
def bB : ℕ := lA (I.lv + 1)
def cOff : ℕ → ℕ
  | 0 => I.zb + I.Z
  | i + 1 => cOff i + 990 + I.cSp i
def toA : APar w where
  MP := I.MP
  baseP := 0
  SpP := I.SpP
  NP := I.NP
  hNP := I.hNP
  CP := I.CP
  pL := fun c => lookupP I.lv (cDs (due I.P0) c) I.bB (nEs (due I.P0) I.nE c) I.nbB
  pI := fun c => insertP I.lv (cDs (due I.P0) c)
  sbP := I.SpP
  L := I.K
  full := full I.P0 I.K
  Mc := fun c i => I.Mlev i (bt I.K (c / I.P0) i)
  cbase := fun i => I.cOff i + 990
  cSp := I.cSp
  cC := I.cCL
  csb := I.cOff
  due := due I.P0
  rb := fun _ => .halt
def toR : RPar w where
  CX := I.CX
  xa0 := 0
  xout := I.zb
  nX := I.nX
  cA := I.cA
  cB := I.cB
  cC := I.cC
  xl := xl I.P0 I.K
  tj := tj I.P0 I.K
  cCE := I.cCE
  cCB := I.cCB
  CB := I.CB
  bB := I.bB
  src := I.zb + I.nX
  nB := fun c => 3 * I.nE c
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.CircAS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA Headline.CircA1
variable {w : ℕ}
section pass
variable (Q T : ℕ)
def nb (e : Ent w) : Bool := decide (tg e / Q % 2 = 1)
def cb (e : Ent w) : Bool := decide (tg e / Q / 2 % 2 = 1)
def frT (e : Ent w) : Bool := decide (tg e % T % 4 = 0)
def mk (e : Ent w) (b : Bool) : Ent w := ![e 0, Word.ofNat w (tg e % Q + Q + 2 * Q * b.toNat), e 2]
def cx (e : Ent w) : Bool := if nb Q e then cb Q e else frT T e
def fstep (x y : Ent w) : Ent w := if key x = key y then mk Q y (cx Q T x) else y
end pass
section sem
variable (Q T : ℕ)
def ldP (j : ℕ) (e : Ent w) : Ent w :=
  if realE e = true then ![e 0, Word.ofNat w (j * T + tg e % T), e 2]
  else ![dumW, Word.ofNat w (j * T), Word.zero w]
def orig (y : Ent w) : Ent w := ![y 0, Word.ofNat w (tg y % Q % T), y 2]
def fmP (nL : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) (y : Ent w) : Ent w :=
  if realE y = true ∧ nL ≤ tg y % Q / T ∧ kp (orig Q T y) = true then
    (if nb Q y = true ∧ cb Q y = true then stamp (orig Q T y) else orig Q T y)
  else dumE
end sem
open OblivCircuit OptCompactLib
def fxG (Q T d : ℕ) (mem : Mem w) : Mem w := fun x =>
  if d + 3 ≤ x ∧ x < d + 6 then
    fstep Q T (entAt mem d 0) (entAt mem d 1) ⟨(x - (d + 3)) % 3, Nat.mod_lt _ (by norm_num)⟩
  else mem x
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def fxC (Q T d : ℕ) : Circuit (OblivRAM.Word w) := opC (six d) (six_nodup d) (fxG Q T d)
noncomputable def fpC (Q T d : ℕ) : ℕ → Circuit (OblivRAM.Word w)
  | 0 => []
  | 1 => []
  | n + 2 => fxC Q T d ++ fpC Q T (d + 3) (n + 1)
def three (d : ℕ) : List ℕ := [d, d + 1, d + 2]
theorem three_nodup (d : ℕ) : (three d).Nodup := by
  unfold three
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩ <;> simp
def mrG (f : Ent w → Ent w) (d : ℕ) (mem : Mem w) : Mem w := fun x =>
  if d ≤ x ∧ x < d + 3 then f (entAt mem d 0) ⟨(x - d) % 3, Nat.mod_lt _ (by norm_num)⟩ else mem x
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def mrC (f : Ent w → Ent w) (d : ℕ) : Circuit (OblivRAM.Word w) :=
  opC (three d) (three_nodup d) (mrG f d)
noncomputable def mpC (f : Ent w → Ent w) (d : ℕ) : ℕ → Circuit (OblivRAM.Word w)
  | 0 => []
  | n + 1 => mrC f d ++ mpC f (d + 3) n
def glG (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : CExt.CG (OblivRAM.Word w) :=
  if a / 3 < A.length then
    ⟨d + a, [A.getD (a / 3) 0, A.getD (a / 3) 0 + 1, A.getD (a / 3) 0 + 2], fun _ l =>
      ldP T (a / 3) ![l.getD 0 (OblivRAM.Word.zero w), l.getD 1 (OblivRAM.Word.zero w),
        l.getD 2 (OblivRAM.Word.zero w)] ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩⟩
  else ⟨d + a, [], fun _ _ => ldP T (a / 3) dumE ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
noncomputable def glC (A : List ℕ) (d n2 : ℕ) (T : ℕ) : Circuit (OblivRAM.Word w) :=
  CExt.passC ((List.range (3 * (A.length + n2))).map (glG A d T))
noncomputable def cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    Circuit (OblivRAM.Word w) :=
  glC A d2 n2 T ++ (PerfORAM.sortS 3 (A.length + n2) d2 (fun x => x.val) ++ (bpC d2 (A.length + n2) ++
    (fpC Q T d2 (A.length + n2) ++ (mpC (fmP Q T nL kp stamp) d2 (A.length + n2) ++
      PerfORAM.sortS 3 (A.length + n2) d2 (fun x => x.val)))))
end Headline.CircAS
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
structure AccC : Prop where
  orp : PerfORAM.ORPStmt
  multi : Shuf.MultiStmt
  cmp : PerfORAM.CompactStmt
  rd : Shuf.RDStmt
  p960 : ∀ (w N : ℕ), 1 ≤ N → N < 2 ^ w →
    ∃ (M : Machine w 960) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) ∧
      ∀ (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960),
        M.step r ≠ Op.query x nx
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
def nV (E : ℕ) : ℕ := 2 ^ I.lv + E
def nBA (E : ℕ) : ℕ := nV I E + ∑ i ∈ Finset.range I.K, nT i
def qS (E : ℕ) : ℕ :=
  2 ^ 1003 * 3 * nV I E * (Nat.clog 2 (nV I E) + 1) +
    2 ^ 1003 * 3 * ((I.K + 1) * nV I E + ∑ i ∈ Finset.range I.K, (I.K - i) * nT i) +
    2 ^ 1000 * 3 * nBA I nT E + 2 ^ 1002 * 3 * nBA I nT E
def zsz : ℕ :=
  I.nX + 3 * (n2 + m₁ + m₂) + 3 * (nV I (n2 + m₁ + m₂) + n2) + 3 * nV I (n2 + m₁ + m₂) +
    3 * nV I (n2 + m₁ + m₂) + 3 * nBA I nT (n2 + m₁ + m₂) + qS I nT (n2 + m₁ + m₂)
def mkZ : IPar w := { I with nE := fun _ => n2 + m₁ + m₂, Z := zsz I nT n2 m₁ m₂ }
def aD2 : ℕ := I.zb + I.nX + 3 * (n2 + m₁ + m₂)
def aW1 : ℕ := aD2 I n2 m₁ m₂ + 3 * (nV I (n2 + m₁ + m₂) + n2)
def aD1 : ℕ := aW1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂)
def aWb : ℕ := aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂)
def aQb : ℕ := aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂)
def nEo (c : ℕ) : ℕ := nEs (due I.P0) (fun _ => n2 + m₁ + m₂) (c - 1)
def cD (c : ℕ) : ℕ := cDs (due I.P0) (c - 1) + 1
def vAI (c : ℕ) : List ℕ :=
  CircA1.vA (mkZ I nT n2 m₁ m₂).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c
def n1 (c : ℕ) : ℕ := (vAI I nT n2 m₁ m₂ c).length
def tT : ℕ := 8 * (I.K + 1)
def qQ : ℕ := (nV I (n2 + m₁ + m₂) + n2) * tT I
noncomputable def mkI (hC : AccC) : IPar w :=
  { mkZ I nT n2 m₁ m₂ with
    cA := fun c => CircAS.cA2s (vAI I nT n2 m₁ m₂ c) (CircA1.vAdL I.lv 0 (cD I c)).length (aD2 I n2 m₁ m₂) n2
        (qQ I n2 m₁ m₂) (tT I) (kpS (mkZ I nT n2 m₁ m₂).toR c) stampE ++
      CircA1.cA1c (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂) (drpS (mkZ I nT n2 m₁ m₂).toR c)
    cB := fun c => CircBS.cBs hC.orp hC.multi hC.cmp hC.rd
        (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (CircBS.xsF (mkZ I nT n2 m₁ m₂).toA (mkZ I nT n2 m₁ m₂).toR c))
        (CircBS.blk (aD1 I n2 m₁ m₂) (mkZ I nT n2 m₁ m₂).toA.cbase
          (CircBS.xsF (mkZ I nT n2 m₁ m₂).toA (mkZ I nT n2 m₁ m₂).toR c))
        (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (CircBS.xsF (mkZ I nT n2 m₁ m₂).toA (mkZ I nT n2 m₁ m₂).toR c))
        (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
        ((mkZ I nT n2 m₁ m₂).toA.cbase ((mkZ I nT n2 m₁ m₂).toR.tj c))
        ((mkZ I nT n2 m₁ m₂).toA.cSp ((mkZ I nT n2 m₁ m₂).toR.tj c)) (nT ((mkZ I nT n2 m₁ m₂).toR.tj c))
    cC := fun c => CircC.cCc (aD2 I n2 m₁ m₂) n2
        ((mkZ I nT n2 m₁ m₂).toA.cbase ((mkZ I nT n2 m₁ m₂).toR.tj c) + 3 * nT ((mkZ I nT n2 m₁ m₂).toR.tj c))
        ((mkZ I nT n2 m₁ m₂).toR.tj c) m₁ m₂ (mkZ I nT n2 m₁ m₂).toR.src }
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.Lazy
open OblivRAM OblivHT OblivHT2 OblivRAMLib
open scoped ENNReal
variable {w K n : ℕ}
structure Env (w : ℕ) (S U : Type) where
  ν : ℕ → PMF U
  g : ℕ → S → U → S
  q : S → Option (Word w)
  rc : S → Option (Word w) × Trace → S
  d : U
variable {S U : Type}
noncomputable def lazyLookupsX {m₁ m₂ : ℕ} (E : Env w S U) (M : Machine w K) (fuel : ℕ)
    (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ℕ → ℕ → S → Regs w K → Mem w → LHist w → PMF (Option (S × Regs w K × Mem w × LHist w))
  | _, 0, s, r, mem, h => PMF.pure (some (s, r, mem, h))
  | j, T + 1, s, r, mem, h =>
    (E.ν j).bind fun u =>
      (M.run O fuel (setIn r (lookupCmdX S₁ S₂ (E.q (E.g j s u)))) mem).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) =>
          lazyLookupsX E M fuel O S₁ S₂ (j + 1) T
            (E.rc (E.g j s u) (combAnswer S₁ S₂ (E.q (E.g j s u)) (answer r'), tr)) r' mem'
            (h ++ [(combAnswer S₁ S₂ (E.q (E.g j s u)) (answer r'), tr)])
def attach (Φ : LHist w → S) :
    Option (Regs w K × Mem w × LHist w) → Option (S × Regs w K × Mem w × LHist w)
  | none => none
  | some (r, mem, h) => some (Φ h, r, mem, h)
noncomputable def tableOf {m₁ m₂ : ℕ} (I : Fin n → Elem w)
    (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n))) (Q : List (Option (Word w))) :
    Fin n → Elem w :=
  fun i => by
    classical
    exact if Placed f.1 i ∨ Placed f.2 i then none else unvisited I Q i
noncomputable def realWithXA (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).bind fun
    | none => PMF.pure none
    | some (r1, mem1, tb) =>
      (realLookupsX M fuel O (ab tb) (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).bind fun
        | none => PMF.pure none
        | some (r2, mem2, h) =>
          (M.run O fuel (setIn r2 extractCmd) mem2).map fun
            | none => none
            | some (_, mem3, te) => some (tb, readArrAt (3 * n) m₁ mem1,
                readArrAt (3 * n + 3 * m₁) m₂ mem1, h, readArr n mem3, te)
noncomputable def realExpXA (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (I : Fin n → Elem w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => realWithXA m₁ m₂ M fuel O I ab T π
noncomputable def idealExpXA (m₁ m₂ : ℕ) (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n)
    (T : ℕ) : PMF (Option (OutcomeX w n m₁ m₂)) :=
  (Sim T).bind fun L =>
    (κ I (queried (ab (L.getD 0 [])) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T []))
        (L.getD 0 []) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
        some (L.getD 0 [], placeArr I f.1 ∘ ⇑σ₁, placeArr I f.2 ∘ ⇑σ₂,
          idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [],
          tableOf I f (queried (ab (L.getD 0 []))
            (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])) ∘ ⇑σ,
          L.getD (T + 1) [])
def HTSecureXA (n m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (ε : ℝ) : Prop :=
  ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
    ∀ (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ),
      (∀ t, (ab t).input = I) → (∀ t, Valid (ab t)) →
      OblivRAM.Close (realExpXA m₁ m₂ M fuel I ab T) (idealExpXA m₁ m₂ Sim κ I ab T) ε
end Headline.Lazy
end
section
set_option autoImplicit false
namespace Headline
open OblivRAM OblivHT OblivHT2
def CombXAStmt : Prop :=
  ∀ (w n lam : ℕ), 2 ^ 16 ≤ lam → (Nat.log 2 lam) ^ 11 ≤ n → 32 * n ≤ 2 ^ w →
    (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w →
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧
      HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140)
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140 * n) ∧
      Lazy.HTSecureXA n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹)
end Headline
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
structure Hard (w N lam : ℕ) : Prop where
  hN : 1 ≤ N
  hNw : 32 * N ≤ 2 ^ w
  hlam : 2 ^ 16 ≤ lam
  hx : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16
  hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w
  hL : 2 ^ 50 < Nat.clog 2 N + 1
theorem two_mul_le_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have := Nat.lt_two_pow_self (n := a); rw [pow_succ]; omega
section par
variable (w N lam : ℕ)
def ell : ℕ := Nat.log 2 lam
def xx : ℕ := Nat.log 2 (ell lam)
def l0 : ℕ := 11 * (xx lam + 1)
def LL : ℕ := Nat.clog 2 N
def KK : ℕ := LL N - l0 lam
def mS : ℕ := 4 * (ell lam + 1)
def n2v : ℕ := KK N lam * (mS lam + mS lam)
def EE : ℕ := n2v N lam + mS lam + mS lam
def nTv (i : ℕ) : ℕ := min (2 ^ (l0 lam + 1 + i)) N
def bBv : ℕ := lA (l0 lam + 1 + 1)
def NPv : ℕ := bBv lam + 3 * EE N lam
def cSpv (i : ℕ) : ℕ := 2 ^ 1140 * nTv N lam i + 3 * nTv N lam i + 3 * (mS lam + mS lam)
end par
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem L_ge : 2 ^ 50 ≤ LL N := by have := h.hL; unfold LL; omega
theorem N_gt : 2 ^ (LL N - 1) < N := by
  have hL := L_ge h
  have h1 : 1 < N := by
    by_contra hc; rw [not_lt] at hc
    have : Nat.clog 2 N = 0 := Nat.clog_of_right_le_one hc 2
    unfold LL at hL; rw [this] at hL; norm_num at hL
  have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  unfold LL; simpa [Nat.pred_eq_sub_one] using this
omit h in
theorem ell_lt : ell lam < 2 ^ (xx lam + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
theorem l0_le : l0 lam + 2 ≤ LL N := by
  have := h.hx; have := L_ge h
  unfold l0 xx ell; omega
omit h in
theorem ell11 : ell lam ^ 11 ≤ 2 ^ l0 lam := by
  have h1 : ell lam ^ 11 ≤ (2 ^ (xx lam + 1)) ^ 11 := Nat.pow_le_pow_left (ell_lt (lam := lam)).le 11
  rw [← pow_mul] at h1; unfold l0; rw [Nat.mul_comm]; exact h1
theorem pl0_lt : 2 * 2 ^ l0 lam ≤ 2 ^ (LL N - 1) := by
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by have := l0_le h; omega)
theorem nT_ge (i : ℕ) : ell lam ^ 11 ≤ nTv N lam i := by
  have h1 := ell11 (lam := lam)
  have h2 := pl0_lt h; have h3 := N_gt h
  have h4 : 2 ^ l0 lam ≤ 2 ^ (l0 lam + 1 + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold nTv; rw [le_min_iff]; omega
theorem nT_le (i : ℕ) : 32 * nTv N lam i ≤ 2 ^ w := by
  have := h.hNw; have : nTv N lam i ≤ N := min_le_right _ _; omega
theorem ell1_le : ell lam + 1 ≤ 2 ^ (2 ^ 16 + 1) := by
  have := ell_lt (lam := lam)
  have : 2 ^ (xx lam + 1) ≤ 2 ^ (2 ^ 16 + 1) := Nat.pow_le_pow_right (by norm_num) (by have := h.hx; unfold xx ell at *; omega)
  omega
theorem E_small : 64 * EE N lam ≤ 2 ^ (LL N - 1) := by
  have hL := L_ge h
  have he := ell1_le h
  set a := LL N - 1 - (2 ^ 16 + 10) with ha
  have h1 : LL N + 1 ≤ 2 ^ a := by
    have := two_mul_le_pow a
    have : 2 ^ 16 + 12 ≤ a := by rw [ha]; omega
    omega
  have hK : KK N lam + 1 ≤ LL N + 1 := by unfold KK; omega
  have hE : EE N lam = (KK N lam + 1) * (8 * (ell lam + 1)) := by
    unfold EE n2v mS; ring
  have h2 : 64 * EE N lam ≤ 2 ^ a * 2 ^ (2 ^ 16 + 10) := by
    rw [hE]
    calc 64 * ((KK N lam + 1) * (8 * (ell lam + 1))) = (KK N lam + 1) * ((ell lam + 1) * 2 ^ 9) := by ring
      _ ≤ 2 ^ a * (2 ^ (2 ^ 16 + 1) * 2 ^ 9) :=
          Nat.mul_le_mul (hK.trans h1) (Nat.mul_le_mul_right _ he)
      _ = 2 ^ a * 2 ^ (2 ^ 16 + 10) := by rw [← pow_add]
  rw [← pow_add, show a + (2 ^ 16 + 10) = LL N - 1 by omega] at h2
  exact h2
omit h in
theorem E_pos : 1 ≤ EE N lam := by unfold EE mS; omega
theorem NP_lt : NPv N lam < 2 ^ w := by
  have h1 := E_small h; have h2 := N_gt h; have := h.hNw
  have h3 : bBv lam ≤ 6 * 2 ^ (l0 lam + 2) := by
    unfold bBv lA; rw [show l0 lam + 1 + 1 = l0 lam + 2 by ring]; omega
  have h4 : 2 ^ (l0 lam + 2) ≤ 2 ^ LL N := Nat.pow_le_pow_right (by norm_num) (l0_le h)
  have h6 : 2 ^ LL N = 2 * 2 ^ (LL N - 1) := by
    rw [← pow_succ']; congr 1; have := L_ge h; omega
  unfold NPv; omega
omit h in
theorem NP_pos : 1 ≤ NPv N lam := by have := E_pos (N := N) (lam := lam); unfold NPv; omega
end num
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
include hC h in
theorem pex : ∃ (M : Machine w 960) (fuel : ℕ),
    CostBound (NPv N lam) M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 (NPv N lam) : ℝ) + 1) ^ 3)
      (2 ^ 1100 * (NPv N lam + 1)) ∧
    StatSecure (NPv N lam) M fuel (fun _ => 0) ∧
    ∀ (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960), M.step r ≠ Op.query x nx :=
  hC.p960 w (NPv N lam) NP_pos (NP_lt h)
noncomputable def MPv : Machine w 960 := Classical.choose (pex (N := N) (lam := lam) hC h)
noncomputable def Mlv (i : ℕ) : ℕ → Machine w 990 := Classical.choose (hX w (nTv N lam i) lam h.hlam (nT_ge h i) (nT_le h i) h.hw)
noncomputable def baseI : IPar w where
  MP := MPv hC h
  NP := NPv N lam
  hNP := NP_pos
  SpP := 2 ^ 1100 * (NPv N lam + 1)
  CP := CP
  lv := l0 lam + 1
  nbB := Nat.log 2 (EE N lam) + 1
  nE := fun _ => EE N lam
  P0 := 2 ^ l0 lam
  K := KK N lam
  Mlev := Mlv hX h
  cSp := cSpv N lam
  cCL := cCL
  Z := 0
  nX := NPv N lam
  CX := CX
  CB := CB
  cA := fun _ => []
  cB := fun _ => []
  cC := fun _ => []
  cCE := cCE
  cCB := cCB
noncomputable def hI : IPar w :=
  mkI (baseI hX hC h CP CX CB cCL cCE cCB) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section bud
variable (w N lam : ℕ)
def nbBv : ℕ := Nat.log 2 (EE N lam) + 1
def rqR : ℕ := NPv N lam + 3 * EE N lam + 1
def rqC (c : ℕ) : ℕ :=
  (lkc (l0 lam + 1) 0 + (nbBv N lam + 3)) + (3 + icnt (l0 lam + 1) 0 (cDs (due (2 ^ l0 lam)) c)) +
    if due (2 ^ l0 lam) c then rqR N lam else 0
def RqP (c : ℕ) : ℕ := ∑ c' ∈ Finset.range (c + 1), rqC N lam c'
def budP (c : ℕ) : ℕ :=
  min (2 ^ w * 2 ^ w - 1) (2 ^ 1100 * (Nat.clog 2 (NPv N lam) + 1) ^ 3 * RqP N lam c)
def cCLv (_ : ℕ) : ℕ := 2 ^ 1140
noncomputable def cCBv (i : ℕ) : ℕ :=
  ⌈(2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2))⌉₊
end bud
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def hJ : IPar w :=
  hI hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)
include h
end inst
end Headline.HBud
end
section
namespace Headline
open OblivRAM OblivRAMLib
noncomputable def err (w N lam T : ℕ) : ℝ :=
  if T ≤ 2 ^ w then
    (T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
  else 1
noncomputable def costBound (N lam T : ℕ) : ℝ :=
  let L : ℝ := Nat.clog 2 N
  let l : ℝ := Nat.log 2 lam
  2 ^ 1200 * (T : ℝ) * (L + L ^ 2 / l ^ 2 + (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1)
end Headline
end


