-- Prove2me | Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base
-- name    : LinearSetReconciliation327_Main_ZR_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:25.442985+00:00
-- url     : https://prove2.me/theorems/d1f84ba4-bb41-593c-aede-d1a689b82fbb
-- title:
--   Theorem 6.5 library chunk Base
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Mathlib
import Definitions.hex_dc.hex_86.Def_LinearSetReconciliation327_Main_WordRAM
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel
import Definitions.hex_40.hex_62.Def_LinearSetReconciliation327_Main_Pinsketch
import Theorems.hex_76.hex_17.Thm_LinearSetReconciliation327_Main_proposition_2_1

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def R (r : ℕ) : Fin 16 := ⟨r % 16, Nat.mod_lt _ (by norm_num)⟩
inductive Ex where
  | c (v : ℕ)
  | m (a : Ex)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | mod (a b : Ex)
  | band (a b : Ex)
  | bor (a b : Ex)
  | bxor (a b : Ex)
  | shl (a b : Ex)
  | shr (a b : Ex)
  | lt (a b : Ex)
  | det (a : Ex)
  | perm (k a : Ex)
  | pinv (k a : Ex)
  | coeff (k a : Ex)
def Ex.eval (E : RAMEnv) (mem : ℕ → ℕ) : Ex → ℕ
  | .c v => v % 2 ^ E.W
  | .m a => mem (a.eval E mem) % 2 ^ E.W
  | .add a b => (a.eval E mem + b.eval E mem) % 2 ^ E.W
  | .sub a b => (a.eval E mem + 2 ^ E.W - b.eval E mem) % 2 ^ E.W
  | .mul a b => (a.eval E mem * b.eval E mem) % 2 ^ E.W
  | .div a b => (a.eval E mem / b.eval E mem) % 2 ^ E.W
  | .mod a b => (a.eval E mem % b.eval E mem) % 2 ^ E.W
  | .band a b => (a.eval E mem &&& b.eval E mem) % 2 ^ E.W
  | .bor a b => (a.eval E mem ||| b.eval E mem) % 2 ^ E.W
  | .bxor a b => (a.eval E mem ^^^ b.eval E mem) % 2 ^ E.W
  | .shl a b => (a.eval E mem * 2 ^ b.eval E mem) % 2 ^ E.W
  | .shr a b => (a.eval E mem / 2 ^ b.eval E mem) % 2 ^ E.W
  | .lt a b => (if a.eval E mem < b.eval E mem then 1 else 0) % 2 ^ E.W
  | .det a => E.det (a.eval E mem) % 2 ^ E.W
  | .perm k a => E.perm (k.eval E mem) (a.eval E mem) % 2 ^ E.W
  | .pinv k a => E.permInv (k.eval E mem) (a.eval E mem) % 2 ^ E.W
  | .coeff k a => E.coeff (k.eval E mem) (a.eval E mem) % 2 ^ E.W
def Ex.compile : Ex → ℕ → List Instr
  | .c v, r => [.imm (R r) v]
  | .m a, r => a.compile r ++ [.load (R r) (R r)]
  | .add a b, r => a.compile r ++ b.compile (r + 1) ++ [.add (R r) (R r) (R (r + 1))]
  | .sub a b, r => a.compile r ++ b.compile (r + 1) ++ [.sub (R r) (R r) (R (r + 1))]
  | .mul a b, r => a.compile r ++ b.compile (r + 1) ++ [.mul (R r) (R r) (R (r + 1))]
  | .div a b, r => a.compile r ++ b.compile (r + 1) ++ [.div (R r) (R r) (R (r + 1))]
  | .mod a b, r => a.compile r ++ b.compile (r + 1) ++ [.mod (R r) (R r) (R (r + 1))]
  | .band a b, r => a.compile r ++ b.compile (r + 1) ++ [.band (R r) (R r) (R (r + 1))]
  | .bor a b, r => a.compile r ++ b.compile (r + 1) ++ [.bor (R r) (R r) (R (r + 1))]
  | .bxor a b, r => a.compile r ++ b.compile (r + 1) ++ [.bxor (R r) (R r) (R (r + 1))]
  | .shl a b, r => a.compile r ++ b.compile (r + 1) ++ [.shl (R r) (R r) (R (r + 1))]
  | .shr a b, r => a.compile r ++ b.compile (r + 1) ++ [.shr (R r) (R r) (R (r + 1))]
  | .lt a b, r => a.compile r ++ b.compile (r + 1) ++ [.lt (R r) (R r) (R (r + 1))]
  | .det a, r => a.compile r ++ [.qDet (R r) (R r)]
  | .perm k a, r => k.compile r ++ a.compile (r + 1) ++ [.qPerm (R r) (R r) (R (r + 1))]
  | .pinv k a, r => k.compile r ++ a.compile (r + 1) ++ [.qPermInv (R r) (R r) (R (r + 1))]
  | .coeff k a, r => k.compile r ++ a.compile (r + 1) ++ [.qCoeff (R r) (R r) (R (r + 1))]
def Ex.size : Ex → ℕ
  | .c _ => 1
  | .m a => a.size + 1
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .band a b | .bor a b | .bxor a b
  | .shl a b | .shr a b | .lt a b => a.size + b.size + 1
  | .det a => a.size + 1
  | .perm k a | .pinv k a | .coeff k a => k.size + a.size + 1
def Ex.depth : Ex → ℕ
  | .c _ => 1
  | .m a => a.depth
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .band a b | .bor a b | .bxor a b
  | .shl a b | .shr a b | .lt a b => max a.depth (b.depth + 1)
  | .det a => a.depth
  | .perm k a | .pinv k a | .coeff k a => max k.depth (a.depth + 1)
inductive St where
  | skip
  | store (a v : Ex)
  | seq (s t : St)
  | ite (c : Ex) (s t : St)
  | loop (c : Ex) (s : St)
  | emu (k cfg : ℕ)
structure EmuGen where
  code : Program → ℕ → ℕ → List Instr
  len : Program → ℕ
def St.len (G : EmuGen) (progs : List Program) : St → ℕ
  | .skip => 0
  | .store a v => a.size + v.size + 1
  | .seq s t => s.len G progs + t.len G progs
  | .ite c s t => c.size + 1 + s.len G progs + 1 + t.len G progs
  | .loop c s => c.size + 1 + s.len G progs + 1
  | .emu k _ => G.len (progs.getD k [])
def St.compile (G : EmuGen) (progs : List Program) : St → ℕ → List Instr
  | .skip, _ => []
  | .store a v, _ => a.compile 0 ++ v.compile 1 ++ [.store (R 0) (R 1)]
  | .seq s t, base => s.compile G progs base ++ t.compile G progs (base + s.len G progs)
  | .ite c s t, base =>
      c.compile 0 ++ [.jz (R 0) (base + c.size + 1 + s.len G progs + 1)] ++
        s.compile G progs (base + c.size + 1) ++
        [.jmp (base + c.size + 1 + s.len G progs + 1 + t.len G progs)] ++
        t.compile G progs (base + c.size + 1 + s.len G progs + 1)
  | .loop c s, base =>
      c.compile 0 ++ [.jz (R 0) (base + c.size + 1 + s.len G progs + 1)] ++
        s.compile G progs (base + c.size + 1) ++ [.jmp base]
  | .emu k cfg, base => G.code (progs.getD k []) cfg base
def WP (G : EmuGen) (progs : List Program) (E : RAMEnv) (s : St) (m : ℕ → ℕ)
    (Q : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (P : Program) (base : ℕ) (st : RAMState),
    (∀ i < s.len G progs, P[base + i]? = (s.compile G progs base)[i]?) →
    st.pc = base → st.mem = m →
    ∃ k : ℕ, ((step P E)^[k] st).pc = base + s.len G progs ∧ Q k ((step P E)^[k] st).mem
structure Cfg where
  Wc : ℕ
  fuel : ℕ
  S : ℕ
  pw : ℕ
  bo : ℕ
  Mb : ℕ
  detBase : ℕ
  permOff : ℕ
  permCnt : ℕ
  coeffOff : ℕ
  coeffCnt : ℕ
  vsize : ℕ
def readCfg (m : ℕ → ℕ) (cfg : ℕ) : Cfg :=
  ⟨m cfg, m (cfg + 1), m (cfg + 2), m (cfg + 3), m (cfg + 4), m (cfg + 5), m (cfg + 6),
    m (cfg + 7), m (cfg + 8), m (cfg + 9), m (cfg + 10), m (cfg + 11)⟩
def Cfg.flag (g : Cfg) (a : ℕ) : ℕ := g.S + g.vsize + a
def Cfg.lst (g : Cfg) (i : ℕ) : ℕ := g.S + g.vsize + g.pw + i
def Cfg.top (g : Cfg) : ℕ := g.S + g.vsize + 2 * g.pw
def bitAt (W : ℕ) (m : ℕ → ℕ) (p : ℕ) : ℕ := m (p / W) / 2 ^ (p % W) % 2
def unpackW (W : ℕ) (m : ℕ → ℕ) (g : Cfg) (a : ℕ) : ℕ :=
  ∑ i ∈ range g.Wc, if a * g.Wc + i < g.Mb then bitAt W m (g.bo + a * g.Wc + i) * 2 ^ i else 0
def VV (W : ℕ) (m : ℕ → ℕ) (g : Cfg) (a : ℕ) : ℕ :=
  if a < g.pw ∧ m (g.flag a) = 0 then unpackW W m g a else m (g.S + a)
def childStart (W : ℕ) (m : ℕ → ℕ) (cfg : ℕ) : RAMState :=
  ⟨0, fun i => m (cfg + 16 + i.val),
    fun a => if a < (readCfg m cfg).vsize then VV W m (readCfg m cfg) a else 0⟩
def EmuAgree (E Ec : RAMEnv) (g : Cfg) : Prop :=
  Ec.W = g.Wc ∧
  (∀ a ≤ 2 ^ g.Wc, Ec.det a = E.det (g.detBase + a)) ∧
  (∀ k a, k ≤ 2 ^ g.Wc → a ≤ 2 ^ g.Wc →
    Ec.perm k a = if k < g.permCnt then E.perm (g.permOff + k) a else 0) ∧
  (∀ k a, k ≤ 2 ^ g.Wc → a ≤ 2 ^ g.Wc →
    Ec.permInv k a = if k < g.permCnt then E.permInv (g.permOff + k) a else 0) ∧
  (∀ k a, k ≤ 2 ^ g.Wc → a ≤ 2 ^ g.Wc →
    Ec.coeff k a = if k < g.coeffCnt then E.coeff (g.coeffOff + k) a else 0)
def EmuPre (W : ℕ) (m : ℕ → ℕ) (cfg : ℕ) : Prop :=
  let g := readCfg m cfg
  1 ≤ g.Wc ∧ g.Wc + 2 ≤ W ∧ 2 ^ g.Wc + 1 ≤ g.vsize ∧ g.top < 2 ^ W ∧ cfg + 64 < 2 ^ W ∧
  (cfg + 64 ≤ g.S ∨ g.top ≤ cfg) ∧ g.fuel < 2 ^ W ∧ g.detBase + 2 ^ g.Wc < 2 ^ W ∧
  g.permOff + g.permCnt ≤ 2 ^ W ∧ g.coeffOff + g.coeffCnt ≤ 2 ^ W ∧
  g.Mb ≤ g.pw * g.Wc ∧ g.bo + g.pw * g.Wc < 2 ^ W ∧
  (g.bo + g.pw * g.Wc) / W + 2 ≤ g.S ∧ (g.bo + g.pw * g.Wc) / W + 2 ≤ cfg ∧
  (∀ i < 16, m (cfg + 16 + i) ≤ 2 ^ g.Wc) ∧
  (∀ a < g.pw, m (g.flag a) = 0) ∧
  m (cfg + 12) = W ∧ g.permCnt < 2 ^ W ∧ g.coeffCnt < 2 ^ W
def TouchedOK (m' : ℕ → ℕ) (cfg : ℕ) (g : Cfg) : Prop :=
  m' (cfg + 33) ≤ g.pw ∧ (∀ i < m' (cfg + 33), m' (g.lst i) < g.pw) ∧
  (∀ i < m' (cfg + 33), ∀ j < m' (cfg + 33), m' (g.lst i) = m' (g.lst j) → i = j) ∧
  (∀ a < g.pw, m' (g.flag a) = if ∃ i < m' (cfg + 33), m' (g.lst i) = a then 1 else 0)
def emuK : ℕ := 1000
def EmuPost (W : ℕ) (Ec : RAMEnv) (P : Program) (cfg : ℕ) (m m' : ℕ → ℕ) (c : ℕ) : Prop :=
  let g := readCfg m cfg
  let c0 := childStart W m cfg
  (∀ x, (x < g.S ∨ g.top ≤ x) → (x < cfg + 16 ∨ cfg + 64 ≤ x) → m' x = m x) ∧
  ((∃ k ≤ g.fuel, Halted P ((step P Ec)^[k] c0) ∧ (∀ j < k, ¬ Halted P ((step P Ec)^[j] c0)) ∧
      m' (cfg + 32) = 1 ∧ c ≤ emuK * (k + 1) ∧
      (∀ i : Fin 16, m' (cfg + 16 + i.val) = ((step P Ec)^[k] c0).regs i) ∧
      (∀ a < g.vsize, VV W m' g a = ((step P Ec)^[k] c0).mem a) ∧
      (∀ a, g.vsize ≤ a → ((step P Ec)^[k] c0).mem a = 0) ∧
      TouchedOK m' cfg g ∧ m' (cfg + 33) ≤ k) ∨
   ((∀ k ≤ g.fuel, ¬ Halted P ((step P Ec)^[k] c0)) ∧ m' (cfg + 32) = 0 ∧
      c ≤ emuK * (g.fuel + 1)))
def LenOK (G : EmuGen) : Prop := ∀ (P : Program) (cfg base : ℕ), (G.code P cfg base).length = G.len P
def EmuOK (G : EmuGen) : Prop :=
  LenOK G ∧ ∀ (progs : List Program) (k cfg : ℕ) (E Ec : RAMEnv) (m : ℕ → ℕ) (Q : ℕ → (ℕ → ℕ) → Prop),
    cfg < 2 ^ E.W → EmuAgree E Ec (readCfg m (E.det cfg % 2 ^ E.W)) → EmuPre E.W m (E.det cfg % 2 ^ E.W) →
    (∀ c m', EmuPost E.W Ec (progs.getD k []) (E.det cfg % 2 ^ E.W) m m' c → Q c m') →
    WP G progs E (.emu k cfg) m Q
end LinearSetReconciliation327.Main.Z
end

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def kHdec : ℕ := 0
def kHup : ℕ := 1
def kPdec : ℕ := 2
def kCup : ℕ := 3
def kCdec : ℕ := 4
def dMode : ℕ := 0   
def dN : ℕ := 1      
def dD : ℕ := 2      
def dB : ℕ := 3      
def dW : ℕ := 4      
def dEll : ℕ := 5    
def dVB : ℕ := 6     
def dFree : ℕ := 7   
def dT : ℕ := 8      
def dM : ℕ := 9      
def dMul : ℕ := 10   
def dInv : ℕ := 11   
def dPow : ℕ := 12   
def dTpl : ℕ := 13   
def dNN : ℕ := 14    
def dTW : ℕ := 15    
def dCfg : ℕ := 17   
structure Tpl where
  Wc : ℕ
  fuelDec : ℕ
  fuelUp : ℕ
  pw : ℕ
  bo : ℕ
  Mb : ℕ
  detBase : ℕ
  permOff : ℕ
  permCnt : ℕ
  coeffOff : ℕ
  coeffCnt : ℕ
  vsize : ℕ   
  RS : ℕ      
def tWc : ℕ := 0
def tFuelDec : ℕ := 1
def tFuelUp : ℕ := 2
def tPw : ℕ := 3
def tBo : ℕ := 4
def tMb : ℕ := 5
def tDetBase : ℕ := 6
def tPermOff : ℕ := 7
def tPermCnt : ℕ := 8
def tCoeffOff : ℕ := 9
def tCoeffCnt : ℕ := 10
def tVsize : ℕ := 11
def tRS : ℕ := 12
def kapChild (s : ℕ) : ℕ := s
def kapPin (ell i : ℕ) : ℕ := ell + i
def kapCR (ell B : ℕ) : ℕ := ell + B + 1
def tplAt (det : ℕ → ℕ) (κ : ℕ) : Tpl :=
  let b := det dTpl + 16 * κ
  ⟨det (b + tWc), det (b + tFuelDec), det (b + tFuelUp), det (b + tPw), det (b + tBo),
    det (b + tMb), det (b + tDetBase), det (b + tPermOff), det (b + tPermCnt), det (b + tCoeffOff),
    det (b + tCoeffCnt), det (b + tVsize), det (b + tRS)⟩
noncomputable def encF {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : ℕ :=
  ∑ k : Fin w, (b.repr z k).val * 2 ^ (k : ℕ)
def FieldTables {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F) (det : ℕ → ℕ) (NN B : ℕ) : Prop :=
  (∀ x y : F, det (det dMul + encF b x * 2 ^ w + encF b y) = encF b (x * y)) ∧
  (∀ x : F, det (det dInv + encF b x) = encF b x⁻¹) ∧
  (∀ v < NN, ∀ a < B, det (det dPow + v * B + a) = encF b (ι v ^ (2 * a + 1)))
def SeedLink {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (E : RAMEnv) (n d B : ℕ)
    (π : Equiv.Perm (Fin n)) (α : Fin d → Fin B → Fˣ) : Prop :=
  (∀ i : Fin n, E.perm 0 i.val = (π i).val) ∧
  (∀ p : Fin n, E.permInv 0 p.val = (π.symm p).val) ∧
  (∀ (j : Fin d) (a : Fin B), E.coeff 0 (j.val * B + a.val) + 1 = encF b ((α j a : Fˣ) : F))
def blockOf {M : ℕ} (y : Fin M → ZMod 2) (bo Ms : ℕ) : Fin Ms → ZMod 2 :=
  fun q => if h : bo + q.val < M then y ⟨bo + q.val, h⟩ else 0
end LinearSetReconciliation327.Main.Z
end

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def togStart (E : RAMEnv) {M : ℕ} (y : Fin M → ZMod 2) (i : ℕ) : ℕ → ℕ :=
  Function.update (packMem E.W y) (E.det dVB % 2 ^ E.W) i
def decStart (E : RAMEnv) {M : ℕ} (y : Fin M → ZMod 2) : ℕ → ℕ :=
  hintMem E.W y []
def TplAgree (E Ec : RAMEnv) (t : Tpl) : Prop :=
  EmuAgree E Ec ⟨t.Wc, 0, 0, t.pw, t.bo, t.Mb, t.detBase, t.permOff, t.permCnt, t.coeffOff,
    t.coeffCnt, t.vsize⟩
def boOf {L : ℕ} (Ms : Fin L → ℕ) (s : ℕ) : ℕ := ∑ t : Fin L, if t.val < s then Ms t else 0
def dRSmax : ℕ := 16
def vecOf (N : ℕ) (S : Finset ℕ) : Fin N → ZMod 2 := fun i => if i.val ∈ S then 1 else 0
def outState (m : ℕ → ℕ) (VB : ℕ) : RAMState :=
  ⟨0, fun r => if r.val = 0 then m VB else if r.val = 1 then m (VB + 1) else 0, m⟩
structure M2 (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] where
  P : TopParams
  b : Module.Basis (Fin P.w) (ZMod 2) F
  ι : ℕ → F
  lr : (P.scheme b ι).LocalSeed
  Ws : Fin P.ell → ℕ
  Ms : Fin P.ell → ℕ
  Hs : (s : Fin P.ell) → (Fin P.d → ZMod 2) →ₗ[ZMod 2] (Fin (Ms s) → ZMod 2)
  Ecs : Fin P.ell → RAMEnv
  Wp : ℕ → ℕ
  Ep : ℕ → RAMEnv
  Wcr : ℕ
  R : ℕ
  Hcr : (Fin P.n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)
  Ecr : RAMEnv
namespace M2
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (D : M2 F)
noncomputable def Mtot : ℕ := boOf D.Ms D.P.ell + D.R
noncomputable def boCR : ℕ := boOf D.Ms D.P.ell
noncomputable def unitBit (j v a k : ℕ) : ZMod 2 :=
  if h : j < D.P.d ∧ a < D.P.B then
    ((encF D.b (((D.lr.2 ⟨j, h.1⟩ ⟨a, h.2⟩ : Fˣ) : F) * D.ι v ^ (2 * a + 1)) / 2 ^ k % 2 : ℕ) :
      ZMod 2)
  else 0
noncomputable def colVec (x : Finset ℕ) (s : Fin D.P.ell) : Fin D.P.d → ZMod 2 := fun j =>
  (D.P.scheme D.b D.ι).code j (D.lr.2 j) ((D.P.scheme D.b D.ι).rowOf D.lr x j) s
noncomputable def togDelta (i : Fin D.P.n) : Fin D.Mtot → ZMod 2 := fun p =>
  let pi := (D.lr.1 i).val
  let j := pi % D.P.d
  let v := pi / D.P.d
  (∑ s : Fin D.P.ell, if h : boOf D.Ms s.val ≤ p.val ∧ p.val < boOf D.Ms s.val + D.Ms s then
      D.Hs s (if hj : j < D.P.d then
          (if D.unitBit j v (s.val / D.P.w) (s.val % D.P.w) = 1 then Pi.single ⟨j, hj⟩ 1 else 0)
          else 0) ⟨p.val - boOf D.Ms s.val, by have := h.2; omega⟩
    else 0) +
  (if h : D.boCR ≤ p.val then D.Hcr (Pi.single i 1) ⟨p.val - D.boCR, by
      have h1 := p.isLt; have h2 : D.Mtot = D.boCR + D.R := rfl; omega⟩ else 0)
noncomputable def hintList (x : Finset ℕ) (s : Fin D.P.ell) : List ℕ :=
  ((List.finRange D.P.d).filter fun j =>
    decide ((D.P.scheme D.b D.ι).exactPred D.lr x ∅ s j = none)).map Fin.val
end M2
structure M2OK {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (progs : List Program)
    (E : RAMEnv) (D : M2 F) : Prop where
  mode : E.det dMode = 2
  hn : E.det dN = D.P.n
  hd : E.det dD = D.P.d
  hB : E.det dB = D.P.B
  hw : E.det dW = D.P.w
  hell : E.det dEll = D.P.ell
  hNN : E.det dNN = D.P.N
  ht : E.det dT = D.P.resid
  hM : E.det dM = D.Mtot
  hTW : E.det dTW = E.W
  hcfg : E.det dCfg = E.det dVB + 128
  d_pos : 1 ≤ D.P.d
  d_lt : 2 * D.P.d < D.P.n
  w_pos : 1 ≤ D.P.w
  B_pos : 1 ≤ D.P.B
  field : FieldTables D.b D.ι E.det D.P.N D.P.B
  addr : D.P.IsAddress D.ι
  seed : SeedLink D.b E D.P.n D.P.d D.P.B D.lr.1 D.lr.2
  tplC : ∀ s : Fin D.P.ell, (tplAt E.det (kapChild s.val)).Wc = D.Ws s ∧
    (tplAt E.det (kapChild s.val)).pw = wordsOf (D.Ws s) (D.Ms s) ∧
    (tplAt E.det (kapChild s.val)).bo = boOf D.Ms s.val ∧
    (tplAt E.det (kapChild s.val)).Mb = D.Ms s ∧
    (tplAt E.det (kapChild s.val)).vsize = 2 ^ D.Ws s + 1 + D.P.d ∧
    TplAgree E (D.Ecs s) (tplAt E.det (kapChild s.val)) ∧ (D.Ecs s).W = D.Ws s
  tplP : ∀ i ≤ D.P.B, (tplAt E.det (kapPin D.P.ell i)).Wc = D.Wp i ∧
    (tplAt E.det (kapPin D.P.ell i)).pw = 0 ∧ (tplAt E.det (kapPin D.P.ell i)).Mb = 0 ∧
    (tplAt E.det (kapPin D.P.ell i)).bo = 0 ∧
    (tplAt E.det (kapPin D.P.ell i)).vsize = 2 ^ D.Wp i + 1 ∧
    TplAgree E (D.Ep i) (tplAt E.det (kapPin D.P.ell i)) ∧ (D.Ep i).W = D.Wp i
  tplR : (tplAt E.det (kapCR D.P.ell D.P.B)).Wc = D.Wcr ∧
    (tplAt E.det (kapCR D.P.ell D.P.B)).pw = wordsOf D.Wcr D.R ∧
    (tplAt E.det (kapCR D.P.ell D.P.B)).bo = D.boCR ∧
    (tplAt E.det (kapCR D.P.ell D.P.B)).Mb = D.R ∧
    (tplAt E.det (kapCR D.P.ell D.P.B)).vsize = 2 ^ D.Wcr + 1 ∧
    TplAgree E D.Ecr (tplAt E.det (kapCR D.P.ell D.P.B)) ∧ D.Ecr.W = D.Wcr
  togC : ∀ s : Fin D.P.ell, TogglesWithin (progs.getD kHup []) (D.Ecs s) (D.Hs s)
    ((tplAt E.det (kapChild s.val)).fuelUp : ℝ)
  togR : TogglesWithin (progs.getD kCup []) D.Ecr D.Hcr
    ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp : ℝ)
  decC : ∀ (s : Fin D.P.ell) (y : Fin (D.Ms s) → ZMod 2) (J : List ℕ), J.Nodup →
    (∀ v ∈ J, v < D.P.d) → ∃ s' : RAMState, HaltsWithin (progs.getD kHdec []) (D.Ecs s)
      ((tplAt E.det (kapChild s.val)).fuelDec : ℝ) (decoderStart (D.Ws s) y J) s'
  pin : ∀ i ≤ D.P.B, ∀ y : Fin (i * D.P.w) → ZMod 2, ∃ s' : RAMState,
    HaltsWithin (progs.getD kPdec []) (D.Ep i) ((tplAt E.det (kapPin D.P.ell i)).fuelDec : ℝ)
      (decoderStart (D.Wp i) y []) s' ∧
    (s'.regs 2 ≠ 0 → ∃ x : Fin D.P.N → ZMod 2, (Finset.univ.filter fun v => x v = 1).card ≤ i ∧
        pinBits D.b (pin D.ι i x) = y ∧ OutputsSupport s' x) ∧
    (s'.regs 2 = 0 → ¬ ∃ x : Fin D.P.N → ZMod 2, (Finset.univ.filter fun v => x v = 1).card ≤ i ∧
        pinBits D.b (pin D.ι i x) = y)
structure Room2 {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F) :
    Prop where
  W_ge : 8 ≤ E.W
  Ws_le : ∀ s : Fin D.P.ell, D.Ws s + 2 ≤ E.W ∧ 1 ≤ D.Ws s ∧ D.P.d ≤ 2 ^ D.Ws s
  Wp_le : ∀ i ≤ D.P.B, D.Wp i + 2 ≤ E.W ∧ 1 ≤ D.Wp i
  Wcr_le : D.Wcr + 2 ≤ E.W ∧ 1 ≤ D.Wcr ∧ D.P.n ≤ 2 ^ D.Wcr
  tpl_lt : ∀ κ ≤ kapCR D.P.ell D.P.B, (tplAt E.det κ).fuelDec < 2 ^ E.W ∧
    (tplAt E.det κ).fuelUp < 2 ^ E.W ∧
    (tplAt E.det κ).detBase + 2 ^ (tplAt E.det κ).Wc < 2 ^ E.W ∧
    (tplAt E.det κ).permOff + (tplAt E.det κ).permCnt < 2 ^ E.W ∧
    (tplAt E.det κ).coeffOff + (tplAt E.det κ).coeffCnt < 2 ^ E.W ∧
    (tplAt E.det κ).vsize + 2 * (tplAt E.det κ).pw ≤ (tplAt E.det κ).RS ∧
    (tplAt E.det κ).pw ≤ (tplAt E.det κ).vsize ∧
    (tplAt E.det κ).RS ≤ E.det dRSmax
  payload : wordsOf E.W D.Mtot + 2 ≤ E.det dVB ∧ D.Mtot + E.W ≤ 2 ^ E.W
  work : E.det dVB + 4096 ≤ E.det dFree
  pool : E.det dFree + 2 ^ 20 * (D.P.d + 2) * (D.P.ell + D.P.B + 2) *
    (D.P.n + D.P.resid + E.det dRSmax + 2) < 2 ^ E.W
  tplBase : E.det dTpl + 16 * (kapCR D.P.ell D.P.B + 1) < 2 ^ E.W
  pwC_le : ∀ s : Fin D.P.ell, wordsOf (D.Ws s) (D.Ms s) ≤ 2 ^ D.Ws s
  pwR_le : wordsOf D.Wcr D.R ≤ 2 ^ D.Wcr
  pwP_le : ∀ i ≤ D.P.B, wordsOf (D.Wp i) (i * D.P.w) ≤ 2 ^ D.Wp i
  tbl : E.det dMul + 2 ^ (2 * D.P.w) ≤ 2 ^ E.W ∧ E.det dPow + D.P.N * D.P.B ≤ 2 ^ E.W
  inv : E.det dInv + 2 ^ D.P.w ≤ 2 ^ E.W
def Tog2Spec (G : EmuGen) (progs : List Program) (tog2 : St) : Prop :=
  ∃ K : ℕ, ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
    EmuOK G → M2OK progs E D → Room2 E D →
    ∀ (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n),
      WP G progs E tog2 (togStart E y i.val) (fun c m' =>
        c ≤ K * (∑ s : Fin D.P.ell, ((tplAt E.det (kapChild s.val)).fuelUp + 1) +
          (tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) ∧
        ∀ addr < wordsOf E.W D.Mtot, m' addr = packMem E.W (y + D.togDelta i) addr)
noncomputable def dec2Bound {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F)
    (K : ℕ) : ℕ :=
  K * (∑ s : Fin D.P.ell, (D.P.d * ((tplAt E.det (kapChild s.val)).fuelUp + 1) +
          (tplAt E.det (kapChild s.val)).fuelDec + D.P.d + 1) +
        ∑ i ∈ Finset.range (D.P.B + 1),
          D.P.d * ((tplAt E.det (kapPin D.P.ell i)).fuelDec + D.P.ell + D.P.B + 1) +
        D.P.d * D.P.B * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) +
        (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec + D.P.resid + D.P.d * D.P.B + 1)
def Dec2TimeSpec (G : EmuGen) (progs : List Program) (dec2 : St) : Prop :=
  ∃ K : ℕ, ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
    EmuOK G → M2OK progs E D → Room2 E D →
    ∀ y : Fin D.Mtot → ZMod 2,
      WP G progs E dec2 (decStart E y) (fun c _ => c ≤ dec2Bound E D K)
def Dec2CorrectSpec (G : EmuGen) (progs : List Program) (dec2 : St) : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
    EmuOK G → M2OK progs E D → Room2 E D →
    ∀ (x : Finset ℕ) (y : Fin D.Mtot → ZMod 2), x ⊆ Finset.range D.P.n →
      (∀ s : Fin D.P.ell, blockOf y (boOf D.Ms s.val) (D.Ms s) = D.Hs s (D.colVec x s)) →
      blockOf y D.boCR D.R = D.Hcr (vecOf D.P.n x) →
      (∀ s : Fin D.P.ell, ∃ s' : RAMState, HaltsWithin (progs.getD kHdec []) (D.Ecs s)
          ((tplAt E.det (kapChild s.val)).fuelDec : ℝ)
          (decoderStart (D.Ws s)
            (D.Hs s (vecOf D.P.d ((D.P.scheme D.b D.ι).exactChildInput D.lr x ∅ s)))
            (D.hintList x s)) s' ∧
          OutputsSupport s' (vecOf D.P.d ((D.P.scheme D.b D.ι).exactChildInput D.lr x ∅ s))) →
      (∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) D.Ecr
          ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec : ℝ)
          (decoderStart D.Wcr
            (D.Hcr (vecOf D.P.n (symmDiff x ((D.P.scheme D.b D.ι).exactEstimate D.lr x ∅)))) [])
          s' ∧ OutputsSupport s' (vecOf D.P.n (symmDiff x ((D.P.scheme D.b D.ι).exactEstimate D.lr x ∅)))) →
      WP G progs E dec2 (decStart E y) (fun _ m' => OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) (vecOf D.P.n x))
structure M1 where
  n : ℕ
  t : ℕ
  Wcr : ℕ
  R : ℕ
  Hcr : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)
  Ecr : RAMEnv
structure M1OK (progs : List Program) (E : RAMEnv) (D : M1) : Prop where
  mode : E.det dMode = 1
  hn : E.det dN = D.n
  ht : E.det dT = D.t
  hM : E.det dM = D.R
  hTW : E.det dTW = E.W
  hcfg : E.det dCfg = E.det dVB + 128
  tpl : (tplAt E.det 0).Wc = D.Wcr ∧ (tplAt E.det 0).pw = wordsOf D.Wcr D.R ∧
    (tplAt E.det 0).bo = 0 ∧ (tplAt E.det 0).Mb = D.R ∧ (tplAt E.det 0).vsize = 2 ^ D.Wcr + 1 ∧
    TplAgree E D.Ecr (tplAt E.det 0) ∧ D.Ecr.W = D.Wcr
  tog : TogglesWithin (progs.getD kCup []) D.Ecr D.Hcr ((tplAt E.det 0).fuelUp : ℝ)
structure Room1 (E : RAMEnv) (D : M1) : Prop where
  W_ge : 8 ≤ E.W
  Wcr_le : D.Wcr + 2 ≤ E.W ∧ 1 ≤ D.Wcr ∧ D.n ≤ 2 ^ D.Wcr
  tpl_lt : (tplAt E.det 0).fuelDec < 2 ^ E.W ∧ (tplAt E.det 0).fuelUp < 2 ^ E.W ∧
    (tplAt E.det 0).detBase + 2 ^ (tplAt E.det 0).Wc < 2 ^ E.W ∧
    (tplAt E.det 0).permOff + (tplAt E.det 0).permCnt < 2 ^ E.W ∧
    (tplAt E.det 0).coeffOff + (tplAt E.det 0).coeffCnt < 2 ^ E.W ∧
    (tplAt E.det 0).vsize + 2 * (tplAt E.det 0).pw ≤ (tplAt E.det 0).RS ∧
    (tplAt E.det 0).pw ≤ (tplAt E.det 0).vsize
  payload : wordsOf E.W D.R + 2 ≤ E.det dVB ∧ D.R + E.W ≤ 2 ^ E.W
  work : E.det dVB + 4096 ≤ E.det dFree
  pool : E.det dFree + 2 ^ 20 * (D.n + D.t + (tplAt E.det 0).RS + 2) < 2 ^ E.W
  tplBase : E.det dTpl + 16 < 2 ^ E.W
  pw_le : wordsOf D.Wcr D.R ≤ 2 ^ D.Wcr
structure M0OK (E : RAMEnv) (n : ℕ) : Prop where
  mode : E.det dMode = 0
  hn : E.det dN = n
  hM : E.det dM = n
  hTW : E.det dTW = E.W
  hcfg : E.det dCfg = E.det dVB + 128
  W_ge : 8 ≤ E.W
  payload : wordsOf E.W n + 2 ≤ E.det dVB ∧ n < 2 ^ E.W
  work : E.det dVB + 4096 ≤ E.det dFree
  pool : E.det dFree + 2 ^ 20 * (n + 2) < 2 ^ E.W
def Tog1Spec (G : EmuGen) (progs : List Program) (tog1 : St) : Prop :=
  ∃ K : ℕ, ∀ (E : RAMEnv) (D : M1), EmuOK G → M1OK progs E D → Room1 E D →
    ∀ (y : Fin D.R → ZMod 2) (i : Fin D.n),
      WP G progs E tog1 (togStart E y i.val) (fun c m' => c ≤ K * ((tplAt E.det 0).fuelUp + 1) ∧
        ∀ addr < wordsOf E.W D.R, m' addr = packMem E.W (y + D.Hcr (Pi.single i 1)) addr)
def Tog0Spec (G : EmuGen) (progs : List Program) (tog0 : St) : Prop :=
  ∃ K : ℕ, ∀ (E : RAMEnv) (n : ℕ), M0OK E n →
    ∀ (y : Fin n → ZMod 2) (i : Fin n),
      WP G progs E tog0 (togStart E y i.val) (fun c m' => c ≤ K ∧
        ∀ addr < wordsOf E.W n, m' addr = packMem E.W (y + Pi.single i 1) addr)
def Dec1TimeSpec (G : EmuGen) (progs : List Program) (dec1 : St) : Prop :=
  ∃ K : ℕ, ∀ (E : RAMEnv) (D : M1), EmuOK G → M1OK progs E D → Room1 E D →
    ∀ y : Fin D.R → ZMod 2,
      WP G progs E dec1 (decStart E y) (fun c _ => c ≤ K * ((tplAt E.det 0).fuelDec + D.t + 1))
def Dec1CorrectSpec (G : EmuGen) (progs : List Program) (dec1 : St) : Prop :=
  ∀ (E : RAMEnv) (D : M1), EmuOK G → M1OK progs E D → Room1 E D →
    ∀ (x : Fin D.n → ZMod 2), (Finset.univ.filter fun i => x i = 1).card ≤ D.t →
      (∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) D.Ecr ((tplAt E.det 0).fuelDec : ℝ)
          (decoderStart D.Wcr (D.Hcr x) []) s' ∧ OutputsSupport s' x) →
      WP G progs E dec1 (decStart E (D.Hcr x))
        (fun _ m' => OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) x)
def Dec0Spec (G : EmuGen) (progs : List Program) (dec0 : St) : Prop :=
  ∃ K : ℕ, ∀ (E : RAMEnv) (n : ℕ), M0OK E n → ∀ y : Fin n → ZMod 2,
    WP G progs E dec0 (decStart E y) (fun c m' => c ≤ K * (n + 1) ∧
      OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) y)
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev GF (w : ℕ) : Type := GaloisField 2 w
noncomputable instance (w : ℕ) : Fintype (GF w) := Fintype.ofFinite _
noncomputable instance (w : ℕ) : DecidableEq (GF w) := Classical.decEq _
theorem GF_card {w : ℕ} (hw : w ≠ 0) : Fintype.card (GF w) = 2 ^ w := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 w hw
noncomputable def gfBasis (w : ℕ) (hw : w ≠ 0) : Module.Basis (Fin w) (ZMod 2) (GF w) :=
  (Module.finBasis (ZMod 2) (GF w)).reindex (finCongr (GaloisField.finrank 2 hw))
theorem bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
    (∑ k' ∈ range w, f k' * 2 ^ k') / 2 ^ k % 2 = f k := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · have e : f w * 2 ^ w = 2 ^ k * (f w * 2 ^ (w - k)) := by
        rw [show w = k + (w - k) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mod, ih hk]
      have : f w * 2 ^ (w - k) % 2 = 0 := by
        rw [Nat.mul_mod, show 2 ^ (w - k) % 2 = 0 from by
          rw [Nat.two_pow_mod_two_eq_zero]; omega]; simp
      rw [this, Nat.add_zero]
      have := hf k; omega
    · subst hk
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem mod_two_pow_eq_bits (a w : ℕ) : ∑ k ∈ range w, a / 2 ^ k % 2 * 2 ^ k = a % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring
theorem zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  have := ZMod.val_lt u; omega
theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide
section Enc
variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
noncomputable def enc (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : ℕ :=
  ∑ k : Fin w, (b.repr z k).val * 2 ^ (k : ℕ)
noncomputable def dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) : F :=
  b.equivFun.symm (fun k => ((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2))
noncomputable def coordN (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) : ℕ :=
  if h : k < w then (b.repr z ⟨k, h⟩).val else 0
theorem coordN_le (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) : coordN b z k ≤ 1 := by
  unfold coordN; split_ifs
  · exact zmod2_val_le _
  · exact Nat.zero_le _
theorem enc_eq_range (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) :
    enc b z = ∑ k ∈ range w, coordN b z k * 2 ^ k := by
  unfold enc
  rw [← Fin.sum_univ_eq_sum_range (fun k => coordN b z k * 2 ^ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coordN, k.isLt]
theorem enc_lt (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : enc b z < 2 ^ w := by
  rw [enc_eq_range]; exact bits_sum_lt _ (coordN_le b z) w
theorem enc_bit (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : Fin w) :
    enc b z / 2 ^ (k : ℕ) % 2 = (b.repr z k).val := by
  rw [enc_eq_range, bits_sum_bit _ (coordN_le b z) w k k.isLt]; simp [coordN, k.isLt]
theorem enc_bit_ge (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) (hk : w ≤ k) :
    enc b z / 2 ^ k % 2 = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (enc_lt b z) (Nat.pow_le_pow_right (by norm_num) hk))]
theorem repr_dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) (k : Fin w) :
    b.repr (dec b a) k = ((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2) := by
  unfold dec
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
theorem enc_dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) (ha : a < 2 ^ w) :
    enc b (dec b a) = a := by
  unfold enc
  simp_rw [repr_dec]
  have h2 : ∀ k : Fin w, (((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2)).val = a / 2 ^ (k : ℕ) % 2 := by
    intro k; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun k => a / 2 ^ k % 2 * 2 ^ k), mod_two_pow_eq_bits,
    Nat.mod_eq_of_lt ha]
theorem dec_enc (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : dec b (enc b z) = z := by
  apply b.repr.injective; ext k
  rw [repr_dec, enc_bit]; exact ZMod.natCast_zmod_val _
theorem enc_injective (b : Module.Basis (Fin w) (ZMod 2) F) : Function.Injective (enc b) :=
  Function.LeftInverse.injective (dec_enc b)
theorem enc_zero (b : Module.Basis (Fin w) (ZMod 2) F) : enc b 0 = 0 := by
  simp [enc]
theorem enc_eq_zero_iff (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : enc b z = 0 ↔ z = 0 := by
  constructor
  · intro h; exact enc_injective b (h.trans (enc_zero b).symm)
  · rintro rfl; exact enc_zero b
theorem zmod2_add_val (u v : ZMod 2) : (u + v).val = (u.val + v.val) % 2 := by
  fin_cases u <;> fin_cases v <;> rfl
theorem enc_add (b : Module.Basis (Fin w) (ZMod 2) F) (x y : F) :
    enc b (x + y) = enc b x ^^^ enc b y := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < w
  · have e1 := enc_bit b (x + y) ⟨k, hk⟩
    have e2 := enc_bit b x ⟨k, hk⟩
    have e3 := enc_bit b y ⟨k, hk⟩
    simp only at e1 e2 e3
    rw [e1, e2, e3, map_add, Finsupp.add_apply, zmod2_add_val]
    have := zmod2_val_le (b.repr x ⟨k, hk⟩); have := zmod2_val_le (b.repr y ⟨k, hk⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (zmod2_val_le (b.repr x ⟨k, hk⟩)) with h | h <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (zmod2_val_le (b.repr y ⟨k, hk⟩)) with h' | h' <;>
      simp [h, h']
  · push Not at hk
    rw [enc_bit_ge b _ k hk, enc_bit_ge b _ k hk, enc_bit_ge b _ k hk]; decide
end Enc
section Addr
variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
noncomputable def iota (b : Module.Basis (Fin w) (ZMod 2) F) (v : ℕ) : F := dec b (v + 1)
theorem enc_iota (b : Module.Basis (Fin w) (ZMod 2) F) (v : ℕ) (hv : v + 1 < 2 ^ w) :
    enc b (iota b v) = v + 1 := enc_dec b _ hv
theorem iota_ne_zero (b : Module.Basis (Fin w) (ZMod 2) F) (N : ℕ) (hN : N + 1 ≤ 2 ^ w) :
    ∀ v < N, iota b v ≠ 0 := by
  intro v hv h
  have := enc_iota b v (by omega)
  rw [h, enc_zero] at this; omega
theorem iota_injOn (b : Module.Basis (Fin w) (ZMod 2) F) (N : ℕ) (hN : N + 1 ≤ 2 ^ w) :
    Set.InjOn (iota b) (Set.Iio N) := by
  intro u hu v hv h
  simp only [Set.mem_Iio] at hu hv
  have h1 := enc_iota b u (by omega)
  have h2 := enc_iota b v (by omega)
  rw [h] at h1; omega
end Addr
theorem _root_.LinearSetReconciliation327.Main.TopParams.N_succ_le_two_pow_w (P : TopParams) : P.N + 1 ≤ 2 ^ P.w := by
  have hpos : (0 : ℝ) < (P.N : ℝ) + 1 := by positivity
  have h1 : lg ((P.N : ℝ) + 1) ≤ (P.w : ℝ) := Nat.le_ceil _
  have h2 : (P.N : ℝ) + 1 ≤ (2 : ℝ) ^ (P.w : ℝ) := by
    unfold lg at h1
    rwa [Real.logb_le_iff_le_rpow (by norm_num) hpos] at h1
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h2
theorem _root_.LinearSetReconciliation327.Main.TopParams.isAddress_iota (P : TopParams) {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (b : Module.Basis (Fin P.w) (ZMod 2) F) : P.IsAddress (iota b) :=
  ⟨iota_ne_zero b P.N P.N_succ_le_two_pow_w, iota_injOn b P.N P.N_succ_le_two_pow_w⟩
section Units
variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
open Classical in
noncomputable def unitOf (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) : Fˣ :=
  if h : dec b (c + 1) = 0 then 1 else Units.mk0 _ h
theorem unitOf_val (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) (hc : c + 1 < 2 ^ w) :
    (unitOf b c : F) = dec b (c + 1) := by
  have hne : dec b (c + 1) ≠ 0 := by
    intro h; have := enc_dec b (c + 1) hc; rw [h, enc_zero] at this; omega
  simp [unitOf, hne]
theorem enc_unitOf (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) (hc : c < 2 ^ w - 1) :
    enc b (unitOf b c : F) = c + 1 := by
  have hc' : c + 1 < 2 ^ w := by have := Nat.one_le_two_pow (n := w); omega
  rw [unitOf_val b c hc', enc_dec b _ hc']
theorem unitOf_injective (b : Module.Basis (Fin w) (ZMod 2) F) :
    Function.Injective (fun c : Fin (2 ^ w - 1) => unitOf b c.val) := by
  intro c c' h
  have h' := congrArg (fun u : Fˣ => enc b (u : F)) h
  simp only at h'
  rw [enc_unitOf b _ c.isLt, enc_unitOf b _ c'.isLt] at h'
  exact Fin.ext (by omega)
noncomputable def unitEquiv [Fintype F] (b : Module.Basis (Fin w) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ w) : Fin (2 ^ w - 1) ≃ Fˣ := by
  classical
  exact Equiv.ofBijective (fun c => unitOf b c.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨unitOf_injective b, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩)
theorem unitEquiv_apply [Fintype F] (b : Module.Basis (Fin w) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ w) (c : Fin (2 ^ w - 1)) :
    unitEquiv b hcard c = unitOf b c.val := rfl
end Units
theorem _root_.LinearSetReconciliation327.Main.TopParams.repr_wordOf (P : TopParams) {F : Type} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (z : List (ZMod 2)) (a : ℕ) (k : Fin P.w) :
    b.repr (P.wordOf b z a) k = z.getD (a * P.w + k.val) 0 := by
  unfold TopParams.wordOf; rw [b.repr_sum_self]
theorem _root_.LinearSetReconciliation327.Main.TopParams.enc_wordOf (P : TopParams) {F : Type} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (z : List (ZMod 2)) (a : ℕ) :
    enc b (P.wordOf b z a) = ∑ k : Fin P.w, (z.getD (a * P.w + k.val) 0).val * 2 ^ (k : ℕ) := by
  unfold enc; simp_rw [P.repr_wordOf]
theorem rowLen_le_N (P : TopParams) (hd : 1 ≤ P.d) (j : ℕ) : rowLen P.n P.d j ≤ P.N := by
  unfold rowLen TopParams.N
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  calc ((range P.n).filter fun p => p % P.d = j).card
      ≤ (range ⌈(P.n : ℝ) / P.d⌉₊).card := by
        apply card_le_card_of_injOn (fun p => p / P.d)
        · intro p hp
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hp ⊢
          apply Nat.lt_ceil.mpr
          rw [lt_div_iff₀ hdpos]
          have : p / P.d * P.d < P.n := lt_of_le_of_lt (Nat.div_mul_le_self p P.d) hp.1
          exact_mod_cast this
        · intro p hp q hq h
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hp hq h
          rw [← Nat.div_add_mod p P.d, ← Nat.div_add_mod q P.d, h, hp.2, hq.2]
    _ = _ := card_range _
section Cand
variable {F : Type} [Field F] [Algebra (ZMod 2) F]
def suppN {N : ℕ} (x : Fin N → ZMod 2) : Finset ℕ :=
  (univ.filter fun v => x v = 1).image Fin.val
def indN (N : ℕ) (S : Finset ℕ) : Fin N → ZMod 2 := fun v => if v.val ∈ S then 1 else 0
theorem mem_suppN {N : ℕ} (x : Fin N → ZMod 2) (v : Fin N) : v.val ∈ suppN x ↔ x v = 1 := by
  unfold suppN; simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, he⟩; rwa [Fin.ext he] at hu
  · intro h; exact ⟨v, h, rfl⟩
theorem suppN_subset {N : ℕ} (x : Fin N → ZMod 2) : suppN x ⊆ range N := by
  intro v hv; unfold suppN at hv; simp only [mem_image] at hv
  obtain ⟨u, _, rfl⟩ := hv; exact mem_range.mpr u.isLt
theorem card_suppN {N : ℕ} (x : Fin N → ZMod 2) :
    (suppN x).card = (univ.filter fun v => x v = 1).card :=
  card_image_of_injective _ Fin.val_injective
theorem suppN_indN {N : ℕ} (S : Finset ℕ) (hS : S ⊆ range N) : suppN (indN N S) = S := by
  ext v; unfold suppN indN; simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; by_contra h; simp [h] at hu
  · intro hv; exact ⟨⟨v, mem_range.mp (hS hv)⟩, by simp [hv], rfl⟩
theorem suppN_injective {N : ℕ} : Function.Injective (suppN (N := N)) := by
  intro x x' h; funext v
  have h1 := mem_suppN x v; have h2 := mem_suppN x' v; rw [h] at h1
  rcases zmod2_cases (x v) with hx | hx <;> rcases zmod2_cases (x' v) with hx' | hx' <;>
    simp_all
theorem pinPower_eq_power {N : ℕ} (ι : ℕ → F) (a : ℕ) (x : Fin N → ZMod 2) :
    pinPower ι a x = TopParams.power ι a (suppN x) := by
  unfold pinPower TopParams.power suppN
  rw [sum_image (fun u _ v _ h => Fin.ext h), sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rcases zmod2_cases (x v) with h | h <;> simp [h]
theorem pinBits_injective {w t : ℕ} (b : Module.Basis (Fin w) (ZMod 2) F) (s s' : Fin t → F)
    (h : pinBits b s = pinBits b s') : s = s' := by
  funext j; apply b.repr.injective; ext k
  have := congrFun h (finProdFinEquiv (j, k))
  simpa [pinBits] using this
variable [Fintype F]
omit [Fintype F] in
theorem power_unique (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (hι : P.IsAddress ι) (i : ℕ) (hi : i ≤ P.N) (S S' : Finset ℕ) (hS : S ⊆ range P.N)
    (hS' : S' ⊆ range P.N) (hc : S.card ≤ i) (hc' : S'.card ≤ i)
    (h : ∀ a < i, TopParams.power ι (2 * a + 1) S = TopParams.power ι (2 * a + 1) S') :
    S = S' := by
  by_cases hN : P.N = 0
  · rw [hN, range_zero, subset_empty] at hS hS'; rw [hS, hS']
  obtain ⟨_, _, _, _, _, _, hP⟩ := proposition_2_1
  have hinj := (hP P.N i (by omega) hi F P.w rfl b ι hι.1 hι.2).2.2.2.1
  have key := hinj (indN P.N S) (indN P.N S')
    (by rw [← card_suppN, suppN_indN S hS]; exact hc)
    (by rw [← card_suppN, suppN_indN S' hS']; exact hc')
    (by
      funext t; unfold pin
      rw [pinPower_eq_power, pinPower_eq_power, suppN_indN S hS, suppN_indN S' hS']
      exact h t t.isLt)
  have := congrArg suppN key
  rwa [suppN_indN S hS, suppN_indN S' hS'] at this
def CandPred (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range (rowLen P.n P.d j) ∧ S.card ≤ i ∧ ∀ a : Fin P.B, a.val < i →
    TopParams.power ι (2 * a.val + 1) S = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val
theorem head?_toList_eq_some_iff {β : Type} (T : Finset β) (hT : ∀ x ∈ T, ∀ y ∈ T, x = y)
    (S : β) : T.toList.head? = some S ↔ S ∈ T := by
  constructor
  · intro h
    exact mem_toList.mp (List.mem_of_mem_head? (Option.mem_def.mpr h))
  · intro h
    have : T = {S} := eq_singleton_iff_unique_mem.mpr ⟨h, fun x hx => hT x hx S h⟩
    rw [this, toList_singleton]; rfl
theorem candPred_unique (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (S S' : Finset ℕ) (h1 : CandPred P b ι j α z i S)
    (h2 : CandPred P b ι j α z i S') : S = S' := by
  have hBN : P.B ≤ P.N := min_le_left _ _
  have hsub : range (rowLen P.n P.d j) ⊆ range P.N := range_subset_range.mpr (rowLen_le_N P hd j)
  refine power_unique P b ι hι i (hi.trans hBN) S S' (h1.1.trans hsub) (h2.1.trans hsub) h1.2.1
    h2.2.1 fun a ha => ?_
  have e1 := h1.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha
  have e2 := h2.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha
  exact e1.trans e2.symm
theorem cand_eq_some_iff (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (S : Finset ℕ) :
    P.cand b ι j α z i = some S ↔ CandPred P b ι j α z i S := by
  unfold TopParams.cand
  rw [head?_toList_eq_some_iff]
  · simp only [mem_filter, mem_powerset]; rfl
  · intro x hx y hy
    simp only [mem_filter, mem_powerset] at hx hy
    exact candPred_unique P hd b ι hι j α z i hi x y ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
theorem cand_eq_none_iff (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) :
    P.cand b ι j α z i = none ↔ ¬ ∃ S, CandPred P b ι j α z i S := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, cand_eq_some_iff P hd b ι hι j α z i hi, not_exists]
noncomputable def candSyn (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (hi : i ≤ P.B) : Fin i → F :=
  fun a => ((α ⟨a.val, lt_of_lt_of_le a.isLt hi⟩)⁻¹ : Fˣ) * P.wordOf b z a.val
theorem cand_of_decode (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (x : Fin P.N → ZMod 2) (hx : (univ.filter fun v => x v = 1).card ≤ i)
    (hsyn : pinBits b (pin ι i x) = pinBits b (candSyn P b α z i hi)) :
    P.cand b ι j α z i =
      if suppN x ⊆ range (rowLen P.n P.d j) then some (suppN x) else none := by
  have hpin := pinBits_injective b _ _ hsyn
  have hpow : ∀ a : Fin P.B, a.val < i →
      TopParams.power ι (2 * a.val + 1) (suppN x) = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val := by
    intro a ha
    have := congrFun hpin ⟨a.val, ha⟩
    unfold pin candSyn at this
    rw [pinPower_eq_power] at this
    exact this
  have hcx : (suppN x).card ≤ i := by rw [card_suppN]; exact hx
  split_ifs with hsub
  · exact (cand_eq_some_iff P hd b ι hι j α z i hi _).mpr ⟨hsub, hcx, hpow⟩
  · rw [cand_eq_none_iff P hd b ι hι j α z i hi]
    rintro ⟨S, hS⟩
    apply hsub
    have := candPred_unique P hd b ι hι j α z i hi S (suppN x) hS ⟨?_, hcx, hpow⟩
    · rw [← this]; exact hS.1
    · 
      have hBN : P.B ≤ P.N := min_le_left _ _
      have hsubN : range (rowLen P.n P.d j) ⊆ range P.N :=
        range_subset_range.mpr (rowLen_le_N P hd j)
      have heq := power_unique P b ι hι i (hi.trans hBN) S (suppN x) (hS.1.trans hsubN)
        (suppN_subset x) hS.2.1 hcx fun a ha => by
          rw [hS.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha, hpow ⟨a, lt_of_lt_of_le ha hi⟩ ha]
      rw [← heq]; exact hS.1
theorem cand_none_of_no_decode (P : TopParams) (hd : 1 ≤ P.d)
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (hi : i ≤ P.B)
    (h : ¬ ∃ x : Fin P.N → ZMod 2, (univ.filter fun v => x v = 1).card ≤ i ∧
      pinBits b (pin ι i x) = pinBits b (candSyn P b α z i hi)) :
    P.cand b ι j α z i = none := by
  rw [cand_eq_none_iff P hd b ι hι j α z i hi]
  rintro ⟨S, hS, hc, hp⟩
  have hSN : S ⊆ range P.N := hS.trans (range_subset_range.mpr (rowLen_le_N P hd j))
  apply h
  refine ⟨indN P.N S, by rw [← card_suppN, suppN_indN S hSN]; exact hc, ?_⟩
  congr 1; funext a; unfold pin candSyn
  rw [pinPower_eq_power, suppN_indN S hSN]
  exact hp ⟨a.val, lt_of_lt_of_le a.isLt hi⟩ a.isLt
end Cand
example (P : TopParams) (hw : P.w ≠ 0) : P.IsAddress (iota (gfBasis P.w hw)) :=
  P.isAddress_iota _
end LinearSetReconciliation327.Main.Z
end

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def CodeAt (P : Program) (a : ℕ) (l : List Instr) : Prop := ∀ i < l.length, P[a + i]? = l[i]?
theorem CodeAt.left {P : Program} {a : ℕ} {l1 l2 : List Instr} (h : CodeAt P a (l1 ++ l2)) :
    CodeAt P a l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
theorem CodeAt.right {P : Program} {a : ℕ} {l1 l2 : List Instr} (h : CodeAt P a (l1 ++ l2)) :
    CodeAt P (a + l1.length) l2 := by
  intro i hi
  have := h (l1.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp
theorem CodeAt.single {P : Program} {a : ℕ} {x : Instr} (h : CodeAt P a [x]) : P[a]? = some x := by
  have := h 0 (by simp)
  simpa using this
theorem R_val {r : ℕ} (h : r < 16) : (R r).val = r := by
  simp [R, Nat.mod_eq_of_lt h]
theorem it_add {α : Type} (f : α → α) (a b : ℕ) (x : α) : f^[a] (f^[b] x) = f^[a + b] x :=
  (Function.iterate_add_apply f a b x).symm
theorem Ex.compile_length (e : Ex) (r : ℕ) : (e.compile r).length = e.size := by
  induction e generalizing r <;> simp [Ex.compile, Ex.size, *] <;> omega
theorem Ex.depth_pos (e : Ex) : 1 ≤ e.depth := by
  induction e <;> simp [Ex.depth] <;> omega
def ExSpec (P : Program) (E : RAMEnv) (e : Ex) : Prop :=
  ∀ (r : ℕ) (st : RAMState), r + e.depth ≤ 16 → CodeAt P st.pc (e.compile r) →
    ((step P E)^[e.size] st).pc = st.pc + e.size ∧
    ((step P E)^[e.size] st).mem = st.mem ∧
    ((step P E)^[e.size] st).regs (R r) = e.eval E st.mem ∧
    (∀ i : Fin 16, i.val < r → ((step P E)^[e.size] st).regs i = st.regs i)
theorem bin_spec (P : Program) (E : RAMEnv) (a b : Ex) (r : ℕ) (st : RAMState) (ins : Instr)
    (f : ℕ → ℕ → ℕ) (hd : r + max a.depth (b.depth + 1) ≤ 16)
    (hc : CodeAt P st.pc (a.compile r ++ b.compile (r + 1) ++ [ins]))
    (hins : ∀ s : RAMState, P[s.pc]? = some ins → step P E s =
      { s with pc := s.pc + 1,
               regs := Function.update s.regs (R r) (f (s.regs (R r)) (s.regs (R (r + 1))) % 2 ^ E.W) })
    (iha : ExSpec P E a) (ihb : ExSpec P E b) :
    ((step P E)^[a.size + b.size + 1] st).pc = st.pc + (a.size + b.size + 1) ∧
    ((step P E)^[a.size + b.size + 1] st).mem = st.mem ∧
    ((step P E)^[a.size + b.size + 1] st).regs (R r) = f (a.eval E st.mem) (b.eval E st.mem) % 2 ^ E.W ∧
    (∀ i : Fin 16, i.val < r → ((step P E)^[a.size + b.size + 1] st).regs i = st.regs i) := by
  have hr : r < 16 := by have := Ex.depth_pos a; omega
  obtain ⟨h1p, h1m, h1r, h1o⟩ := iha r st (by omega) hc.left.left
  set s1 := (step P E)^[a.size] st with hs1
  have hcb := hc.left.right
  rw [Ex.compile_length, ← h1p] at hcb
  obtain ⟨h2p, h2m, h2r, h2o⟩ := ihb (r + 1) s1 (by omega) hcb
  set s2 := (step P E)^[b.size] s1 with hs2
  have hci := hc.right
  simp only [List.length_append, Ex.compile_length] at hci
  have hpc : s2.pc = st.pc + (a.size + b.size) := by rw [h2p, h1p]; omega
  rw [← hpc] at hci
  have hst := hins s2 hci.single
  have heq : (step P E)^[a.size + b.size + 1] st = step P E s2 := by
    rw [show a.size + b.size + 1 = 1 + (b.size + a.size) by omega, ← it_add, ← it_add]
    rfl
  rw [heq, hst]
  have hrr : s2.regs (R r) = a.eval E st.mem := by
    rw [h2o (R r) (by rw [R_val hr]; omega), h1r]
  have hr1 : s2.regs (R (r + 1)) = b.eval E st.mem := by rw [h2r, h1m]
  refine ⟨by simp [hpc]; omega, by simp [h2m, h1m], ?_, ?_⟩
  · simp [hrr, hr1]
  · intro i hi
    have hne : i ≠ R r := by
      intro h; rw [h, R_val hr] at hi; omega
    simp only [Function.update_of_ne hne]
    rw [h2o i (by omega), h1o i hi]
theorem un_spec (P : Program) (E : RAMEnv) (a : Ex) (r : ℕ) (st : RAMState) (ins : Instr)
    (g : (ℕ → ℕ) → ℕ → ℕ) (hd : r + a.depth ≤ 16)
    (hc : CodeAt P st.pc (a.compile r ++ [ins]))
    (hins : ∀ s : RAMState, P[s.pc]? = some ins → step P E s =
      { s with pc := s.pc + 1,
               regs := Function.update s.regs (R r) (g s.mem (s.regs (R r)) % 2 ^ E.W) })
    (iha : ExSpec P E a) :
    ((step P E)^[a.size + 1] st).pc = st.pc + (a.size + 1) ∧
    ((step P E)^[a.size + 1] st).mem = st.mem ∧
    ((step P E)^[a.size + 1] st).regs (R r) = g st.mem (a.eval E st.mem) % 2 ^ E.W ∧
    (∀ i : Fin 16, i.val < r → ((step P E)^[a.size + 1] st).regs i = st.regs i) := by
  have hr : r < 16 := by have := Ex.depth_pos a; omega
  obtain ⟨h1p, h1m, h1r, h1o⟩ := iha r st (by omega) hc.left
  set s1 := (step P E)^[a.size] st with hs1
  have hci := hc.right
  rw [Ex.compile_length, ← h1p] at hci
  have hst := hins s1 hci.single
  have heq : (step P E)^[a.size + 1] st = step P E s1 := by
    rw [show a.size + 1 = 1 + a.size by omega, ← it_add]
    rfl
  rw [heq, hst]
  refine ⟨by simp [h1p]; omega, by simp [h1m], ?_, ?_⟩
  · simp [h1r, h1m]
  · intro i hi
    have hne : i ≠ R r := by
      intro h; rw [h, R_val hr] at hi; omega
    simp only [Function.update_of_ne hne]
    rw [h1o i hi]
theorem Ex.compile_spec (P : Program) (E : RAMEnv) (e : Ex) : ExSpec P E e := by
  induction e with
  | c v =>
    intro r st hd hc
    have hr : r < 16 := by simp [Ex.depth] at hd; omega
    have hst : step P E st = ⟨st.pc + 1, Function.update st.regs (R r) (v % 2 ^ E.W), st.mem⟩ := by
      have h1 : P[st.pc]? = some (.imm (R r) v) := hc.single
      simp [step, h1]
    simp only [Ex.size, Function.iterate_one]
    rw [hst]
    refine ⟨rfl, rfl, by simp [Ex.eval], ?_⟩
    intro i hi
    have hne : i ≠ R r := by
      intro h; rw [h, R_val hr] at hi; omega
    simp [Function.update_of_ne hne]
  | m a iha =>
    intro r st hd hc
    exact un_spec P E a r st _ (fun mem x => mem x) hd hc (by intro s hs; simp [step, hs]) iha
  | det a iha =>
    intro r st hd hc
    exact un_spec P E a r st _ (fun _ x => E.det x) hd hc (by intro s hs; simp [step, hs]) iha
  | add a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x + y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | sub a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x + 2 ^ E.W - y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | mul a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x * y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | div a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x / y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | mod a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x % y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | band a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x &&& y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | bor a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x ||| y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | bxor a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x ^^^ y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | shl a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x * 2 ^ y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | shr a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => x / 2 ^ y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | lt a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => if x < y then 1 else 0) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | perm a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => E.perm x y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | pinv a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => E.permInv x y) hd hc (by intro s hs; simp [step, hs]) iha ihb
  | coeff a b iha ihb =>
    intro r st hd hc
    exact bin_spec P E a b r st _ (fun x y => E.coeff x y) hd hc (by intro s hs; simp [step, hs]) iha ihb
theorem St.compile_length {G : EmuGen} {progs : List Program} (hG : LenOK G) (s : St) (base : ℕ) :
    (s.compile G progs base).length = s.len G progs := by
  induction s generalizing base with
  | emu k cfg => exact hG _ _ _
  | skip => rfl
  | store a v => simp [St.compile, St.len, Ex.compile_length]; omega
  | seq s t ihs iht => simp [St.compile, St.len, ihs, iht]
  | ite c s t ihs iht => simp [St.compile, St.len, ihs, iht, Ex.compile_length]; omega
  | loop c s ihs => simp [St.compile, St.len, ihs, Ex.compile_length]; omega
theorem codeAt_of_place {G : EmuGen} {progs : List Program} (hG : LenOK G) {s : St} {base : ℕ}
    {P : Program} (h : ∀ i < s.len G progs, P[base + i]? = (s.compile G progs base)[i]?) :
    CodeAt P base (s.compile G progs base) := by
  intro i hi; rw [St.compile_length hG] at hi; exact h i hi
theorem place_of_codeAt {G : EmuGen} {progs : List Program} (hG : LenOK G) {s : St} {base : ℕ}
    {P : Program} (h : CodeAt P base (s.compile G progs base)) :
    ∀ i < s.len G progs, P[base + i]? = (s.compile G progs base)[i]? := by
  intro i hi; rw [← St.compile_length hG s base] at hi; exact h i hi
theorem step_jz {P : Program} {E : RAMEnv} {s : RAMState} {c : Fin 16} {t : ℕ}
    (h : P[s.pc]? = some (.jz c t)) :
    step P E s = ⟨if s.regs c = 0 then t else s.pc + 1, s.regs, s.mem⟩ := by
  simp [step, h]
theorem step_jmp {P : Program} {E : RAMEnv} {s : RAMState} {t : ℕ}
    (h : P[s.pc]? = some (.jmp t)) : step P E s = ⟨t, s.regs, s.mem⟩ := by
  simp [step, h]
theorem step_store {P : Program} {E : RAMEnv} {s : RAMState} {a v : Fin 16}
    (h : P[s.pc]? = some (.store a v)) :
    step P E s = ⟨s.pc + 1, s.regs, Function.update s.mem (s.regs a) (s.regs v)⟩ := by
  simp [step, h]
theorem cond_run (P : Program) (E : RAMEnv) (c : Ex) (st : RAMState) (hc : c.depth ≤ 16)
    (hcode : CodeAt P st.pc (c.compile 0)) :
    ((step P E)^[c.size] st).pc = st.pc + c.size ∧
    ((step P E)^[c.size] st).mem = st.mem ∧
    ((step P E)^[c.size] st).regs (R 0) = c.eval E st.mem := by
  obtain ⟨h1, h2, h3, -⟩ := Ex.compile_spec P E c 0 st (by omega) hcode
  exact ⟨h1, h2, h3⟩
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_skip {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop} (h : Q 0 m) : WP G progs E .skip m Q := by
  intro P base st _ hpc hm
  exact ⟨0, by simp [hpc, St.len], by simpa [hm] using h⟩
theorem reach_comp {P : Program} {E : RAMEnv} {s0 s1 s2 : RAMState} {k1 k2 : ℕ}
    (h1 : (step P E)^[k1] s0 = s1) (h2 : (step P E)^[k2] s1 = s2) :
    (step P E)^[k1 + k2] s0 = s2 := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]
theorem reach_one {P : Program} {E : RAMEnv} {s0 s1 : RAMState} {k1 : ℕ}
    (h1 : (step P E)^[k1] s0 = s1) : (step P E)^[k1 + 1] s0 = step P E s1 :=
  reach_comp h1 (Function.iterate_one _ ▸ rfl)
theorem wp_store {a v : Ex} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop}
    (ha : a.depth ≤ 16) (hv : v.depth ≤ 15)
    (h : Q (a.size + v.size + 1) (Function.update m (a.eval E m) (v.eval E m))) :
    WP G progs E (.store a v) m Q := by
  intro P base st hplace hpc hm
  subst hpc
  have hcode : CodeAt P st.pc (a.compile 0 ++ v.compile 1 ++ [.store (R 0) (R 1)]) := by
    intro i hi
    have hi' : i < (St.store a v).len G progs := by
      simp [Ex.compile_length] at hi; simp [St.len]; omega
    exact hplace i hi'
  obtain ⟨h1p, h1m, h1r, -⟩ := Ex.compile_spec P E a 0 st (by omega) hcode.left.left
  obtain ⟨s1, hs1⟩ : ∃ s1, (step P E)^[a.size] st = s1 := ⟨_, rfl⟩
  rw [hs1] at h1p h1m h1r
  have hcb := hcode.left.right
  rw [Ex.compile_length, ← h1p] at hcb
  obtain ⟨h2p, h2m, h2r, h2o⟩ := Ex.compile_spec P E v 1 s1 (by omega) hcb
  obtain ⟨s2, hs2⟩ : ∃ s2, (step P E)^[v.size] s1 = s2 := ⟨_, rfl⟩
  rw [hs2] at h2p h2m h2r h2o
  have hci := hcode.right
  simp only [List.length_append, Ex.compile_length] at hci
  have hpc2 : s2.pc = st.pc + (a.size + v.size) := by rw [h2p, h1p]; omega
  rw [← hpc2] at hci
  have hst := step_store (E := E) hci.single
  have heq := reach_one (reach_comp hs1 hs2)
  have hr0 : s2.regs (R 0) = a.eval E m := by
    rw [h2o (R 0) (by simp [R]), h1r, hm]
  have hr1 : s2.regs (R 1) = v.eval E m := by rw [h2r, h1m, hm]
  refine ⟨a.size + v.size + 1, ?_, ?_⟩
  · rw [heq, hst]; simp [hpc2, St.len]; omega
  · rw [heq, hst]
    simp only [hr0, hr1, h2m, h1m, hm]
    exact h
theorem wp_seq {s t : St} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop}
    (h : WP G progs E s m (fun c1 m1 => WP G progs E t m1 (fun c2 m2 => Q (c1 + c2) m2)))
    (hG : LenOK G := by assumption) :
    WP G progs E (.seq s t) m Q := by
  intro P base st hplace hpc hm
  have hcode : CodeAt P base (s.compile G progs base ++ t.compile G progs (base + s.len G progs)) :=
    codeAt_of_place (s := .seq s t) hG hplace
  obtain ⟨k1, hk1p, hk1⟩ := h P base st (place_of_codeAt hG hcode.left) hpc hm
  have hct := hcode.right
  rw [St.compile_length hG] at hct
  obtain ⟨k2, hk2p, hk2⟩ := hk1 P (base + s.len G progs) ((step P E)^[k1] st)
    (place_of_codeAt hG hct) hk1p rfl
  have heq := reach_comp (P := P) (E := E) (s0 := st) (k1 := k1) (k2 := k2) rfl rfl
  refine ⟨k1 + k2, ?_, ?_⟩
  · rw [heq, hk2p]; simp [St.len]; omega
  · rw [heq]; exact hk2
theorem wp_ite {c : Ex} {s t : St} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop} (hc : c.depth ≤ 16)
    (h1 : c.eval E m ≠ 0 → WP G progs E s m (fun c1 m1 => Q (c.size + 1 + c1 + 1) m1))
    (h2 : c.eval E m = 0 → WP G progs E t m (fun c1 m1 => Q (c.size + 1 + c1) m1))
    (hG : LenOK G := by assumption) :
    WP G progs E (.ite c s t) m Q := by
  intro P base st hplace hpc hm
  subst hpc
  have hcode := codeAt_of_place (s := .ite c s t) hG hplace
  simp only [St.compile] at hcode
  obtain ⟨h1p, h1m, h1r⟩ := cond_run P E c st hc hcode.left.left.left.left
  obtain ⟨s1, hs1⟩ : ∃ s1, (step P E)^[c.size] st = s1 := ⟨_, rfl⟩
  rw [hs1] at h1p h1m h1r
  have hjz := hcode.left.left.left.right
  rw [Ex.compile_length, ← h1p] at hjz
  have hst := step_jz (E := E) hjz.single
  rw [h1r, hm] at hst
  have e1 := reach_one hs1
  by_cases hz : c.eval E m = 0
  · rw [if_pos hz] at hst
    have hct := hcode.right
    simp only [List.length_append, Ex.compile_length, St.compile_length hG, List.length_singleton]
      at hct
    rw [show st.pc + (c.size + 1 + s.len G progs + 1) = st.pc + c.size + 1 + s.len G progs + 1 by
      omega] at hct
    obtain ⟨k1, hk1p, hk1⟩ := h2 hz P _ (step P E s1) (place_of_codeAt hG hct)
      (by rw [hst, h1p]) (by rw [hst, h1m, hm])
    have e2 := reach_comp e1 (rfl : (step P E)^[k1] (step P E s1) = _)
    refine ⟨c.size + 1 + k1, ?_, ?_⟩
    · rw [e2, hk1p]; simp [St.len]; omega
    · rw [e2]; exact hk1
  · rw [if_neg hz] at hst
    have hcs := hcode.left.left.right
    simp only [List.length_append, Ex.compile_length, List.length_singleton] at hcs
    rw [show st.pc + (c.size + 1) = st.pc + c.size + 1 by omega] at hcs
    obtain ⟨k1, hk1p, hk1⟩ := h1 hz P _ (step P E s1) (place_of_codeAt hG hcs)
      (by rw [hst, h1p]) (by rw [hst, h1m, hm])
    obtain ⟨s3, hs3⟩ : ∃ s3, (step P E)^[k1] (step P E s1) = s3 := ⟨_, rfl⟩
    rw [hs3] at hk1p hk1
    have hjmp := hcode.left.right
    simp only [List.length_append, Ex.compile_length, St.compile_length hG, List.length_singleton]
      at hjmp
    rw [show st.pc + (c.size + 1 + s.len G progs) = s3.pc by rw [hk1p]; omega] at hjmp
    have hst3 := step_jmp (E := E) hjmp.single
    have e3 := reach_one (reach_comp e1 hs3)
    refine ⟨c.size + 1 + k1 + 1, ?_, ?_⟩
    · rw [e3, hst3]; simp [St.len]; omega
    · rw [e3, hst3]; exact hk1
theorem wp_loop {c : Ex} {s : St} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop} (hc : c.depth ≤ 16)
    (h1 : c.eval E m = 0 → Q (c.size + 1) m)
    (h2 : c.eval E m ≠ 0 → WP G progs E s m (fun c1 m1 =>
      WP G progs E (.loop c s) m1 (fun c2 m2 => Q (c.size + 1 + c1 + 1 + c2) m2)))
    (hG : LenOK G := by assumption) :
    WP G progs E (.loop c s) m Q := by
  intro P base st hplace hpc hm
  subst hpc
  have hcode := codeAt_of_place (s := .loop c s) hG hplace
  simp only [St.compile] at hcode
  obtain ⟨h1p, h1m, h1r⟩ := cond_run P E c st hc hcode.left.left.left
  obtain ⟨s1, hs1⟩ : ∃ s1, (step P E)^[c.size] st = s1 := ⟨_, rfl⟩
  rw [hs1] at h1p h1m h1r
  have hjz := hcode.left.left.right
  rw [Ex.compile_length, ← h1p] at hjz
  have hst := step_jz (E := E) hjz.single
  rw [h1r, hm] at hst
  have e1 := reach_one hs1
  by_cases hz : c.eval E m = 0
  · rw [if_pos hz] at hst
    refine ⟨c.size + 1, ?_, ?_⟩
    · rw [e1, hst, h1p]; simp [St.len]; omega
    · rw [e1, hst, h1m, hm]; exact h1 hz
  · rw [if_neg hz] at hst
    have hcs := hcode.left.right
    simp only [List.length_append, Ex.compile_length, List.length_singleton] at hcs
    rw [show st.pc + (c.size + 1) = st.pc + c.size + 1 by omega] at hcs
    obtain ⟨k1, hk1p, hk1⟩ := h2 hz P _ (step P E s1) (place_of_codeAt hG hcs)
      (by rw [hst, h1p]) (by rw [hst, h1m, hm])
    obtain ⟨s3, hs3⟩ : ∃ s3, (step P E)^[k1] (step P E s1) = s3 := ⟨_, rfl⟩
    rw [hs3] at hk1p hk1
    have hjmp := hcode.right
    simp only [List.length_append, Ex.compile_length, St.compile_length hG, List.length_singleton]
      at hjmp
    rw [show st.pc + (c.size + 1 + s.len G progs) = s3.pc by rw [hk1p]; omega] at hjmp
    have hst3 := step_jmp (E := E) hjmp.single
    have e3 := reach_one (reach_comp e1 hs3)
    obtain ⟨k2, hk2p, hk2⟩ := hk1 P st.pc (step P E s3) hplace (by rw [hst3]) (by rw [hst3])
    have e4 := reach_comp e3 (rfl : (step P E)^[k2] (step P E s3) = _)
    refine ⟨c.size + 1 + k1 + 1 + k2, ?_, ?_⟩
    · rw [e4, hk2p]
    · rw [e4]; exact hk2
theorem wp_mono {s : St} {m : ℕ → ℕ} {Q Q' : ℕ → (ℕ → ℕ) → Prop}
    (h : WP G progs E s m Q) (hQ : ∀ c m', Q c m' → Q' c m') : WP G progs E s m Q' := by
  intro P base st hplace hpc hm
  obtain ⟨k, hk1, hk2⟩ := h P base st hplace hpc hm
  exact ⟨k, hk1, hQ _ _ hk2⟩
theorem Ex.eval_lt (e : Ex) (mem : ℕ → ℕ) : e.eval E mem < 2 ^ E.W := by
  cases e <;> (simp only [Ex.eval]; exact Nat.mod_lt _ (by positivity))
end LinearSetReconciliation327.Main.Z
end


