-- Prove2me | Definitions.hex_9e.hex_cc.Def_CombHT
-- name    : CombHT
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T12:30:20.756249+00:00
-- url     : https://prove2.me/theorems/9eccb5e2-8404-5880-83df-ed30791c0207
-- title:
--   OptORAMa CombHT composite machine and its internal security objects
-- statement:
--   (definitions file, 173,873 bytes). The CombHT construction of OptORAMa (Theorem 8.8) as a
--   concrete 990-register machine: the outer controller `CombX.Ctl.gM` with its sub-call / build / lookup /
--   extract controllers (`CombX.OutM.PO`, `cmOf`, `ctlO`, `CombX.Look.dn`), the parameter records
--   `CombX.BuildG.BG`, `CombX.ExtG.EG`, `CombX.OutM.OG` and their well-formedness predicates `BGOK`,
--   `EGOK`, `OGOK`, the geometry predicates (`CGeo`, `EGeo`, `EOGeo`, `SrcGeo`, `EAGeo`, `Lay`), the fuel
--   and cost constants (`F100`, `F300`, `fL`, `c1`, `K200`, `K330`, `KRD`, `ccTC`), the instance record
--   `CombX.R2Inst.Inp` (all parameters of the regime-R2 instance, with its derived sizes `n, ℓ, μ, B, mb,
--   SpP, st, SpC, NC, …`), and the internal probability objects that the intermediate security statements
--   mention: the latent law `Wa` (bin loads of the input and of the overflow pile), good latents `GdL`, the
--   common sub-measure `RAQ`, the full-spec law `Sfull`, its Extract-coin map `PsiR`, the run oracle
--   `Orun`, the stash clipping `clipF`, the error term `del140`, and the white-box Lookup/Extract
--   interfaces `LkX`, `SpecB2`. It contains no axioms or `sorry`; its 64 lemmas are proved in the file
--   (proof obligations inside definitions and standalone helper lemmas such as `orp_phase`, `orp_ex` used by `cORP`). The instance record
--   `Inp` and `BG` carry a field `hORP : PerfORAM.ORPStmt` (existence of a perfect oblivious random permutation circuit); statements
--   quantifying over `d : Inp w` therefore assume it, and the final `comb_ht_x` file proves it from the accepted
--   `OptCompact.distribution` via `perfect_orp_of_dist`. The tight-compaction and RD circuits are defined as
--   `Classical.epsilon` of their (accepted-theorem-guaranteed) defining property, so the file does not
--   import any `Theorems` module.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT)

import Mathlib
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_42.hex_01.Def_OptShuffle

-- Rationale: the CombHT composite machine (outer controller over a pile cuckoo table, SmallX/scan
-- bins and a merged-stash cuckoo table), its instance record `CombX.R2Inst.Inp`, and the internal
-- objects (latent law `Wa`, good latents `GdL`, full-spec law `Sfull`, sub-measure `RAQ`, ...) that
-- the intermediate CombHT security statements mention.
set_option autoImplicit false
set_option autoImplicit false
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
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h
theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)
end DetExec
end OblivRAMLib
end
section
set_option autoImplicit false
namespace CombX.Call
open OblivRAM OblivRAMLib CombX.Wrap
variable {w : ℕ}
theorem h960 : 960 ≤ 990 := by norm_num
def iLo : Fin (990 + 3) := ⟨963, by norm_num⟩
def iHi : Fin (990 + 3) := ⟨964, by norm_num⟩
def cnt (r : Regs w 990) : ℕ := (r iHi).val * 2 ^ w + (r iLo).val
def setCnt (r : Regs w 990) (x : ℕ) : Regs w 990 :=
  Function.update (Function.update r iLo (Word.ofNat w x)) iHi (Word.ofNat w (x / 2 ^ w))
def HiEq (r r' : Regs w 990) : Prop := ∀ i : Fin (990 + 3), 965 ≤ i.val → r i = r' i
def CtlDep {α : Type*} (P : Regs w 990 → α) : Prop := ∀ r r', HiEq r r' → P r = P r'
def view (b Sp : ℕ) (mem : Mem w) : Mem w := fun a => if a < Sp then mem (b + a) else Word.zero w
def merge (b Sp : ℕ) (mem mi : Mem w) : Mem w :=
  fun x => if b ≤ x ∧ x < b + Sp then mi (x - b) else mem x
def relT (b : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, b + e.2)
structure CallS (w : ℕ) where
  M : Machine w 960
  base : ℕ
  Sp : ℕ
  C : ℕ
  ret : Regs w 990 → Regs w 990
def stuck (r : Regs w 990) : Op w 990 := .sample 1 Nat.one_pos (fun _ => r)
def callOp (c : CallS w) (r : Regs w 990) : Op w 990 :=
  match c.M.step (rd h960 r) with
  | .halt => .sample 1 Nat.one_pos (fun _ => c.ret r)
  | .read a nx =>
    if a < c.Sp ∧ cnt r < c.C then .read (c.base + a) (fun v => setCnt (ext r (nx v)) (cnt r + 1))
    else stuck r
  | .write a v nx =>
    if a < c.Sp ∧ cnt r < c.C then .write (c.base + a) v (setCnt (ext r nx) (cnt r + 1))
    else stuck r
  | .sample m hm nx => .sample m hm (fun i => ext r (nx i))
  | .query x nx => .query x (fun v => ext r (nx v))
def callM (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990) : Machine w 990 where
  step r := match P r with
    | none => ctl r
    | some c => callOp c r
end CombX.Call
end
section
set_option autoImplicit false
namespace CombX.Ctl
open OblivRAM OblivRAMLib CombX.Wrap CombX.Call
variable {w : ℕ}
def fixS (D : Regs w 990 → Bool) (s : Regs w 990) (k : ℕ) : Regs w 990 :=
  if D s then setCnt s 0 else setCnt s k
def guardOp (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ) (Sm : ℕ) (r : Regs w 990) :
    Op w 990 → Op w 990
  | .read a nx =>
    if a < Sm ∧ cnt r < Cm r then .read a (fun v => fixS D (nx v) (cnt r + 1)) else stuck r
  | .write a v nx =>
    if a < Sm ∧ cnt r < Cm r then .write a v (fixS D nx (cnt r + 1)) else stuck r
  | .sample m hm nx => .sample m hm (fun i => fixS D (nx i) (cnt r))
  | .query x nx => .query x (fun v => fixS D (nx v) (cnt r))
  | .halt => .halt
def gM (P : Regs w 990 → Option (CallS w)) (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ)
    (Sm : ℕ) (ctl0 : Regs w 990 → Op w 990) : Machine w 990 :=
  callM P (fun r => guardOp D Cm Sm r (ctl0 r))
end CombX.Ctl
end
section
namespace OblivRAMLib.ScanHT
open OblivRAM OblivHT
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 1021
def iP : Fin (1021 + 3) := 3
def iI : Fin (1021 + 3) := 4
def iV0 : Fin (1021 + 3) := 5
def iV1 : Fin (1021 + 3) := 6
def iV2 : Fin (1021 + 3) := 7
def iF : Fin (1021 + 3) := 8
def iA : Fin (1021 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatC1 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def rd (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))
def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)
end OblivRAMLib.ScanHT
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
def red (w j : ℕ) (x : Word w) : Fin (2 ^ j) := ⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def hp0 (k : Word w) : Fin 3 → Word w := ![k, Word.zero w, Word.zero w]
def hp1 (k : Word w) : Fin 3 → Word w := ![k, Word.ofNat w 1, Word.zero w]
def hsh (j : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  (red w j (O (hp0 k)), red w j (O (hp1 k)))
variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end OblivRAMLib.TwoChoice
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {α : Type*}
variable {n : ℕ}
noncomputable def e0 (St : Finset (Fin n)) (j : Fin St.card) : Fin n := St.orderEmbOfFin rfl j
noncomputable def canon (m : ℕ) (St : Finset (Fin n)) : Fin m → Option (Fin n) := fun q =>
  if h : q.val < St.card then some (e0 St ⟨q, h⟩) else none
noncomputable def idealL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun σ : Equiv.Perm (Fin m) => canon m St ∘ ⇑σ
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {n : ℕ}
noncomputable def relab (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : Equiv.Perm (Fin n) :=
  γ.extendDomain (St.orderIsoOfFin rfl).toEquiv
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
variable {w n K : ℕ}
def dropS (St : Finset (Fin n)) (I : Fin n → Elem w) : Fin n → Elem w :=
  fun i => if i ∈ St then none else I i
end OblivRAMLib2.SecX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAMLib2.SecXComb
variable {n : ℕ}
def relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) : Fin m → Option (Fin n) :=
  Option.map γ.symm ∘ A
end SmallX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecX OblivRAMLib2.SecXComb
variable {w n K : ℕ}
abbrev Bins (j : ℕ) := Fin (2 ^ j) × Fin (2 ^ j)
def hvec {j : ℕ} (F : Word w → Bins j) (I : Fin n → Elem w) : Fin n → Option (Bins j) :=
  fun i => (I i).map fun kv => F kv.1
noncomputable def placedSet {m : ℕ} (s : Fin m → Option (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => Placed s i)
def marks {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w) : Fin L → Bool :=
  fun t => ((ℓ t).bind X).isSome
def cntM {L : ℕ} (mk : Fin L → Bool) : ℕ := (Finset.univ.filter fun t => mk t = true).card
def outArr {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (θ : Fin n → Option (Fin L)) : Fin n → Elem w :=
  fun p => ((θ p).bind ℓ).bind X
def LayOK {L m₁ : ℕ} {β : Type*} (hv : Fin n → Option β) (ℓ : Fin L → Option (Fin n))
    (s : Fin m₁ → Option (Fin n)) : Prop :=
  (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') ∧
  (∀ p q i, s p = some i → s q = some i → p = q) ∧
  (∀ t p i, ℓ t = some i → s p = some i → False) ∧
  (∀ i, (hv i).isSome ↔ ((∃ t, ℓ t = some i) ∨ (∃ p, s p = some i)))
end SmallX
end
section
namespace OblivRAMLib2.ScanHT2
open OblivRAM OblivHT OblivRAMLib
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 960
def iP : Fin (960 + 3) := 3
def iI : Fin (960 + 3) := 4
def iV0 : Fin (960 + 3) := 5
def iV1 : Fin (960 + 3) := 6
def iV2 : Fin (960 + 3) := 7
def iF : Fin (960 + 3) := 8
def iA : Fin (960 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatC4 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def rd (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))
def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)
end OblivRAMLib2.ScanHT2
end
section
set_option autoImplicit false
namespace CombX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.SecX SmallX
variable {w n K : ℕ}
def ThetaOK2 {L : ℕ} {Z : Type} (κE : (Fin L → Bool) → PMF Z)
    (θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)) : Prop :=
  ∀ mk, cntM mk ≤ n → ∀ z ∈ (κE mk).support,
    (∀ p q t, θ' mk z p = some t → θ' mk z q = some t → p = q) ∧
    (∀ p t, θ' mk z p = some t → mk t = true) ∧
    (∀ t, mk t = true → ∃ p, θ' mk z p = some t)
structure SpecB2 (M : Machine w K) (fuel j m₁ L : ℕ) (H : Oracle w → Word w → Bins j)
    (Λ₁ : Type) [Fintype Λ₁] [Nonempty Λ₁] (act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁)
    (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (ν : PMF Trace) (Z : Type) (κE : (Fin L → Bool) → PMF Z)
    (θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L))
    (Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (te : Trace) (LT : Bins j → Trace) : Prop where
  valid : ∀ hv l, LayOK hv (lay hv l) (stp hv l)
  equiv : ∀ (γ : Equiv.Perm (Fin n)) hv l,
    lay (hv ∘ γ) (act γ l) = SmallX.relab γ (lay hv l) ∧ stp (hv ∘ γ) (act γ l) = SmallX.relab γ (stp hv l)
  theta : ThetaOK2 κE θ'
  build : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I →
    Good O I → ∃ μ : PMF ((Λ₁ × Equiv.Perm (Fin m₁)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ₁ × Equiv.Perm (Fin m₁))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (hvec (H O) I) x.1.1) (dropS (placedSet (stp (hvec (H O) I) x.1.1)) I)
          x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m₁ x.2.2.2 = placeArr I (stp (hvec (H O) I) x.1.1 ∘ ⇑x.1.2)
  stashEnc : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → Good O I →
    ∀ (π : Equiv.Perm (Fin n)) (r : Regs w K) (mem : Mem w) (t : Trace),
      some (r, mem, t) ∈
        (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).support →
      ∀ (i : Fin m₁) (c : Fin 3),
        mem (3 * n + 3 * i.val + c.val) = encElem (readArrAt (3 * n) m₁ mem i) c
  lookup : ∀ (O : Oracle w) ℓ X r m (k : Word w), Rep O ℓ X r m → ∃ r' m',
    M.run O fuel (setIn r (lookupCmd (some k))) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O ℓ (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m →
    ∃ f : Bins j → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O ℓ X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m → ∃ g : Z → Regs w K × Mem w,
    M.run O fuel (setIn r extractCmd) m =
      (κE (marks ℓ X)).map (fun z => some ((g z).1, (g z).2, te)) ∧
    ∀ z ∈ (κE (marks ℓ X)).support,
      readArr n (g z).2 = outArr ℓ X (θ' (marks ℓ X) z)
end CombX
end
section
set_option autoImplicit false
namespace CombX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecX
variable {w n K : ℕ}
variable {Hk : Oracle w → Oracle w}
structure LkX (M : Machine w K) (fuel j : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  lookup : ∀ (O : Oracle w) X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
end CombX
end
section
set_option autoImplicit false
namespace CombX.Look
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX
variable {w : ℕ}
def pcR : Fin (990 + 3) := ⟨965, by norm_num⟩
def kR : Fin (990 + 3) := ⟨969, by norm_num⟩
def cR : Fin (990 + 3) := ⟨970, by norm_num⟩
def pFR : Fin (990 + 3) := ⟨971, by norm_num⟩
def pVR : Fin (990 + 3) := ⟨972, by norm_num⟩
def bFR : Fin (990 + 3) := ⟨973, by norm_num⟩
def bVR : Fin (990 + 3) := ⟨974, by norm_num⟩
def uR : Fin (990 + 3) := ⟨977, by norm_num⟩
def wd (w k : ℕ) : Word w := Word.ofNat w k
def pcv (r : Regs w 990) : ℕ := (r pcR).val
def setPc (r : Regs w 990) (k : ℕ) : Regs w 990 := Function.update r pcR (wd w k)
def win (r : Regs w 990) (cmd : Fin 3 → Word w) : Regs w 990 :=
  ext (K := 960) r (setIn (fun _ => Word.zero w) cmd)
def dn (r : Regs w 990) : Bool := decide (pcv r = 0 ∧ r 2 = wd w 4)
structure LkP (w : ℕ) where
  MP : Machine w 960
  bP : ℕ
  SpP : ℕ
  MB : Machine w 960
  bB : ℕ
  SpB : ℕ
  B : ℕ
  hB : 0 < B
  MC : Machine w 960
  bC : ℕ
  SpC : ℕ
  Cl : ℕ
  dom : ℕ
  tau : ℕ
instance LkP.instNeB (p : LkP w) : Nonempty (Fin p.B) := ⟨⟨0, p.hB⟩⟩
def pileC (p : LkP w) : CallS w := ⟨p.MP, p.bP, p.SpP, p.Cl, fun r => setPc r 11⟩
def binC (p : LkP w) (u : ℕ) : CallS w := ⟨p.MB, p.bB + u * p.SpB, p.SpB, p.Cl, fun r => setPc r 13⟩
def combC (p : LkP w) : CallS w := ⟨p.MC, p.bC, p.SpC, p.Cl, fun r => setPc r 15⟩
def lookP (p : LkP w) (r : Regs w 990) : Option (CallS w) :=
  if pcv r = 10 then some (pileC p)
  else if pcv r = 12 then some (binC p (r uR).val)
  else if pcv r = 14 then some (combC p) else none
def pileCmd (k c : Word w) : Fin 3 → Word w :=
  if c = Word.zero w then lookupCmd none
  else if c = wd w 2 then ![wd w 1, k, wd w 2] else lookupCmd (some k)
def freshT (c pf : Word w) : Prop := c = Word.zero w ∨ c = wd w 2 ∨ pf = wd w 1
instance instFlatC5 (c pf : Word w) : Decidable (freshT c pf) := by unfold freshT; infer_instance
def combCmd (k c pf : Word w) : Fin 3 → Word w :=
  if freshT c pf then lookupCmd none
  else if c = wd w 3 then ![wd w 1, k, wd w 2] else lookupCmd (some k)
def s1 (r : Regs w 990) : Regs w 990 :=
  setPc (Function.update (Function.update (win r (pileCmd (r 1) (r 2))) kR (r 1)) cR (r 2)) 10
def rec11 (r : Regs w 990) : Regs w 990 := Function.update (Function.update r pFR (r 0)) pVR (r 1)
def s12 (r : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) : Regs w 990 :=
  setPc (Function.update (win (rec11 r) cmd) uR (wd w u)) 12
def rec13 (r : Regs w 990) : Regs w 990 := Function.update (Function.update r bFR (r 0)) bVR (r 1)
def s14 (r : Regs w 990) : Regs w 990 := setPc (win (rec13 r) (combCmd (r kR) (r cR) (r pFR))) 14
def ans0 (r : Regs w 990) : Word w :=
  if r pFR = wd w 1 then wd w 1 else if r bFR = wd w 1 then wd w 1 else r 0
def ans1 (r : Regs w 990) : Word w :=
  if r pFR = wd w 1 then r pVR else if r bFR = wd w 1 then r bVR else r 1
def fin (r : Regs w 990) : Regs w 990 :=
  setPc (Function.update (Function.update (Function.update r 0 (ans0 r)) 1 (ans1 r)) 2 (wd w 4)) 0
def hBk (p : LkP w) (O : Oracle w) (k : Word w) : ℕ := (O ![k, wd w p.dom, wd w p.tau]).val % p.B
def lookCtl (p : LkP w) (r : Regs w 990) : Op w 990 :=
  if pcv r = 0 then .sample 1 Nat.one_pos (fun _ => s1 r)
  else if pcv r = 11 then
    (if freshT (r cR) (r 0) then .sample p.B p.hB (fun u => s12 r u.val (lookupCmd none))
     else .query ![r kR, wd w p.dom, wd w p.tau]
       (fun v => s12 r (v.val % p.B) (lookupCmd (some (r kR)))))
  else if pcv r = 13 then .sample 1 Nat.one_pos (fun _ => s14 r)
  else if pcv r = 15 then .sample 1 Nat.one_pos (fun _ => fin r)
  else .halt
noncomputable def lawU {α : Type} [Fintype α] [Nonempty α] (f : Bool) (x : α) : PMF α :=
  if f then PMF.uniformOfFintype α else PMF.pure x
structure LkOK (p : LkP w) (P : Regs w 990 → Option (CallS w)) (ctl0 : Regs w 990 → Op w 990) :
    Prop where
  hw : 16 ≤ w
  hBw : p.B < 2 ^ w
  ctlDep : CtlDep P
  pSel : ∀ r, (pcv r = 0 ∨ (10 ≤ pcv r ∧ pcv r ≤ 15)) → (pcv r = 12 → (r uR).val < p.B) →
    P r = lookP p r
  ctl : ∀ r, (pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15 ∨ (pcv r = 0 ∧ dn r = false ∧ r 0 = wd w 1)) →
    ctl0 r = lookCtl p r
  halt : ∀ r, dn r = true → ctl0 r = .halt
  clw : p.Cl < 2 ^ w * 2 ^ w
section phases3
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodC : Oracle w → (Fin nC → Elem w) → Prop}
  {StC : Oracle w → (Fin nC → Elem w) → Finset (Fin nC)} {tbC teC : Trace}
  {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h
def ukey (p : LkP w) (O : Oracle w) (k : Word w) : Fin p.B := ⟨hBk p O k, Nat.mod_lt _ p.hB⟩
end phases3
def ansL (a b c : Option (Word w)) : Option (Word w) :=
  match a with
  | some v => some v
  | none => match b with
    | some v => some v
    | none => c
def sel {α : Type} (f : Bool) (x y : α) : α := if f then y else x
def LkInv (p : LkP w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (mem : Mem w) : Prop :=
  RepP O XP (fun _ => Word.zero w) (view p.bP p.SpP mem) ∧
  (∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w) (view (p.bB + u * p.SpB) p.SpB mem)) ∧
  RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem)
def cmdK : Option (Word w) → Word w
  | none => Word.zero w
  | some k => k
noncomputable def cmdC {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    Option (Word w) → Word w
  | none => Word.zero w
  | some k => if (findKey S₁ k).isSome then wd w 2 else if (findKey S₂ k).isSome then wd w 3
      else wd w 1
end CombX.Look
end
section
set_option autoImplicit false
namespace CombX.RouteA
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look
variable {w : ℕ}
def iR : Fin (990 + 3) := ⟨966, by norm_num⟩
def tF : Fin (990 + 3) := ⟨978, by norm_num⟩
def tK : Fin (990 + 3) := ⟨979, by norm_num⟩
def tB : Fin (990 + 3) := ⟨980, by norm_num⟩
def tC : Fin (990 + 3) := ⟨981, by norm_num⟩
def setT (r : Regs w 990) (pc q : ℕ) (f k b c : Word w) : Regs w 990 := fun i =>
  if i = pcR then wd w pc else if i = iR then wd w q else if i = tF then f else if i = tK then k
  else if i = tB then b else if i = tC then c else r i
def aS (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) : Regs w 990 :=
  setCnt (setT r0 pc q f k b c) cn
structure RA where
  n : ℕ
  B : ℕ
  hB : 0 < B
  dom : ℕ
  domD : ℕ
  tau : ℕ
  βA : ℕ
  rkA : ℕ
  cntA : ℕ
def ctlA (q : RA) (r : Regs w 990) : Op w 990 :=
  let p := (r iR).val
  if pcv r = 100 then
    (if p < q.n then .read (3 * p) (fun v => setT r 101 p v (r tK) (r tB) (r tC))
     else .sample 1 Nat.one_pos (fun _ => setT r 110 0 (Word.zero w) (Word.zero w) (Word.zero w)
       (Word.zero w)))
  else if pcv r = 101 then .read (3 * p + 1) (fun v => setT r 102 p (r tF) v (r tB) (r tC))
  else if pcv r = 102 then
    .query (if r tF = Word.zero w then ![wd w p, wd w q.domD, wd w q.tau]
            else ![r tK, wd w q.dom, wd w q.tau])
      (fun v => setT r 103 p (r tF) (r tK) (wd w (v.val % q.B)) (r tC))
  else if pcv r = 103 then .write (q.βA + p) (r tB) (setT r 104 p (r tF) (r tK) (r tB) (r tC))
  else if pcv r = 104 then
    .read (q.cntA + (r tB).val) (fun v => setT r 105 p (r tF) (r tK) (r tB) v)
  else if pcv r = 105 then
    .write (q.cntA + (r tB).val) (wd w ((r tC).val + 1)) (setT r 106 p (r tF) (r tK) (r tB) (r tC))
  else if pcv r = 106 then
    .write (q.rkA + p) (r tC)
      (setT r 100 (p + 1) (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w))
  else .halt
def cntL (β : ℕ → ℕ) (p j : ℕ) : ℕ := ((Finset.range p).filter fun x => β x = j).card
def mA (q : RA) (β : ℕ → ℕ) (mem0 : Mem w) (p : ℕ) : Mem w := fun a =>
  if q.βA ≤ a ∧ a < q.βA + p then wd w (β (a - q.βA))
  else if q.rkA ≤ a ∧ a < q.rkA + p then wd w (cntL β (a - q.rkA) (β (a - q.rkA)))
  else if q.cntA ≤ a ∧ a < q.cntA + q.B then wd w (cntL β p (a - q.cntA))
  else mem0 a
def trA (q : RA) (β : ℕ → ℕ) (p : ℕ) : Trace :=
  [(false, 3 * p), (false, 3 * p + 1), (true, q.βA + p), (false, q.cntA + β p),
    (true, q.cntA + β p), (true, q.rkA + p)]
end CombX.RouteA
end
section
set_option autoImplicit false
namespace CombX.RouteB
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA
variable {w : ℕ}
structure RB where
  n : ℕ
  B : ℕ
  μ : ℕ
  st : ℕ
  βA : ℕ
  rkA : ℕ
  LA : ℕ
  binA : ℕ
  ovA : ℕ
  scr : ℕ
def kw (μ r L : ℕ) : Word w := wd w (if r < L ∧ r < μ then 1 else 0)
def bAd (q : RB) (b r : ℕ) : ℕ := if r < q.μ then q.binA + q.st * b + 3 * r else q.scr
def ctlB (q : RB) (r : Regs w 990) : Op w 990 :=
  let p := (r iR).val
  let z := Word.zero w
  if pcv r = 120 then
    (if p < q.n then .read (q.βA + p) (fun v => setT r 121 p z z v z)
     else .sample 1 Nat.one_pos (fun _ => setT r 140 0 z z z z))
  else if pcv r = 121 then .read (q.rkA + p) (fun v => setT r 122 p z z (r tB) v)
  else if pcv r = 122 then
    .read (q.LA + (r tB).val) (fun v => setT r 123 p z (kw q.μ (r tC).val v.val) (r tB) (r tC))
  else if 123 ≤ pcv r ∧ pcv r ≤ 131 then
    let i := (pcv r - 123) / 3
    let ph := (pcv r - 123) % 3
    if ph = 0 then .read (3 * p + i) (fun v => setT r (pcv r + 1) p v (r tK) (r tB) (r tC))
    else if ph = 1 then
      .write (bAd q (r tB).val (r tC).val + i) (if r tK = wd w 1 then r tF else z)
        (setT r (pcv r + 1) p (r tF) (r tK) (r tB) (r tC))
    else
      .write (q.ovA + 3 * p + i) (if r tK = wd w 1 then z else r tF)
        (if i < 2 then setT r (pcv r + 1) p z (r tK) (r tB) (r tC) else setT r 120 (p + 1) z z z z)
  else .halt
section data
variable (q : RB) (m : Mem w)
def bv (p : ℕ) : ℕ := (m (q.βA + p)).val
def rv (p : ℕ) : ℕ := (m (q.rkA + p)).val
def Lv (p : ℕ) : ℕ := (m (q.LA + bv q m p)).val
def keep (p : ℕ) : Prop := rv q m p < Lv q m p ∧ rv q m p < q.μ
instance instFlatC6 (p : ℕ) : Decidable (keep q m p) := by unfold keep; infer_instance
def wrW (p i : ℕ) (mm : Mem w) : Mem w :=
  Function.update (Function.update mm (bAd q (bv q m p) (rv q m p) + i)
      (if keep q m p then m (3 * p + i) else Word.zero w))
    (q.ovA + 3 * p + i) (if keep q m p then Word.zero w else m (3 * p + i))
def mB : ℕ → Mem w
  | 0 => m
  | p + 1 => wrW q m p 2 (wrW q m p 1 (wrW q m p 0 (mB p)))
end data
end CombX.RouteB
end
section
set_option autoImplicit false
namespace CombX.Mult
open OptBins OblivCircuit
def blk (N b : ℕ) (i : Fin (N + 1)) : ℕ := N.choose i * b ^ (N - i)
theorem blk_sum (N b : ℕ) : ∑ i, blk N b i = (b + 1) ^ N := by
  show ∑ i : Fin (N + 1), N.choose i * b ^ (N - i) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => N.choose i * b ^ (N - i)),
    show b + 1 = 1 + b from add_comm b 1, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, one_mul, mul_comm, Nat.cast_id]
def dec (N b : ℕ) (x : Fin ((b + 1) ^ N)) : ℕ :=
  ((finSigmaFinEquiv (n := blk N b)).symm (Fin.cast (blk_sum N b).symm x)).1
noncomputable def kd (N b : ℕ) : PMF ℕ :=
  haveI : Nonempty (Fin ((b + 1) ^ N)) := ⟨⟨0, by positivity⟩⟩
  (PMF.uniformOfFintype (Fin ((b + 1) ^ N))).map (dec N b)
noncomputable def seqL : ℕ → ℕ → PMF (List ℕ)
  | 0, _ => PMF.pure []
  | B + 1, N => (kd N B).bind fun l => (seqL B (N - l)).map (l :: ·)
end CombX.Mult
end
section
set_option autoImplicit false
namespace CombX.Loop
open OblivRAM OblivRAMLib
variable {w K : ℕ}
noncomputable def loopLaw {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) :
    ℕ → List α → PMF (List α × Trace)
  | 0, h => PMF.pure (h, [])
  | k + 1, h => (κ h).bind fun x => (loopLaw κ τ k (h ++ [x])).map fun p => (p.1, τ h x ++ p.2)
end CombX.Loop
end
section
set_option autoImplicit false
namespace CombX.Samp
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.Mult CombX.Loop
variable {w : ℕ}
structure RS where
  B : ℕ
  nK : ℕ
  LA : ℕ
def dec' (N b x : ℕ) : ℕ := if h : x < (b + 1) ^ N then dec N b ⟨x, h⟩ else 0
def ctlS (q : RS) (r : Regs w 990) : Op w 990 :=
  if pcv r = 110 then
    .sample 1 Nat.one_pos (fun _ => setT r 112 0 (wd w q.nK) (Word.zero w) (Word.zero w)
      (Word.zero w))
  else if pcv r = 112 then
    (if (r iR).val < q.B then
      .sample ((q.B - (r iR).val - 1 + 1) ^ (r tF).val) (by positivity)
        (fun x => setT r 113 (r iR).val (r tF)
          (wd w (dec' (r tF).val (q.B - (r iR).val - 1) x.val)) (Word.zero w) (Word.zero w))
     else .sample 1 Nat.one_pos (fun _ => setT r 120 0 (Word.zero w) (Word.zero w) (Word.zero w)
       (Word.zero w)))
  else if pcv r = 113 then
    .write (q.LA + (r iR).val) (r tK)
      (setT r 112 ((r iR).val + 1) (wd w ((r tF).val - (r tK).val)) (Word.zero w) (Word.zero w)
        (Word.zero w))
  else .sample 1 Nat.one_pos (fun _ => r)
def memL (q : RS) (mem : Mem w) (h : List ℕ) : Mem w := fun a =>
  if q.LA ≤ a ∧ a < q.LA + h.length then wd w (h.getD (a - q.LA) 0) else mem a
def trS (q : RS) : Trace := (List.range q.B).map fun i => (true, q.LA + i)
end CombX.Samp
end
section
set_option autoImplicit false
namespace CombX.Roles
open CombX.RouteA
def cntP (P : ℕ → Prop) [DecidablePred P] (p : ℕ) : ℕ := ((Finset.range p).filter P).card
theorem cntP_le (P : ℕ → Prop) [DecidablePred P] (p : ℕ) : cntP P p ≤ p := by
  unfold cntP
  exact (Finset.card_filter_le _ _).trans (by simp)
variable (n B μ : ℕ) (L : ℕ → ℕ) (β : ℕ → ℕ)
def rk (p : ℕ) : ℕ := cntL β p (β p)
def kp (p : ℕ) : Prop := rk β p < L (β p) ∧ rk β p < μ
instance kp_dec (p : ℕ) : Decidable (kp μ L β p) := by unfold kp; infer_instance
def ovr (p : ℕ) : ℕ := cntP (fun x => ¬ kp μ L β x) p
abbrev Role := (Fin B × Fin μ) ⊕ Fin n
variable {n B μ}
def rho (hβ : ∀ p < n, β p < B) (p : Fin n) : Role n B μ :=
  if h : kp μ L β p then Sum.inl (⟨β p, hβ p p.2⟩, ⟨rk β p, h.2⟩)
  else Sum.inr ⟨ovr μ L β p, lt_of_le_of_lt (cntP_le _ _) p.2⟩
end CombX.Roles
end
section
set_option autoImplicit false
namespace CombX.RouteAll
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.RouteB CombX.Samp CombX.Mult
variable {w : ℕ}
structure RL where
  n : ℕ
  B : ℕ
  hB : 0 < B
  μ : ℕ
  st : ℕ
  nK : ℕ
  dom : ℕ
  domD : ℕ
  tau : ℕ
  W0 : ℕ
namespace RL
variable (q : RL)
def βA : ℕ := q.W0
def rkA : ℕ := q.W0 + q.n
def cntA : ℕ := q.W0 + 2 * q.n
def LA : ℕ := q.W0 + 2 * q.n + q.B
def binA : ℕ := q.W0 + 2 * q.n + 2 * q.B
def scr : ℕ := q.binA + q.st * q.B
def ovA : ℕ := q.scr + 3
def top : ℕ := q.ovA + 3 * q.n
def qA : RA := ⟨q.n, q.B, q.hB, q.dom, q.domD, q.tau, q.βA, q.rkA, q.cntA⟩
def qS : RS := ⟨q.B, q.nK, q.LA⟩
def qB : RB := ⟨q.n, q.B, q.μ, q.st, q.βA, q.rkA, q.LA, q.binA, q.ovA, q.scr⟩
end RL
def trAll (q : RL) (β : ℕ → ℕ) : Trace :=
  (List.range q.n).flatMap (trA q.qA β) ++ trS q.qS ++
    (List.range q.n).flatMap fun p =>
      [(false, q.βA + p), (false, q.rkA + p), (false, q.LA + β p)] ++
        (List.range 3).flatMap fun i =>
          [(false, 3 * p + i), (true, bAd q.qB (β p) (cntL β p (β p)) + i),
            (true, q.ovA + 3 * p + i)]
section mem
variable (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (t : List ℕ)
  (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
def mR : Mem w := memL q.qS (mA q.qA β mem0 q.n) t
include hnw hβ hBw
end mem
end CombX.RouteAll
end
section
set_option autoImplicit false
namespace CombX.RoleMem
open OblivRAM CombX.RouteA CombX.RouteB CombX.RouteAll CombX.Roles
variable {w : ℕ}
def mRt (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (t : List ℕ) : Mem w :=
  mB q.qB (mR q β mem0 t) q.n
def Lf (t : List ℕ) (j : ℕ) : ℕ := t.getD j 0
end CombX.RoleMem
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
theorem renC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxArity K := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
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
theorem cmpC_frame (c : Circuit W) (m : ℕ) (t : (cmpC c m).Tape) (mem : ℕ → W) (a : ℕ)
    (ha : m + c.cost ≤ a) : Circuit.run (cmpC c m) t mem a = mem a :=
  run_untouched _ t mem a fun g hg i h => by have := cmpC_addr_lt c m g hg i; omega
end PerfORAM.Circ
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
def shiftC (c : Circuit W) (S : ℕ) : Circuit W :=
  renC c (fun a => a + S) (fun a b h => by simpa using h)
theorem run_shiftC_low (c : Circuit W) (S : ℕ) (t : (shiftC c S).Tape) (mem : ℕ → W) (a : ℕ)
    (ha : a < S) : Circuit.run (shiftC c S) t mem a = mem a :=
  run_untouched _ t mem a fun g hg i h => by
    simp only [shiftC, renC, List.mem_map] at hg; obtain ⟨g', -, rfl⟩ := hg
    simp [renGate] at h; omega
theorem run_shiftC_high (c : Circuit W) (S : ℕ) (t : (shiftC c S).Tape) (mem : ℕ → W) (b : ℕ) :
    Circuit.run (shiftC c S) t mem (b + S) =
      Circuit.run c (tapeRen _ _ c t) (fun b => mem (b + S)) b :=
  congrFun (run_renC_img _ _ c t mem) b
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
theorem map_uniform_eq_of_prob {α Ω : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ} (c : Circuit α)
    [Nonempty c.Tape] (f : c.Tape → Ω) (g : Equiv.Perm (Fin n) → Ω)
    (h : ∀ y, c.prob (fun t => f t = y) = uprob (fun π => g π = y)) :
    (PMF.uniformOfFintype c.Tape).map f = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map g := by
  classical
  have key : ∀ {T : Type} [Fintype T] [Nonempty T] (F : T → Ω) (y : Ω),
      ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
    intro T _ _ F y
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    unfold uprob
    simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
    simp_rw [eq_comm (a := y)]
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), key, key]
  exact h y
end PerfORAM
namespace PerfORAM
open OblivCircuit Circ
instance tapeNe {W : Type} : (c : Circuit W) → Nonempty c.Tape
  | [] => ⟨PUnit.unit⟩
  | g :: c => ⟨(⟨0, g.m_pos⟩, (tapeNe c).some)⟩
theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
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
theorem orp_phase (hORP : ORPStmt) (w s n S : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 * (2 ^ 1003 * s * n * (Nat.clog 2 n + 1)) ∧
      (∀ g ∈ c, ∀ i, S ≤ g.addr i ∧ g.addr i < S + s * n + 2 ^ 1003 * s * n * (Nat.clog 2 n + 1)) ∧
      ∀ mem : ℕ → Word w,
        (∀ a, S + s * n ≤ a → a < S + s * n + 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) → mem a = Word.zero w) →
        (PMF.uniformOfFintype c.Tape).map (fun t => c.run t mem) =
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
            (fun π : Equiv.Perm (Fin n) => writeRecs mem S (readRecs w s n S mem ∘ ⇑π)) := by
  classical
  set B := 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) with hB
  obtain ⟨c0, har, hsm, hcost, hprob⟩ := hORP w s n hs hn
  let c1 := shiftC (cmpC c0 (s * n)) S
  let c2 := fillC (S + s * n) B (Word.zero w)
  refine ⟨c1 ++ c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity har _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_sample (renC_sample hsm _ _) _ _ g hg
    · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
  · rw [cost_append, fillC_cost]
    have hc1 : c1.cost = c0.cost := by
      simp [c1, shiftC, renC, cmpC, Circuit.cost, renGate, Function.comp_def]
    rw [hc1]; omega
  · intro g hg i
    rcases List.mem_append.mp hg with hg | hg
    · simp only [c1, shiftC, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := cmpC_addr_lt c0 (s * n) g' hg' i
      simp only [renGate]; omega
    · have := fillC_addr _ _ _ g hg i; omega
  · intro mem hz
    have hrun : ∀ t : (c1 ++ c2).Tape, (c1 ++ c2).run t mem =
        writeRecs mem S (OptShuffle.output c0
          (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)) (readRecs w s n S mem)) := by
      intro t
      rw [run_append, run_fillC]
      funext a
      unfold writeRecs
      by_cases hf : S + s * n ≤ a ∧ a < S + s * n + B
      · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
      · rw [if_neg hf]
        by_cases haS : a < S
        · rw [run_shiftC_low _ _ _ _ _ haS, dif_neg (by omega)]
        · obtain ⟨b, rfl⟩ : ∃ b, a = b + S := ⟨a - S, by omega⟩
          rw [run_shiftC_high]
          by_cases hb : b < s * n
          · rw [cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => hz (a + S) (by omega) (by omega)) b hb,
              dif_pos (by omega)]
            rw [readRecs_view_load hs]
            unfold OptShuffle.output readRecs
            congr 1
            have := Nat.div_add_mod b s
            simp only [Nat.add_sub_cancel]; omega
          · rw [cmpC_frame c0 (s * n) _ _ b (by omega), dif_neg (by omega)]
    simp_rw [hrun]
    let φ : (c1 ++ c2).Tape ≃ c0.Tape × c2.Tape :=
      (tapeAppend c1 c2).trans ((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0) |>.prodCongr (Equiv.refl _))
    have : (fun t : (c1 ++ c2).Tape => writeRecs mem S (OptShuffle.output c0
          (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)) (readRecs w s n S mem))) =
        ((fun u => writeRecs mem S (OptShuffle.output c0 u (readRecs w s n S mem))) ∘ Prod.fst) ∘ φ := rfl
    rw [this, map_uniform_equiv, ← PMF.map_comp, uniform_map_fst]
    rw [show (fun u => writeRecs mem S (OptShuffle.output c0 u (readRecs w s n S mem))) =
      writeRecs mem S ∘ (fun u => OptShuffle.output c0 u (readRecs w s n S mem)) from rfl, ← PMF.map_comp]
    rw [map_uniform_eq_of_prob c0 (fun u => OptShuffle.output c0 u (readRecs w s n S mem))
      (fun π : Equiv.Perm (Fin n) => readRecs w s n S mem ∘ ⇑π) (fun y => hprob _ y), PMF.map_comp]
    rfl
end PerfORAM
end
section
set_option autoImplicit false
namespace CombX.Place
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
noncomputable abbrev placeC (c0 : Circuit (Word w)) (s n : ℕ) : Circuit (Word w) :=
  cmpC c0 (s * n) ++ fillC (s * n) c0.cost (Word.zero w)
instance instFlatC7 : (c : Circuit (Word w)) → Nonempty c.Tape := fun c => tapeNe c
end CombX.Place
end
section
set_option autoImplicit false
namespace SmallX.EmbedR960
open OblivRAM OblivRAMLib PerfORAM
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 960
def iR : Fin (960 + 3) := 959
def iGh : Fin (960 + 3) := 960
def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (960 + 3) := ⟨(3 + j) % 963, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (960 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instFlatC8 : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def KeptR (i : Fin (960 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
instance instFlatC9 (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 960 :=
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
def embedR (c : Circ w) : Machine w 960 := ⟨embedStep c⟩
def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0
def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))
def circTrace (c : Circ w) : Trace := c.flatMap gateTrace
section run
variable (c : Circ w) (M : Machine w 960) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
end run
end SmallX.EmbedR960
end
section
set_option autoImplicit false
namespace CombX.PhCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA SmallX.EmbedR960
variable {w : ℕ}
def winS (r : Regs w 990) (W : Regs w 960) (pc1 : ℕ) : Regs w 990 := setPc (ext r W) pc1
end CombX.PhCall
end
section
namespace OptShuffleAux
open OblivCircuit Finset
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def bP {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) : Equiv.Perm (Fin (n₀ + n₁)) :=
  OptShuffle.blockPerm p.1 p.2
end OptShuffleAux
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)
end PerfORAM
end
section
set_option autoImplicit false
namespace CombX.Prune0
open OblivCircuit PerfORAM
variable {W : Type}
def prune (c : Circuit W) : Circuit W := c.filter fun g => g.k ≠ 0
end CombX.Prune0
end
section
set_option autoImplicit false
namespace CombX.Compact
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
def mkC (v : Word w) : Bool := decide (v = Word.ofNat w 1)
noncomputable def cTC0 (w n : ℕ) : Circuit (Word w) :=
  Classical.epsilon (fun c : Circuit (Word w) => c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * 3 * n ∧
        ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
        ∀ (x : Fin n → Rec w 3) (t : c.Tape),
          n < 2 ^ w → readRecs w 3 n 0 (c.run t (loadRecs x)) =
            x ∘ σ (fun i => mkC (OptCompact.header (by norm_num) (x i))) ∧
          OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
            (readRecs w 3 n 0 (c.run t (loadRecs x))))
noncomputable def cTC (w n : ℕ) : Circuit (Word w) := CombX.Prune0.prune (cTC0 w n)
noncomputable def σTC (w n : ℕ) : (Fin n → Bool) → Equiv.Perm (Fin n) :=
  Classical.epsilon (fun σ : (Fin n → Bool) → Equiv.Perm (Fin n) =>
      ∀ (x : Fin n → Rec w 3) (t : (cTC0 w n).Tape),
        n < 2 ^ w → readRecs w 3 n 0 ((cTC0 w n).run t (loadRecs x)) =
          x ∘ σ (fun i => mkC (OptCompact.header (by norm_num) (x i))) ∧
        OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
          (readRecs w 3 n 0 ((cTC0 w n).run t (loadRecs x))))
def mks {n : ℕ} (x : Fin n → Rec w 3) : Fin n → Bool :=
  fun i => mkC (OptCompact.header (by norm_num) (x i))
noncomputable def ccTC (w n : ℕ) : Circuit (Word w) := placeC (cTC w n) 3 n
end CombX.Compact
end
section
set_option autoImplicit false
namespace CombX.RDLoop
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
noncomputable def cRD0 (w μ : ℕ) : Circuit (Word w) :=
  Classical.epsilon (fun c : Circuit (Word w) => c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * 3 * μ ∧
        (μ < 2 ^ w → ∀ (dum : Rec w 3) (x y : Fin μ → Rec w 3),
          (∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → x i = dum) →
          OblivCircuit.uprob (fun ω : {π : Equiv.Perm (Fin μ) //
                ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → π i = i} × c.Tape =>
              OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
            OblivCircuit.uprob (fun π : Equiv.Perm (Fin μ) => x ∘ π = y)))
noncomputable def cRD (w μ : ℕ) : Circuit (Word w) := CombX.Prune0.prune (cRD0 w μ)
noncomputable def ccRD (w μ : ℕ) : Circuit (Word w) := placeC (cRD w μ) 3 μ
structure RDP where
  B : ℕ
  μ : ℕ
  binA : ℕ
  st : ℕ
  C : ℕ
noncomputable def rdCall (q : RDP) (j : ℕ) : CallS w :=
  ⟨embedR (ccRD w q.μ), q.binA + q.st * j, q.st, q.C, fun r => setPc r 152⟩
def ctlRD (q : RDP) (r : Regs w 990) : Op w 990 :=
  if pcv r = 150 then
    (if (r iR).val < q.B then .sample 1 Nat.one_pos (fun _ => winS r (fun _ => Word.zero w) 151)
     else .sample 1 Nat.one_pos (fun _ => setT r 160 0 (Word.zero w) (Word.zero w) (Word.zero w)
       (Word.zero w)))
  else if pcv r = 152 then
    .sample 1 Nat.one_pos (fun _ => setT r 150 ((r iR).val + 1) (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w))
  else .halt
noncomputable def riRD (w μ : ℕ) : Regs w 960 := setIdx (fun _ => Word.zero w) (ccRD w μ).length
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : RDP) (hw : 16 ≤ w)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = 150 ∨ pcv s = 152) → P s = none ∧ ctl0 s = ctlRD q s)
  (hsel : ∀ s, pcv s = 151 → (s iR).val < q.B → P s = some (rdCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (hlen : (ccRD w q.μ).length < 2 ^ w * 2 ^ w)
  (hSp : 3 * q.μ + (cRD w q.μ).cost ≤ q.st)
  (r0 : Regs w 990) (c0 : ℕ) (hbud : c0 + q.B * (2 * (ccRD w q.μ).cost) < q.C)
include hw hP hD hph hsel hBw hCw hlen hSp hbud
noncomputable def fuRD (w μ : ℕ) : ℕ :=
  1 + ((2 * (ccRD w μ).cost + 2 * (ccRD w μ).length + 1) + 1 + 1)
end loop
end CombX.RDLoop
end
section
set_option autoImplicit false
namespace CombX.RDUnif
open OblivCircuit CombX.Compact CombX.RDLoop
section rd
variable {w μ : ℕ}
instance tapeNe' (c : Circuit (Word w)) : Nonempty c.Tape := PerfORAM.tapeNe c
end rd
end CombX.RDUnif
end
section
set_option autoImplicit false
namespace CombX.PiF
variable {α β : Type*}
noncomputable def piF : (B : ℕ) → (Fin B → PMF α) → PMF (Fin B → α)
  | 0, _ => PMF.pure fun i => i.elim0
  | B + 1, μ => (μ 0).bind fun a => (piF B (fun j => μ j.succ)).map (Fin.cons a)
end CombX.PiF
end
section
set_option autoImplicit false
namespace CombX.RDBins
open OblivRAM OblivCircuit CombX.Call CombX.RDLoop CombX.Place CombX.PiF CombX.RDUnif PerfORAM PerfORAM.Circ
variable {w : ℕ}
def bb (q : RDP) (j : ℕ) : ℕ := q.binA + q.st * j
def setRegs (q : RDP) (m : Mem w) : ℕ → (ℕ → Mem w) → Mem w
  | 0, _ => m
  | k + 1, R => merge (bb q k) q.st (setRegs q m k R) (R k)
def regOf (q : RDP) (m : Mem w) (j : ℕ) (y : Fin q.μ → Rec w 3) : Mem w :=
  writeRecs (view (bb q j) q.st m) 0 y
def withBins (q : RDP) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3) : Mem w :=
  setRegs q m q.B fun j => regOf q m j (y j)
def trT (τ : ℕ → OblivRAM.Trace) (a : ℕ) : ℕ → OblivRAM.Trace
  | 0 => []
  | k + 1 => τ a ++ trT τ (a + 1) k
end CombX.RDBins
end
section
set_option autoImplicit false
namespace CombX.FictBins
open OblivRAM OblivHT CombX.Roles CombX.RoleMem CombX.RDUnif CombX.RouteAll
variable {w n B μ : ℕ}
open Classical in
noncomputable def rinv {R : Type} (Ro : Fin n → R) (r : R) : Option (Fin n) :=
  if h : ∃ i, Ro i = r then some (Classical.choose h) else none
noncomputable def binX (Ro : Fin n → Role n B μ) (J : Fin n → Elem w) (j : Fin B) :
    Fin μ → OblivCircuit.Rec w 3 :=
  fun s => encElem ((rinv Ro (Sum.inl (j, s))).bind J)
end CombX.FictBins
end
section
set_option autoImplicit false
namespace CombX.FictRD
open OblivRAM OblivHT CombX.Compact CombX.Roles CombX.RDUnif CombX.RDBins CombX.FictBins CombX.PiF CombX.RDLoop
variable {w n : ℕ}
noncomputable def xN {B μ : ℕ} (Ro : Fin n → Role n B μ) (J : Fin n → Elem w) (j : ℕ) :
    Fin μ → OblivCircuit.Rec w 3 :=
  if hj : j < B then binX Ro J ⟨j, hj⟩ else fun _ => encElem none
end CombX.FictRD
end
section
set_option autoImplicit false
namespace CombX.BuildPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Loop
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
abbrev Res (w : ℕ) := Regs w 960 × Mem w × Trace
def dRes : Res w := (fun _ => Word.zero w, fun _ => Word.zero w, [])
noncomputable def nfLaw {X : Type} (d : X) (p : PMF (Option X)) : PMF X := p.map (fun o => o.getD d)
structure BLP (w : ℕ) where
  B : ℕ
  M : Machine w 960
  bA : ℕ
  st : ℕ
  fu : ℕ
  W : Regs w 960
  C : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  pe : ℕ
def binCall (q : BLP w) (j : ℕ) : CallS w :=
  ⟨q.M, q.bA + q.st * j, q.st, q.C, fun r => setPc r q.p2⟩
def ctlBL (q : BLP w) (r : Regs w 990) : Op w 990 :=
  if pcv r = q.p0 then
    (if (r iR).val < q.B then .sample 1 Nat.one_pos (fun _ => winS r q.W q.p1)
     else .sample 1 Nat.one_pos (fun _ => setT r q.pe 0 (Word.zero w) (Word.zero w) (Word.zero w)
       (Word.zero w)))
  else if pcv r = q.p2 then
    .sample 1 Nat.one_pos (fun _ => setT r q.p0 ((r iR).val + 1) (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w))
  else .halt
def memF (q : BLP w) : ℕ → Mem w → List (Res w) → Mem w
  | _, m, [] => m
  | k, m, x :: h => memF q (k + 1) (merge (q.bA + q.st * k) q.st m x.2.1) h
def baseB (r0 : Regs w 990) (h : List (Res w)) : Regs w 990 := h.foldl (fun r x => ext r x.1) r0
def cnB (c0 : ℕ) (h : List (Res w)) : ℕ := c0 + (h.map fun x => x.2.2.length).sum
noncomputable def κB (q : BLP w) (O : Oracle w) (m : Mem w) (h : List (Res w)) : PMF (Res w) :=
  nfLaw dRes (q.M.run O q.fu q.W (view (q.bA + q.st * h.length) q.st (memF q 0 m h)))
def τB (q : BLP w) (h : List (Res w)) (x : Res w) : Trace := relT (q.bA + q.st * h.length) x.2.2
def fuB (q : BLP w) : ℕ := 1 + (q.fu + 1 + 1)
end CombX.BuildPh
end
section
set_option autoImplicit false
namespace CombX.CopyORP
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
def cpGate (s d : ℕ) (h : s ≠ d) : Gate (Word w) where
  k := 2
  addr := ![s, d]
  addr_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ _ => v 0
def cpL (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) : List ℕ → Circuit (Word w)
  | [] => []
  | i :: l => cpGate (src i) (dst i) (h i) :: cpL src dst h l
def cpC (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) : Circuit (Word w) :=
  cpL src dst h (List.range N)
def fG (d m3 : ℕ) (a : ℕ) : ℕ := if a < m3 then a else a + d
theorem fG_inj (d m3 : ℕ) : Function.Injective (fG d m3) := by
  intro a b h; unfold fG at h; split_ifs at h <;> omega
def bsz (m : ℕ) : ℕ := 2 ^ 1003 * 3 * m * (Nat.clog 2 m + 1)
theorem orp_ex (hORP : ORPStmt) (w m : ℕ) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 * bsz m ∧ (∀ g ∈ c, ∀ i, g.addr i < 3 * m + bsz m) ∧
      (m < 2 ^ w → ∀ mem : ℕ → Word w,
        (∀ a, 3 * m ≤ a → a < 3 * m + bsz m → mem a = Word.zero w) →
        (PMF.uniformOfFintype c.Tape).map (fun t => c.run t mem) =
          (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
            (fun π : Equiv.Perm (Fin m) => writeRecs mem 0 (readRecs w 3 m 0 mem ∘ ⇑π))) := by
  by_cases hn : m < 2 ^ w
  · obtain ⟨c, h1, h2, h3, h4, h5⟩ := orp_phase hORP w 3 m 0 (by norm_num) hn
    refine ⟨c, h1, h2, h3, fun g hg i => ?_, fun _ mem hz => h5 mem (fun a h h' => hz a
      (by simpa using h) (by simpa [bsz] using h'))⟩
    have := (h4 g hg i).2; simpa [bsz] using this
  · exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, by simp [Circuit.cost],
      fun _ h => by simp at h, fun h => absurd h hn⟩
noncomputable def cORP (hORP : ORPStmt) (w m : ℕ) : Circuit (Word w) :=
  CombX.Prune0.prune (Classical.choose (orp_ex hORP w m))
noncomputable def orpG (hORP : ORPStmt) (w m d : ℕ) : Circuit (Word w) :=
  renC (cORP hORP w m) (fG d (3 * m)) (fG_inj d (3 * m))
end CombX.CopyORP
end
section
set_option autoImplicit false
namespace CombX.StashPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.CopyORP SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
noncomputable def cpOut (src dst : ℕ → ℕ) (N : ℕ) (V : ℕ → Word w) : ℕ → Word w := by
  classical
  exact fun a => if h : ∃ i, i < N ∧ dst i = a then V (src (Nat.find h)) else V a
end CombX.StashPh
end
section
set_option autoImplicit false
namespace CombX.BuildG
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
structure BG (w : ℕ) where
  q : RL
  m : ℕ
  hORP : ORPStmt
  C : ℕ
  SpP : ℕ
  MP : Machine w 960
  fuP : ℕ
  MB : Machine w 960
  fuBn : ℕ
  MC : Machine w 960
  SpC : ℕ
  fuC : ℕ
  srcI : ℕ → ℕ
  dstI : ℕ → ℕ
  hI : ∀ i, srcI i ≠ dstI i
  NI : ℕ
  SpI : ℕ
  srcE : ℕ → ℕ
  dstE : ℕ → ℕ
  hE : ∀ i, srcE i ≠ dstE i
  NE : ℕ
  SpE : ℕ
def Wb : Regs w 960 := setIn (fun _ => Word.zero w) buildCmd
namespace BG
variable (g : BG w)
def bC : ℕ := g.q.ovA + g.SpP
def zA : ℕ := 3 * g.q.n + 6 * g.m
noncomputable def cT : CallS w := ⟨embedR (ccTC w g.q.n), g.q.ovA, g.SpP, g.C, fun r => setPc r 150⟩
def qRD : RDP := ⟨g.q.B, g.q.μ, g.q.binA, g.q.st, g.C⟩
def cP : CallS w := ⟨g.MP, g.q.ovA, g.SpP, g.C, fun r => setPc r 170⟩
def qBL : BLP w := ⟨g.q.B, g.MB, g.q.binA, g.q.st, g.fuBn, Wb, g.C, 170, 171, 172, 180⟩
noncomputable def cI : CallS w :=
  ⟨embedR (cpC g.srcI g.dstI g.hI g.NI), g.q.binA, g.SpI, g.C, fun r => setPc r 190⟩
def cC : CallS w := ⟨g.MC, g.bC, g.SpC, g.C, fun r => setPc r 200⟩
noncomputable def cE : CallS w :=
  ⟨embedR (cpC g.srcE g.dstE g.hE g.NE), 3 * g.q.n, g.SpE, g.C, fun r => setPc r 220⟩
noncomputable def o1 : Circuit (Word w) := orpG g.hORP w g.m (3 * g.m)
noncomputable def o2 : Circuit (Word w) := orpG g.hORP w g.m 0
noncomputable def cO1 : CallS w :=
  ⟨embedR g.o1, 3 * g.q.n, 6 * g.m + bsz g.m, g.C, fun r => setPc r 230⟩
noncomputable def cO2 : CallS w :=
  ⟨embedR g.o2, 3 * g.q.n + 3 * g.m, 3 * g.m + bsz g.m, g.C, fun r => setPc r 240⟩
end BG
def entO (r : Regs w 990) (W : Regs w 960) (pc1 : ℕ) : Op w 990 :=
  .sample 1 Nat.one_pos (fun _ => winS r W pc1)
noncomputable def ctlG (g : BG w) (r : Regs w 990) : Op w 990 :=
  if 100 ≤ pcv r ∧ pcv r ≤ 106 then ctlA g.q.qA r
  else if 110 ≤ pcv r ∧ pcv r ≤ 113 then CombX.Samp.ctlS g.q.qS r
  else if 120 ≤ pcv r ∧ pcv r ≤ 131 then CombX.RouteB.ctlB g.q.qB r
  else if pcv r = 140 then entO r (fun _ => Word.zero w) 141
  else if pcv r = 150 ∨ pcv r = 152 then ctlRD g.qRD r
  else if pcv r = 160 then entO r Wb 161
  else if pcv r = 170 ∨ pcv r = 172 then ctlBL g.qBL r
  else if pcv r = 180 then entO r (fun _ => Word.zero w) 181
  else if pcv r = 190 then entO r Wb 191
  else if pcv r = 200 then entO r (fun _ => Word.zero w) 201
  else if pcv r = 220 then entO r (fun _ => Word.zero w) 221
  else if pcv r = 230 then entO r (fun _ => Word.zero w) 231
  else if pcv r = 240 then .sample 1 Nat.one_pos (fun _ => fin r)
  else .sample 1 Nat.one_pos (fun _ => r)
noncomputable def selG (g : BG w) (r : Regs w 990) : Option (CallS w) :=
  if pcv r = 141 then some g.cT
  else if pcv r = 151 then (if (r iR).val < g.q.B then some (rdCall g.qRD (r iR).val) else none)
  else if pcv r = 161 then some g.cP
  else if pcv r = 171 then (if (r iR).val < g.q.B then some (binCall g.qBL (r iR).val) else none)
  else if pcv r = 181 then some g.cI
  else if pcv r = 191 then some g.cC
  else if pcv r = 201 then some g.cE
  else if pcv r = 221 then some g.cO1
  else if pcv r = 231 then some g.cO2
  else none
structure BCtl (g : BG w) (P : Regs w 990 → Option (CallS w)) (ctl0 : Regs w 990 → Op w 990)
    (Cm : Regs w 990 → ℕ) (Sm : ℕ) : Prop where
  hw : 16 ≤ w
  hP : CtlDep P
  sel : ∀ s, 100 ≤ pcv s → pcv s ≤ 240 → P s = selG g s
  ctl : ∀ s, 100 ≤ pcv s → pcv s ≤ 240 → selG g s = none → ctl0 s = ctlG g s
  halt : ∀ s, dn s = true → P s = none ∧ ctl0 s = .halt
  entry : ∀ s, pcv s = 0 → dn s = false → s 0 = Word.zero w → P s = none ∧
    ctl0 s = .sample 1 Nat.one_pos (fun _ => setT s 100 0 (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w))
  hCm : ∀ s, 100 ≤ pcv s → pcv s ≤ 131 → 18 * g.q.n + g.q.B ≤ Cm s
  hSm : g.q.top ≤ Sm
structure BGOK (g : BG w) : Prop where
  hC : g.C < 2 ^ w * 2 ^ w
  hmw : g.m < 2 ^ w
  hl1 : g.o1.length < 2 ^ w * 2 ^ w
  hl2 : g.o2.length < 2 ^ w * 2 ^ w
  hW0 : g.q.W0 = g.zA + bsz g.m
  hnw : g.q.n < 2 ^ w
  hBw : g.q.B < 2 ^ w
  hnK : g.q.nK < 2 ^ w
  hst : 3 * g.q.μ ≤ g.q.st
  hlT : (ccTC w g.q.n).length < 2 ^ w * 2 ^ w
  hSpT : 3 * g.q.n + (cTC w g.q.n).cost ≤ g.SpP
  hlRD : (ccRD w g.q.μ).length < 2 ^ w * 2 ^ w
  hSpRD : 3 * g.q.μ + (cRD w g.q.μ).cost ≤ g.q.st
  hdsI : ∀ i < g.NI, ∀ j < g.NI, g.dstI i ≠ g.srcI j
  hinjI : ∀ i < g.NI, ∀ j < g.NI, g.dstI i = g.dstI j → i = j
  hNI : g.NI < 2 ^ w * 2 ^ w
  hsdI : ∀ i < g.NI, g.srcI i < g.SpI ∧ g.dstI i < g.SpI
  hdsE : ∀ i < g.NE, ∀ j < g.NE, g.dstE i ≠ g.srcE j
  hinjE : ∀ i < g.NE, ∀ j < g.NE, g.dstE i = g.dstE j → i = j
  hNE : g.NE < 2 ^ w * 2 ^ w
  hsdE : ∀ i < g.NE, g.srcE i < g.SpE ∧ g.dstE i < g.SpE
  hEz : ∀ i < g.NE, g.dstE i < 6 * g.m
  hrw : 18 * g.q.n + g.q.B + 1 < 2 ^ w * 2 ^ w
def sA (r : Regs w 990) (pc cn : ℕ) : Regs w 990 :=
  aS r pc 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn
abbrev R3 (w : ℕ) := Regs w 990 × Mem w × Trace
def addT (t : Trace) (x : R3 w) : R3 w := (x.1, x.2.1, t ++ x.2.2)
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
def finS (r : Regs w 990) (cn : ℕ) : Regs w 990 := setCnt (fin (sA r 240 cn)) 0
noncomputable def Λ240 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  PMF.pure (finS r cn, mem, [])
noncomputable def mO (b Sp m : ℕ) (mem : Mem w) (π : Equiv.Perm (Fin m)) : Mem w :=
  merge b Sp mem (writeRecs (view b Sp mem) 0 (readRecs w 3 m 0 (view b Sp mem) ∘ ⇑π))
noncomputable def Λ230 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π =>
    (Λ240 (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.o2.length)) (cn + 2 * g.o2.cost)
      (mO (3 * g.q.n + 3 * g.m) (3 * g.m + bsz g.m) g.m mem π)).map
      (addT (relT (3 * g.q.n + 3 * g.m) (circTrace g.o2)))
noncomputable def F230 (g : BG w) : ℕ := 1 + ((2 * g.o2.cost + 2 * g.o2.length + 1) + 1 + 2)
noncomputable def Λ220 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π =>
    (Λ230 g (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length)) (cn + 2 * g.o1.cost)
      (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m mem π)).map
      (addT (relT (3 * g.q.n) (circTrace g.o1)))
noncomputable def F220 (g : BG w) : ℕ := 1 + ((2 * g.o1.cost + 2 * g.o1.length + 1) + 1 + F230 g)
noncomputable def mCp (src dst : ℕ → ℕ) (N b Sp : ℕ) (mem : Mem w) : Mem w :=
  merge b Sp mem (cpOut src dst N (view b Sp mem))
noncomputable def Λ200 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ220 g (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE)) (cn + 2 * (2 * g.NE))
    (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem)).map
    (addT (relT (3 * g.q.n) (circTrace (cpC (w := w) g.srcE g.dstE g.hE g.NE))))
noncomputable def F200 (g : BG w) : ℕ := 1 + ((2 * (2 * g.NE) + 2 * g.NE + 1) + 1 + F220 g)
noncomputable def K200 (g : BG w) : ℕ := 2 * (2 * g.NE) + 2 * g.o1.cost + 2 * g.o2.cost
noncomputable def runC (O : Oracle w) (g : BG w) (mem : Mem w) : PMF (Option (Res w)) :=
  g.MC.run O g.fuC Wb (view g.bC g.SpC mem)
def G190 (O : Oracle w) (g : BG w) (cn : ℕ) (mem : Mem w) : Prop :=
  none ∉ (runC O g mem).support ∧
  ∀ x : Res w, some x ∈ (runC O g mem).support →
    (∀ e ∈ x.2.2, e.2 < g.SpC) ∧ cn + x.2.2.length + K200 g ≤ g.C
noncomputable def Λ190 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (nfLaw dRes (runC O g mem)).bind fun x =>
    (Λ200 g (ext r x.1) (cn + x.2.2.length) (merge g.bC g.SpC mem x.2.1)).map
      (addT (relT g.bC x.2.2))
noncomputable def F190 (g : BG w) : ℕ := 1 + (g.fuC + 1 + F200 g)
def G180 (O : Oracle w) (g : BG w) (cn : ℕ) (mem : Mem w) : Prop :=
  cn + 2 * (2 * g.NI) ≤ g.C ∧
  G190 O g (cn + 2 * (2 * g.NI)) (mCp g.srcI g.dstI g.NI g.q.binA g.SpI mem)
noncomputable def Λ180 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ190 O g (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) (cn + 2 * (2 * g.NI))
    (mCp g.srcI g.dstI g.NI g.q.binA g.SpI mem)).map
    (addT (relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI))))
noncomputable def F180 (g : BG w) : ℕ := 1 + ((2 * (2 * g.NI) + 2 * g.NI + 1) + 1 + F190 g)
noncomputable def F170 (g : BG w) : ℕ := g.qBL.B * fuB g.qBL + (1 + F180 g)
noncomputable def F160 (g : BG w) : ℕ := 1 + (g.fuP + 1 + F170 g)
noncomputable def KRD (g : BG w) : ℕ := g.qRD.B * (2 * (ccRD w g.qRD.μ).cost)
noncomputable def F150 (g : BG w) : ℕ := g.qRD.B * fuRD w g.qRD.μ + (1 + F160 g)
noncomputable def mT (g : BG w) (mem : Mem w) : Mem w :=
  merge g.q.ovA g.SpP mem (writeRecs (view g.q.ovA g.SpP mem) 0
    (readRecs w 3 g.q.n 0 (view g.q.ovA g.SpP mem) ∘
      σTC w g.q.n (mks (readRecs w 3 g.q.n 0 (view g.q.ovA g.SpP mem)))))
noncomputable def F140 (g : BG w) : ℕ :=
  1 + ((2 * (ccTC w g.q.n).cost + 2 * (ccTC w g.q.n).length + 1) + 1 + F150 g)
def c1 (g : BG w) : ℕ := 0 + 6 * g.q.n + g.q.B + 12 * g.q.n
noncomputable def F100 (g : BG w) : ℕ :=
  (g.q.n * 7 + 1) + (1 + (g.q.B * 2 + (1 + ((g.q.n * 12 + 1) + F140 g))))
end tails
end CombX.BuildG
end
section
set_option autoImplicit false
namespace CombX.PreSub
open OblivRAM OblivHT CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable abbrev RoJ : Fin g.q.n → Role g.q.n g.q.B g.q.μ :=
  rho (Lf t) β (fun p _ => hβ p) ∘ ⇑π.symm
noncomputable abbrev mTJ : Mem w := mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t)
noncomputable def ovE (μ : ℕ) (L β : ℕ → ℕ) {n : ℕ} (I : Fin n → Elem w) (p : Fin n) : Elem w :=
  if kp μ L β p then none else I p
noncomputable def pileI {n : ℕ} (N : ℕ) (hN : N ≤ n) (e : Fin n → Elem w) : Fin N → Elem w :=
  fun q => e (σTC w n (mks (fun p => encElem (e p))) ⟨q.val, lt_of_lt_of_le q.2 hN⟩)
end CombX.PreSub
end
section
set_option autoImplicit false
namespace CombX.Junk
open OblivRAM OblivRAMLib CombX.Call
variable {w K : ℕ}
noncomputable def ovJ (A : ℕ → Prop) (X m : Mem w) : Mem w := by
  classical exact fun a => if A a then X a else m a
end CombX.Junk
end
section
set_option autoImplicit false
namespace CombX.Coarse
open OblivRAM OblivHT CombX.Call CombX.RouteAll CombX.RouteB CombX.RoleMem CombX.Roles CombX.FictBins
variable {w : ℕ}
def coarse {n B μ : ℕ} (r : Role n B μ) : Fin B ⊕ Fin n :=
  match r with
  | Sum.inl (j, _) => Sum.inl j
  | Sum.inr q => Sum.inr q
open CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictRD CombX.PreSub PerfORAM
open OblivCircuit (Rec readRecs)
noncomputable def Zm (g : BG w) (m : Mem w) : Mem w :=
  CombX.Junk.ovJ (fun a => a < 3 * g.q.n) (fun _ => Word.zero w) m
section canon
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable def πc (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) : Equiv.Perm (Fin g.q.n) := by
  classical
  exact if h : ∃ π, (fun i => coarse (RoJ g β hβ π t i)) = c then Classical.choose h else 1
noncomputable def mC (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) : Mem w :=
  Zm g (mTJ g β J (πc g β hβ t (fun i => coarse (Ro i))) t)
end canon
end CombX.Coarse
end
section
set_option autoImplicit false
namespace CombX.Canon
open OblivCircuit PerfORAM PerfORAM.Circ CombX.CopyORP CombX.StashPh
open OblivHT (encElem decElem)
variable {w : ℕ}
def canR (v : Fin 3 → OblivRAM.Word w) : Fin 3 → OblivRAM.Word w := encElem (decElem v)
def cnGate (a : ℕ) : Gate (Word w) where
  k := 3
  addr := ![a, a + 1, a + 2]
  addr_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => canR v
def cnL (d : ℕ) : List ℕ → Circuit (Word w)
  | [] => []
  | j :: l => cnGate (d + 3 * j) :: cnL d l
def cnC (d N : ℕ) : Circuit (Word w) := cnL d (List.range N)
def cpK (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) : Circuit (Word w) :=
  cpC src dst h NA ++ cnC d N
end CombX.Canon
end
section
set_option autoImplicit false
namespace CombX.ExtG
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
def We : Regs w 960 := setIn (fun _ => Word.zero w) extractCmd
structure EG (w : ℕ) where
  g : BG w
  fuPe : ℕ
  fuBe : ℕ
  fuCe : ℕ
  XA : ℕ
  NT : ℕ
  SpX : ℕ
  srcA : ℕ → ℕ
  dstA : ℕ → ℕ
  hA : ∀ i, srcA i ≠ dstA i
  NA : ℕ
  SpA : ℕ
  srcO : ℕ → ℕ
  dstO : ℕ → ℕ
  hO : ∀ i, srcO i ≠ dstO i
  NO : ℕ
  SpO : ℕ
namespace EG
variable (e : EG w)
def cPE : CallS w := ⟨e.g.MP, e.g.q.ovA, e.g.SpP, e.g.C, fun r => setPc r 310⟩
def qBE : BLP w := ⟨e.g.q.B, e.g.MB, e.g.q.binA, e.g.q.st, e.fuBe, We, e.g.C, 310, 311, 312, 320⟩
def cCE : CallS w := ⟨e.g.MC, e.g.bC, e.g.SpC, e.g.C, fun r => setPc r 330⟩
def cAK : Circ w := Canon.cpK e.srcA e.dstA e.hA e.NA (e.XA - e.g.q.binA) e.NT
noncomputable def cA : CallS w :=
  ⟨embedR e.cAK, e.g.q.binA, e.SpA, e.g.C, fun r => setPc r 340⟩
noncomputable def cTE : CallS w := ⟨embedR (ccTC w e.NT), e.XA, e.SpX, e.g.C, fun r => setPc r 350⟩
noncomputable def cRE : CallS w :=
  ⟨embedR (ccRD w e.g.q.n), e.XA, e.SpX, e.g.C, fun r => setPc r 360⟩
noncomputable def cOut : CallS w :=
  ⟨embedR (cpC e.srcO e.dstO e.hO e.NO), 0, e.SpO, e.g.C, fun r => setPc r 370⟩
end EG
noncomputable def ctlE (e : EG w) (r : Regs w 990) : Op w 990 :=
  if pcv r = 300 then entO r We 301
  else if pcv r = 310 ∨ pcv r = 312 then ctlBL e.qBE r
  else if pcv r = 320 then entO r We 321
  else if pcv r = 330 then entO r (fun _ => Word.zero w) 331
  else if pcv r = 340 then entO r (fun _ => Word.zero w) 341
  else if pcv r = 350 then entO r (fun _ => Word.zero w) 351
  else if pcv r = 360 then entO r (fun _ => Word.zero w) 361
  else if pcv r = 370 then .sample 1 Nat.one_pos (fun _ => fin r)
  else .sample 1 Nat.one_pos (fun _ => r)
noncomputable def selE (e : EG w) (r : Regs w 990) : Option (CallS w) :=
  if pcv r = 301 then some e.cPE
  else if pcv r = 311 then
    (if (r iR).val < e.g.q.B then some (binCall e.qBE (r iR).val) else none)
  else if pcv r = 321 then some e.cCE
  else if pcv r = 331 then some e.cA
  else if pcv r = 341 then some e.cTE
  else if pcv r = 351 then some e.cRE
  else if pcv r = 361 then some e.cOut
  else none
structure ECtl (e : EG w) (P : Regs w 990 → Option (CallS w)) (ctl0 : Regs w 990 → Op w 990) :
    Prop where
  hw : 16 ≤ w
  hP : CtlDep P
  sel : ∀ s, 300 ≤ pcv s → pcv s ≤ 370 → P s = selE e s
  ctl : ∀ s, 300 ≤ pcv s → pcv s ≤ 370 → selE e s = none → ctl0 s = ctlE e s
  halt : ∀ s, dn s = true → P s = none ∧ ctl0 s = .halt
  entry : ∀ s, pcv s = 0 → dn s = false → s 0 = wd w 2 → P s = none ∧
    ctl0 s = .sample 1 Nat.one_pos (fun _ => setT s 300 0 (Word.zero w) (Word.zero w)
      (Word.zero w) (Word.zero w))
structure EGOK (e : EG w) : Prop where
  hC : e.g.C < 2 ^ w * 2 ^ w
  hBw : e.g.q.B < 2 ^ w
  hNT : e.NT < 2 ^ w
  hlT : (ccTC w e.NT).length < 2 ^ w * 2 ^ w
  hSpT : 3 * e.NT + (cTC w e.NT).cost ≤ e.SpX
  hlR : (ccRD w e.g.q.n).length < 2 ^ w * 2 ^ w
  hSpR : 3 * e.g.q.n + (cRD w e.g.q.n).cost ≤ e.SpX
  hdsA : ∀ i < e.NA, ∀ j < e.NA, e.dstA i ≠ e.srcA j
  hinjA : ∀ i < e.NA, ∀ j < e.NA, e.dstA i = e.dstA j → i = j
  hNA : e.NA < 2 ^ w * 2 ^ w
  hsdA : ∀ i < e.NA, e.srcA i < e.SpA ∧ e.dstA i < e.SpA
  hdA : ∀ i < e.NA, e.g.q.binA + e.dstA i < e.XA + 3 * e.NT
  hdsO : ∀ i < e.NO, ∀ j < e.NO, e.dstO i ≠ e.srcO j
  hinjO : ∀ i < e.NO, ∀ j < e.NO, e.dstO i = e.dstO j → i = j
  hNO : e.NO < 2 ^ w * 2 ^ w
  hsdO : ∀ i < e.NO, e.srcO i < e.SpO ∧ e.dstO i < e.SpO
  hXA : e.g.bC + e.g.SpC ≤ e.XA
  hbX : e.g.q.binA ≤ e.XA
  hXS : e.XA - e.g.q.binA + 3 * e.NT ≤ e.SpA
  hNAT : e.NA + e.NT < 2 ^ w * 2 ^ w
def ZX (e : EG w) (mem : Mem w) : Prop :=
  ∀ a, 3 * e.NT ≤ a → a < e.SpX → mem (e.XA + a) = Word.zero w
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (e : EG w) (hc : ECtl e P ctl0)
  (he : EGOK e)
def F360 (e : EG w) : ℕ := 1 + ((2 * (2 * e.NO) + 2 * e.NO + 1) + 1 + 2)
noncomputable def KRE (e : EG w) : ℕ := 2 * (ccRD w e.g.q.n).cost
noncomputable def F350 (e : EG w) : ℕ :=
  1 + ((2 * (ccRD w e.g.q.n).cost + 2 * (ccRD w e.g.q.n).length + 1) + 1 + F360 e)
noncomputable def KTE (e : EG w) : ℕ := 2 * (ccTC w e.NT).cost
noncomputable def F340 (e : EG w) : ℕ :=
  1 + ((2 * (ccTC w e.NT).cost + 2 * (ccTC w e.NT).length + 1) + 1 + F350 e)
noncomputable def K340 (e : EG w) : ℕ := KTE e + KRE e + 2 * (2 * e.NO)
noncomputable def F330 (e : EG w) : ℕ :=
  1 + ((2 * (2 * e.NA + 3 * e.NT) + 2 * (e.NA + e.NT) + 1) + 1 + F340 e)
noncomputable def K330 (e : EG w) : ℕ := 2 * (2 * e.NA + 3 * e.NT) + K340 e
noncomputable def runCE (O : Oracle w) (e : EG w) (mem : Mem w) : PMF (Option (Res w)) :=
  e.g.MC.run O e.fuCe We (view e.g.bC e.g.SpC mem)
def G320 (O : Oracle w) (e : EG w) (cn : ℕ) (mem : Mem w) : Prop :=
  none ∉ (runCE O e mem).support ∧
  ∀ x : Res w, some x ∈ (runCE O e mem).support →
    (∀ a ∈ x.2.2, a.2 < e.g.SpC) ∧ cn + x.2.2.length + K330 e ≤ e.g.C
noncomputable def F320 (e : EG w) : ℕ := 1 + (e.fuCe + 1 + F330 e)
noncomputable def runBE (O : Oracle w) (e : EG w) (mem : Mem w) (h : List (Res w)) :
    PMF (Option (Res w)) :=
  e.g.MB.run O e.fuBe We (view (e.g.q.binA + e.g.q.st * h.length) e.g.q.st (memF e.qBE 0 mem h))
def BinInvE (O : Oracle w) (e : EG w) (cn : ℕ) (mem : Mem w) (R : List (Res w) → Prop) : Prop :=
  R [] ∧ ∀ h, R h → h.length < e.g.q.B →
    none ∉ (runBE O e mem h).support ∧ cnB cn h < e.g.C ∧
    ∀ x : Res w, some x ∈ (runBE O e mem h).support →
      (∀ a ∈ x.2.2, a.2 < e.g.q.st) ∧ cnB cn h + x.2.2.length < e.g.C ∧ R (h ++ [x])
def G310 (O : Oracle w) (e : EG w) (cn : ℕ) (mem : Mem w) : Prop :=
  (∃ R, BinInvE O e cn mem R) ∧
  ∀ p ∈ (loopLaw (κB e.qBE O mem) (τB e.qBE) e.g.q.B []).support,
    cnB cn p.1 + 1 < 2 ^ w * 2 ^ w ∧ G320 O e (cnB cn p.1) (memF e.qBE 0 mem p.1)
noncomputable def F310 (e : EG w) : ℕ := e.qBE.B * fuB e.qBE + (1 + F320 e)
noncomputable def runPE (O : Oracle w) (e : EG w) (mem : Mem w) : PMF (Option (Res w)) :=
  e.g.MP.run O e.fuPe We (view e.g.q.ovA e.g.SpP mem)
def G300 (O : Oracle w) (e : EG w) (cn : ℕ) (mem : Mem w) : Prop :=
  none ∉ (runPE O e mem).support ∧
  ∀ x : Res w, some x ∈ (runPE O e mem).support →
    (∀ a ∈ x.2.2, a.2 < e.g.SpP) ∧ cn + x.2.2.length ≤ e.g.C ∧
    G310 O e (cn + x.2.2.length) (merge e.g.q.ovA e.g.SpP mem x.2.1)
noncomputable def F300 (e : EG w) : ℕ := 1 + (e.fuPe + 1 + F310 e)
end tails
end CombX.ExtG
end
section
set_option autoImplicit false
namespace CombX.SubIn
open OblivRAM OblivHT CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
section real
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B)
noncomputable def Xb (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j : Fin g.q.B) : Fin g.q.μ → Elem w :=
  fun s => (rinv Ro (Sum.inl (j, s))).bind J
end real
end CombX.SubIn
end
section
set_option autoImplicit false
namespace CombX.Junk2
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Junk
variable {w K n : ℕ}
noncomputable def postB (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (r1 : Regs w K) (mem1 : Mem w) (tb : Trace) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  let S₁ := readArrAt (3 * n) m₁ mem1
  let S₂ := readArrAt (3 * n + 3 * m₁) m₂ mem1
  (realLookupsX M fuel O a S₁ S₂ T r1 mem1 []).bind fun
    | none => PMF.pure none
    | some (r2, mem2, h) =>
      (M.run O fuel (setIn r2 extractCmd) mem2).map fun
        | none => none
        | some (_, mem3, te) => some (tb, S₁, S₂, h, readArr n mem3, te)
end CombX.Junk2
end
section
set_option autoImplicit false
namespace CombX.BinLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B)
noncomputable def memL (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) : Mem w :=
  merge g.q.ovA g.SpP (withBins g.qRD (mC g β hβ J t Ro) fun j =>
    if hj : j < g.qRD.B then xN Ro J j ∘ ⇑(ϖ ⟨j, hj⟩) else xN Ro J j) xP
noncomputable def KB (O : Oracle w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (h : List (Res w))
    (σ : Equiv.Perm (Fin g.qRD.μ)) : PMF (Res w) :=
  if hh : h.length < g.q.B then
    nfLaw dRes (g.MB.run O g.fuBn Wb (loadArr (Xb g J Ro ⟨h.length, hh⟩ ∘ ⇑σ)))
  else PMF.pure dRes
end lat
end CombX.BinLat
end
section
set_option autoImplicit false
namespace CombX.PileLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
noncomputable def tRD (g : BG w) : Trace :=
  trT (fun i => relT (g.qRD.binA + g.qRD.st * i) (circTrace (ccRD w g.qRD.μ))) 0 g.qRD.B
noncomputable def rB (g : BG w) (r : Regs w 990) : Regs w 990 :=
  if g.qRD.B = 0 then r else ext r (riRD w g.qRD.μ)
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable def pIn (π : Equiv.Perm (Fin g.q.n)) : Fin (g.q.n - g.q.nK) → Elem w :=
  pileI (g.q.n - g.q.nK) (Nat.sub_le _ _) (ovE g.q.μ (Lf t) β (J ∘ ⇑π))
end lat
end CombX.PileLat
end
section
namespace OblivRAMLib.CuckooHT
open OblivRAM OblivHT OblivRAMLib.TwoChoice OptBins
open OblivCircuit (uprob)
variable {w n : ℕ}
def GoodC (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) →
      asg i = none ∨ asg i = some (hsh j O k).1 ∨ asg i = some (hsh j O k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s
end OblivRAMLib.CuckooHT
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Retag
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def tagF (τ b : ℕ) (x : Fin 3 → Word w) : Fin 3 → Word w :=
  ![x 0, Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1), Word.ofNat w τ]
open OblivRAMLib2.SecX
end OblivRAMLib2.Retag
end
section
set_option autoImplicit false
namespace CombX.Fact0
open OblivRAMLib
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] {n : ℕ}
open Classical in
noncomputable def updM (q : Fin n → D) (O : D → X) (v : Fin n → X) : D → X :=
  fun d => if h : ∃ p, q p = d then v (Classical.choose h) else O d
end CombX.Fact0
end
section
set_option autoImplicit false
namespace CombX.BadG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag
open OblivCircuit (uprob)
variable {w : ℕ}
def tagS (τ b : ℕ) : Set (Fin 3 → Word w) :=
  {x | x 2 = Word.ofNat w τ ∧ (x 1 = Word.ofNat w b ∨ x 1 = Word.ofNat w (b + 1))}
open CombX.BuildG CombX.PileLat CombX.SubIn CombX.FictBins CombX.Roles
end CombX.BadG
end
section
set_option autoImplicit false
namespace CombX.CombSIn
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildPh CombX.BuildG CombX.StashPh CombX.SubIn CombX.FictBins CombX.Roles
variable {w : ℕ}
def srcC (μ mb st cOff B : ℕ) (i : ℕ) : ℕ :=
  if i < 3 * (B * mb) then st * (i / (3 * mb)) + 3 * μ + i % (3 * mb) else cOff + i + 1
def dstC (cOff : ℕ) (i : ℕ) : ℕ := cOff + i
theorem pos_of_fin {B mb : ℕ} (p : Fin (B * mb)) : 0 < mb :=
  Nat.pos_of_ne_zero fun h => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq p.2 (by rw [h, Nat.mul_zero]))
theorem div_lt_of_fin {B mb : ℕ} (p : Fin (B * mb)) : p.val / mb < B :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm _ _))
def combI {B mb : ℕ} (S : Fin B → Fin mb → Elem w) : Fin (B * mb) → Elem w :=
  fun p => S ⟨p.val / mb, div_lt_of_fin p⟩ ⟨p.val % mb, Nat.mod_lt _ (pos_of_fin p)⟩
open CombX.BadG OblivRAMLib2.Retag
open OblivCircuit (uprob)
end CombX.CombSIn
end
section
set_option autoImplicit false
namespace CombX.Real140Ge
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Ctl CombX.Look SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
section real
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable def r140 (g : BG w) (r : Regs w 990) : Regs w 990 :=
  ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w g.q.n).length)
end real
end CombX.Real140Ge
end
section
set_option autoImplicit false
namespace CombX.BinsLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.StashPh
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (O : Oracle w) (hG : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J Ro j))
noncomputable def stS (l : Λ) (σ : Equiv.Perm (Fin m)) (j : Fin g.q.B) : Fin m → Elem w :=
  placeArr (Xb g J Ro j) (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB O) (Xb g J Ro j)) l ∘ ⇑σ)
end bins
end CombX.BinsLat
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.CombBuild
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Ctl CombX.RouteAll CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.StashPh CombX.PileLat CombX.BinsLat CombX.Coarse CombX.PreSub CombX.RoleMem
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
structure CGeo (g : BG w) (mb cOff : ℕ) : Prop where
  hsrc : g.srcI = srcC g.q.μ mb g.q.st cOff g.q.B
  hdst : g.dstI = dstC cOff
  hNI : g.NI = 3 * (g.q.B * mb)
  hbC : g.bC = g.q.binA + cOff
  hst : 3 * g.q.μ + 3 * mb ≤ g.q.st
  hcO : g.q.st * g.q.B ≤ cOff
  hSpI : cOff + 3 * (g.q.B * mb) ≤ g.SpI
  hSpC : 3 * (g.q.B * mb) ≤ g.SpC
end CombX.CombBuild
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.ExpORP
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Ctl CombX.RouteAll CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.StashPh CombX.CombSIn
variable {w : ℕ}
noncomputable def tF (g : BG w) : Trace :=
  relT (3 * g.q.n) (circTrace (cpC (w := w) g.srcE g.dstE g.hE g.NE)) ++
    (relT (3 * g.q.n) (circTrace g.o1) ++ (relT (3 * g.q.n + 3 * g.m) (circTrace g.o2) ++ []))
structure EGeo (g : BG w) (pB cB : ℕ) : Prop where
  hNE : g.NE = 6 * g.m
  hdst : ∀ i < 6 * g.m, g.dstE i = i
  hsP : ∀ i < 3 * g.m, 3 * g.q.n + g.srcE i = pB + i
  hsC : ∀ i < 3 * g.m, 3 * g.q.n + g.srcE (3 * g.m + i) = cB + i
end CombX.ExpORP
end
section
set_option autoImplicit false
namespace CombX.GoodL
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
open Classical in
noncomputable def L160G (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (r : Regs w 990) (cn : ℕ) :
    PMF (Option (R3 w)) :=
  (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))).bind fun x =>
    ((loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
        (KB g J O (RoJ g β hβ π t) h)) (τB g.qBL) g.q.B []).bind fun p =>
      if G180 O g (cnB (cn + x.2.2.length) p.1)
          (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) p.1) then
        ((Λ180 O g (baseB (ext r x.1) p.1) (cnB (cn + x.2.2.length) p.1)
          (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) p.1)).map
            (addT p.2)).map some
      else PMF.pure none).map (Option.map (addT (relT g.q.ovA x.2.2)))
variable {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
end lat
end CombX.GoodL
end
section
set_option autoImplicit false
namespace CombX.Close140
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
section lat
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
noncomputable def LG140 (O : Oracle w) (r : Regs w 990) (cn : ℕ) (π : Equiv.Perm (Fin g.q.n)) :
    PMF (Option (R3 w)) :=
  ((L160G g β hβ J t O π (rB g (r140 g r)) (cn + 2 * (ccTC w g.q.n).cost + KRD g)).map
    (Option.map (addT (tRD g)))).map (Option.map (addT (relT g.q.ovA (circTrace (ccTC w g.q.n)))))
end lat
end CombX.Close140
end
section
set_option autoImplicit false
namespace CombX.Close140X
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140 SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
section avg
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC mC sC RepC StC tb teC LTC)
def Good140 (O' : Oracle w) (π : Equiv.Perm (Fin g.q.n)) : Prop :=
  OblivHTSpec.GoodC jP sP (HP O') (pIn g β J t π) ∧
    ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O') (Xb g J (RoJ g β hβ π t) j)
end avg
end CombX.Close140X
end
section
set_option autoImplicit false
namespace CombX.LkJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX CombX.Look
variable {w : ℕ}
section step
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def fL (fP fB fC : ℕ) : ℕ := 1 + (fP + 1 + (1 + (fB + 1 + (1 + (fC + 1 + 2)))))
include h
end step
end CombX.LkJunk
end
section
set_option autoImplicit false
namespace CombX.ExtJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
section laws
variable (O : Oracle w) (e : EG w) {a0 : ℕ}
structure Lay (e : EG w) (a0 : ℕ) : Prop where
  hov : a0 ≤ e.g.q.ovA
  hbin : a0 ≤ e.g.q.binA
  hbC : a0 ≤ e.g.bC
  hXA : a0 ≤ e.XA
  hsrc : ∀ i < e.NO, a0 ≤ e.srcO i
  hdst : ∀ i < e.NO, e.dstO i < e.SpO
  hcov : ∀ a < a0, ∃ i < e.NO, e.dstO i = a
end laws
end CombX.ExtJunk
end
section
set_option autoImplicit false
namespace CombX.PostJunk
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG
variable {w K n : ℕ}
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0) (e : EG w)
  (hc : ECtl e P ctl0) (he : EGOK e)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def QL (p : LkP w) (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (r : Regs w 990) (mem : Mem w) (_ : LHist w) : Prop :=
  pcv r = 0 ∧ cnt r = 0 ∧ ∃ (XP : Fin nP → Elem w) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w), LkInv p RepP RepB RepC O XP ℓ X XC mem
include h hc he
end comb
end CombX.PostJunk
end
section
set_option autoImplicit false
namespace CombX.PostQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG CombX.PostJunk CombX.BuildG
variable {w : ℕ}
noncomputable def Gpost {K n m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (tpre : Trace) :
    Option (Regs w K × Mem w × Trace) → PMF (Option (OutcomeX w n m₁ m₂))
  | none => PMF.pure none
  | some y => postB m₁ m₂ M fuel O a T y.1 y.2.1 (tpre ++ y.2.2)
section comb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0) (e : EG w)
  (hc : ECtl e P ctl0) (he : EGOK e)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def QP (p : LkP w) (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w) (e : EG w)
    (n m₁ m₂ : ℕ) (a : OblivHT.Adversary w n) (T fuel : ℕ) (y : Regs w 990 × Mem w × Trace) :
    Prop :=
  (∃ ℓ : Fin p.B → Fin LB → Option (Fin nB), QL p RepP RepB RepC O ℓ y.1 y.2.1 []) ∧
    ∀ x, some x ∈ (realLookupsX (gM P dn Cm Sm ctl0) fuel O a
        (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) T y.1 y.2.1 []).support →
      ZX e x.2.1 ∧ G300 O e (cnt x.1) x.2.1
end comb
end CombX.PostQ
end
section
set_option autoImplicit false
namespace CombX.HybPost
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG CombX.PostJunk CombX.BuildG CombX.PostQ CombX.Close140 CombX.Close140X CombX.Loop CombX.BuildPh
open scoped ENNReal
variable {w : ℕ}
section gen
variable {St C : Type}
noncomputable def lkSpec (κ : St → LHist w → PMF C)
    (τ : St → LHist w → C → Trace) (α : St → LHist w → C → Option (Word w))
    (υ : St → LHist w → C → St) : ℕ → St → LHist w → PMF (St × LHist w × List C)
  | 0, σ, h => PMF.pure (σ, h, [])
  | T + 1, σ, h => (κ σ h).bind fun c =>
      (lkSpec κ τ α υ T (υ σ h c) (h ++ [(α σ h c, τ σ h c)])).map
        fun x => (x.1, x.2.1, c :: x.2.2)
end gen
section inst
variable {nP jP nB jB nC jC : ℕ} (p : LkP w) (O : Oracle w)
  (HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) (HB : Oracle w → Word w → Bins jB)
  (HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC))
  (LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace) (LTB : Bins jB → Trace)
  (LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace)
  {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n)
abbrev StH (nP nB nC : ℕ) := (Fin nP → Elem w) × (Fin p.B → Fin nB → Elem w) × (Fin nC → Elem w)
abbrev CH (jP jB jC : ℕ) :=
  (Fin (2 ^ jP) × Fin (2 ^ jP)) × Fin p.B × Bins jB × (Fin (2 ^ jC) × Fin (2 ^ jC))
noncomputable def flPH (h : LHist w) : Bool := decide (cmdC S₁ S₂ (a.next h) = Word.zero w)
noncomputable def aPH (σ : StH (w := w) p nP nB nC) (h : LHist w) : Option (Word w) :=
  if flPH S₁ S₂ a h then none else idealAnswer σ.1 (some (cmdK (a.next h)))
noncomputable def flH (σ : StH (w := w) p nP nB nC) (h : LHist w) : Bool :=
  decide (cmdC S₁ S₂ (a.next h) = Word.zero w ∨ cmdC S₁ S₂ (a.next h) = wd w 2 ∨
    (aPH p S₁ S₂ a σ h).isSome = true)
noncomputable def κH (σ : StH (w := w) p nP nB nC) (h : LHist w) : PMF (CH (w := w) p jP jB jC) :=
  (lawU (flPH S₁ S₂ a h) (HP O (cmdK (a.next h)))).bind fun x =>
  (lawU (flH p S₁ S₂ a σ h) (ukey p O (cmdK (a.next h)))).bind fun u =>
  (lawU (flH p S₁ S₂ a σ h) (HB O (cmdK (a.next h)))).bind fun b =>
  (lawU (flH p S₁ S₂ a σ h) (HC O (cmdK (a.next h)))).bind fun c =>
    PMF.pure (x, u, b, c)
def τH (_ : StH (w := w) p nP nB nC) (_ : LHist w) (c : CH (w := w) p jP jB jC) : Trace :=
  relT p.bP (LTP c.1) ++ (relT (p.bB + c.2.1 * p.SpB) (LTB c.2.2.1) ++ relT p.bC (LTC c.2.2.2))
noncomputable def αH (σ : StH (w := w) p nP nB nC) (h : LHist w) (c : CH (w := w) p jP jB jC) :
    Option (Word w) :=
  combAnswer S₁ S₂ (a.next h) (ansL (aPH p S₁ S₂ a σ h)
    (if flH p S₁ S₂ a σ h then none else idealAnswer (σ.2.1 c.2.1) (some (cmdK (a.next h))))
    (if flH p S₁ S₂ a σ h then none else idealAnswer σ.2.2 (some (cmdK (a.next h)))))
noncomputable def υH (σ : StH (w := w) p nP nB nC) (h : LHist w) (c : CH (w := w) p jP jB jC) :
    StH (w := w) p nP nB nC :=
  (if flPH S₁ S₂ a h then σ.1 else unvisited σ.1 [some (cmdK (a.next h))],
    Function.update σ.2.1 c.2.1 (if flH p S₁ S₂ a σ h then σ.2.1 c.2.1
      else unvisited (σ.2.1 c.2.1) [some (cmdK (a.next h))]),
    if flH p S₁ S₂ a σ h then σ.2.2 else unvisited σ.2.2 [some (cmdK (a.next h))])
end inst
end CombX.HybPost
end
section
set_option autoImplicit false
namespace CombX.OutM
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
variable {w : ℕ}
structure OG (w : ℕ) where
  p : LkP w
  e : EG w
  Cb : ℕ
  Cl : ℕ
  Ce : ℕ
  Sm : ℕ
noncomputable def PO (o : OG w) (r : Regs w 990) : Option (CallS w) :=
  if pcv r ≤ 15 then (if pcv r = 12 ∧ ¬ (r uR).val < o.p.B then none else lookP o.p r)
  else if 100 ≤ pcv r ∧ pcv r ≤ 240 then selG o.e.g r
  else if 300 ≤ pcv r ∧ pcv r ≤ 370 then selE o.e r
  else none
noncomputable def ctlO (o : OG w) (r : Regs w 990) : Op w 990 :=
  if dn r then .halt
  else if pcv r = 0 then
    (if r 0 = wd w 1 then lookCtl o.p r
     else if r 0 = Word.zero w then
       .sample 1 Nat.one_pos (fun _ => setT r 100 0 (Word.zero w) (Word.zero w) (Word.zero w)
         (Word.zero w))
     else if r 0 = wd w 2 then
       .sample 1 Nat.one_pos (fun _ => setT r 300 0 (Word.zero w) (Word.zero w) (Word.zero w)
         (Word.zero w))
     else stuck r)
  else if pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15 then lookCtl o.p r
  else if 100 ≤ pcv r ∧ pcv r ≤ 240 then ctlG o.e.g r
  else if 300 ≤ pcv r ∧ pcv r ≤ 370 then ctlE o.e r
  else stuck r
def cmPc (o : OG w) (pc : ℕ) : ℕ := if pc < 100 then o.Cl else if pc < 300 then o.Cb else o.Ce
def cmOf (o : OG w) (r : Regs w 990) : ℕ :=
  if pcv r = 0 then (if r 0 = wd w 1 then o.Cl else if r 0 = wd w 2 then o.Ce else o.Cb)
  else cmPc o (pcv r)
structure OGOK (o : OG w) : Prop where
  hw : 16 ≤ w
  hBw : o.p.B < 2 ^ w
  hClw : o.p.Cl < 2 ^ w * 2 ^ w
  hCb : o.Cb < 2 ^ w * 2 ^ w
  hCl : o.Cl < 2 ^ w * 2 ^ w
  hCe : o.Ce < 2 ^ w * 2 ^ w
  hpC : o.p.Cl ≤ o.Cl
  hgC : o.e.g.C ≤ o.Cb
  heC : o.e.g.C ≤ o.Ce
  hR : 18 * o.e.g.q.n + o.e.g.q.B ≤ o.Cb
  hTop : o.e.g.q.top ≤ o.Sm
  sP : o.p.bP + o.p.SpP ≤ o.Sm
  sB : o.p.bB + o.p.B * o.p.SpB ≤ o.Sm
  sC : o.p.bC + o.p.SpC ≤ o.Sm
  sT : o.e.g.q.ovA + o.e.g.SpP ≤ o.Sm
  sBins : o.e.g.q.binA + o.e.g.q.st * o.e.g.q.B ≤ o.Sm
  sI : o.e.g.q.binA + o.e.g.SpI ≤ o.Sm
  sCC : o.e.g.bC + o.e.g.SpC ≤ o.Sm
  sE : 3 * o.e.g.q.n + o.e.g.SpE ≤ o.Sm
  sO : 3 * o.e.g.q.n + (6 * o.e.g.m + bsz o.e.g.m) ≤ o.Sm
  sX : o.e.XA + o.e.SpX ≤ o.Sm
  sA : o.e.g.q.binA + o.e.SpA ≤ o.Sm
  sOut : o.e.SpO ≤ o.Sm
end CombX.OutM
end
section
set_option autoImplicit false
namespace CombX.CoarseGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat SmallX.EmbedR960 CombX.Wrap CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Real140Ge CombX.Close140
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
section lat
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
noncomputable def cvec (π : Equiv.Perm (Fin g.q.n)) : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n :=
  fun i => coarse (RoJ g β hβ π t i)
end lat
end CombX.CoarseGe
end
section
set_option autoImplicit false
namespace CombX.Close140C
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section sand
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
open Classical in
noncomputable def R140C {γ : Type} (Good : Equiv.Perm (Fin g.q.n) → Prop)
    (Oπ : Equiv.Perm (Fin g.q.n) → Oracle w) (Q : Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (G : Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ) (r : Regs w 990) (cn : ℕ) (z : γ) :
    ℝ≥0∞ :=
  ∑' π, (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))) π *
    ∑' y, (if Good π then LG140 g β hβ J t (Oπ π) r cn π (some y) else 0) *
      (if Q π y then G π (some y) z else 0)
end sand
end CombX.Close140C
end
section
set_option autoImplicit false
namespace CombX.Close140A
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
noncomputable def del140 (g : BG w) (sP s sC m : ℕ) : ℝ :=
  4 * ((sP + 1).factorial : ℝ) / (32 * ((g.q.n - g.q.nK : ℕ) : ℝ)) ^ (sP + 1) +
    g.q.B * (4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1)) +
    4 * ((sC + 1).factorial : ℝ) / (32 * ((g.q.B * m : ℕ) : ℝ)) ^ (sC + 1)
section close
variable (g : BG w) (hg : BGOK g) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (hc : BCtl g P ctl0 Cm Sm)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec g.MP (fun O => O ∘ tagF τP bP) g.fuP jP mP sP RepP StP tbP teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB (fun O => O ∘ tagF τB bB) g.fuBn jB m s L Λ act lay stp ν Z κE θ'
    Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC (fun O => O ∘ tagF τC bC) g.fuC jC mC sC RepC StC tb teC LTC)
noncomputable def Oc {A : Type} {N : ℕ} (q : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N →
    (Fin 3 → Word w)) (v : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N → Word w) (a : A)
    (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) : Oracle w :=
  CombX.Fact0.updM (q a c) O (v a c)
end close
end CombX.Close140A
end
section
set_option autoImplicit false
namespace CombX.Fact0I
open OblivRAM OblivHT OblivRAMLib CombX.RouteA CombX.Fact0 CombX.FictBins
variable {w : ℕ}
def rptI (q : RA) (J : Fin q.n → Elem w) (π : Equiv.Perm (Fin q.n)) (i : Fin q.n) :
    Fin 3 → Word w :=
  match J i with
  | none => ![CombX.Look.wd w (π.symm i).val, CombX.Look.wd w q.domD, CombX.Look.wd w q.tau]
  | some (k, _) => ![k, CombX.Look.wd w q.dom, CombX.Look.wd w q.tau]
def cW {B K : ℕ} (hBK : K * B = 2 ^ w) (b : Fin B) (u : Fin K) : Word w :=
  finCongr hBK (finProdFinEquiv (u, b))
end CombX.Fact0I
end
section
set_option autoImplicit false
namespace CombX.Outer140
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.RouteA CombX.RouteB CombX.Samp CombX.CoarseGe CombX.Fact0 CombX.Fact0I
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
open Classical in
noncomputable def bOf (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (t : List ℕ)
    (c : Fin g.q.B ⊕ Fin g.q.n) : Fin g.q.B :=
  match c with
  | Sum.inl j => j
  | Sum.inr q =>
    if h : ∃ p : Fin g.q.n, rho (μ := g.q.μ) (Lf t) β (fun p _ => hβ p) p = Sum.inr q then
      ⟨β (Classical.choose h).val, hβ _⟩
    else ⟨β 0, hβ 0⟩
noncomputable def qR (q : RA) (J : Fin q.n → Elem w) : Fin q.n → Fin 3 → Word w :=
  rptI q J 1
noncomputable def Wa (n B K nK : ℕ) [NeZero B] [NeZero K] :
    PMF ((Fin n → Fin B) × List ℕ × (Fin n → Fin K)) :=
  (PMF.uniformOfFintype (Fin n → Fin B)).bind fun βv =>
    (CombX.Mult.seqL B nK).bind fun t =>
      (PMF.uniformOfFintype (Fin n → Fin K)).map fun u => (βv, t, u)
section outer
open CombX.OutM CombX.PostQ CombX.Junk2 CombX.Look CombX.Ctl
noncomputable def βfun (g : BG w) (βv : Fin g.q.n → Fin g.q.B) : ℕ → ℕ :=
  fun p => if h : p < g.q.n then (βv ⟨p, h⟩).val else 0
theorem βfun_lt (g : BG w) (βv : Fin g.q.n → Fin g.q.B) (p : ℕ) : βfun g βv p < g.q.B := by
  unfold βfun; split_ifs
  · exact (βv _).2
  · exact g.q.hB
abbrev Lat (g : BG w) (K : ℕ) := (Fin g.q.n → Fin g.q.B) × List ℕ × (Fin g.q.n → Fin K)
noncomputable def OcD (g : BG w) (J : Fin g.q.n → Elem w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w)
    (a : Lat g K) (O : Oracle w) (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) : Oracle w :=
  CombX.Close140A.Oc g (fun (_ : Lat g K) _ => qR g.q.qA J)
    (fun (a : Lat g K) c i => cW hBK (bOf g (βfun g a.1) (βfun_lt g a.1) a.2.1 (c i)) (a.2.2 i)) a O c
def s0B : Regs w 990 := setIn (fun _ => Word.zero w) buildCmd
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
include hk hg
end outer
end CombX.Outer140
end
section
set_option autoImplicit false
namespace CombX.RealClose
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
section close
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
noncomputable def vD (g : BG w) {K : ℕ} (hBK : K * g.q.B = 2 ^ w) (a : Lat g K)
    (c : Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) (i : Fin g.q.n) : Word w :=
  cW hBK (bOf g (βfun g a.1) (βfun_lt g a.1) a.2.1 (c i)) (a.2.2 i)
end close
end CombX.RealClose
end
section
set_option autoImplicit false
namespace CombX.RealCloseQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
def GdL (g : BG w) {K : ℕ} (a : Lat g K) : Prop :=
  a.2.1 ∈ (CombX.Mult.seqL g.q.B g.q.nK).support ∧
    ∀ j < g.q.B, Lf a.2.1 j ≤ CombX.RouteA.cntL (βfun g a.1) g.q.n j ∧ Lf a.2.1 j ≤ g.q.μ
section close
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
def QcR (o : OG w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (m₁ m₂ : ℕ)
    (adv : OblivHT.Adversary w o.e.g.q.n) (T fuel : ℕ) {K : ℕ} (hBK : K * o.e.g.q.B = 2 ^ w)
    (a : Lat o.e.g K) (O : Oracle w) (c : Fin o.e.g.q.n → Fin o.e.g.q.B ⊕ Fin o.e.g.q.n) :
    R3 w → Prop :=
  QP (P := PO o) (Cm := cmOf o) (Sm := o.Sm) (ctl0 := ctlO o) o.p RepP RepB RepC
    (OcD o.e.g adv.input hBK a O c) o.e o.e.g.q.n m₁ m₂ adv T fuel
end close
end CombX.RealCloseQ
end
section
set_option autoImplicit false
namespace CombX.Load
open OblivCircuit OptBins OblivRAMLib
def GLoad {n n' B : ℕ} (μ' : ℕ) (β : Fin n → Fin B) (f : Fin n' → Fin B) : Prop :=
  ∀ j, load f j ≤ load β j ∧ load f j ≤ μ'
end CombX.Load
end
section
set_option autoImplicit false
namespace CombX.HybS
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
open Classical in
noncomputable def RA {A γ : Type} (g : BG w) (τP bP τB bB jP sP jB s : ℕ) (β : A → ℕ → ℕ)
    (hβ : ∀ a p, β a p < g.q.B) (J : Fin g.q.n → Elem w) (t : A → List ℕ)
    (r : A → Oracle w → Regs w 990) (cn : A → Oracle w → ℕ)
    {N : ℕ} (q : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N → (Fin 3 → Word w))
    (v : A → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Fin N → Word w)
    (Qc : A → Oracle w → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → R3 w → Prop)
    (Gc : A → Oracle w → (Fin g.q.n → Fin g.q.B ⊕ Fin g.q.n) → Option (R3 w) → PMF γ)
    (a : A) (O : Oracle w) (z : γ) : ℝ≥0∞ :=
  R140C g (β a) (hβ a) J (t a)
    (fun π => Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) g (β a)
      (hβ a) J (t a) (jP := jP) (sP := sP) (jB := jB) (s := s)
      (Oc g q v a O (cvec g (β a) (hβ a) (t a) π)) π)
    (fun π => Oc g q v a O (cvec g (β a) (hβ a) (t a) π))
    (fun π => Qc a O (cvec g (β a) (hβ a) (t a) π))
    (fun π => Gc a O (cvec g (β a) (hβ a) (t a) π)) (r a O) (cn a O) z
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
noncomputable def RAQ (o : OG w) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (m₁ m₂ : ℕ)
    (adv : OblivHT.Adversary w o.e.g.q.n) (T fuel : ℕ) {K : ℕ} (hBK : K * o.e.g.q.B = 2 ^ w)
    (τP bP τB bB jP sP jB s : ℕ) (a : Lat o.e.g K) (O : Oracle w)
    (z : Option (OutcomeX w o.e.g.q.n m₁ m₂)) : ℝ≥0∞ :=
  RA o.e.g τP bP τB bB jP sP jB s (fun a => βfun o.e.g a.1)
    (fun a => βfun_lt o.e.g a.1) adv.input (fun a => a.2.1) (fun _ _ => s0B) (fun _ _ => c1 o.e.g)
    (fun _ _ => qR o.e.g.q.qA adv.input) (vD o.e.g hBK) (QcR o RepP RepB RepC m₁ m₂ adv T fuel hBK)
    (fun a O c => Gpost (m₁ := m₁) (m₂ := m₂) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
      (OcD o.e.g adv.input hBK a O c) adv T (trAll o.e.g.q (βfun o.e.g a.1))) a O z
end outer
end CombX.HybS
end
section
set_option autoImplicit false
namespace CombX.ExtTail
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG
open OblivCircuit (Circuit readRecs)
open scoped ENNReal
variable {w : ℕ}
noncomputable def TE (e : EG w) : Trace :=
  relT e.g.q.binA (circTrace e.cAK) ++
    (relT e.XA (circTrace (ccTC w e.NT)) ++
      (relT e.XA (circTrace (ccRD w e.g.q.n)) ++
        (relT 0 (circTrace (cpC (w := w) e.srcO e.dstO e.hO e.NO)) ++ [])))
structure EOGeo (e : EG w) : Prop where
  hNO : e.NO = 3 * e.g.q.n
  hdst : ∀ i < 3 * e.g.q.n, e.dstO i = i
  hsrc : ∀ i < 3 * e.g.q.n, e.XA ≤ e.srcO i ∧ e.srcO i < e.XA + e.SpX
noncomputable def VT (e : EG w) (V : Mem w) : Mem w :=
  view 0 e.SpX (writeRecs V 0 (readRecs w 3 e.NT 0 V ∘ σTC w e.NT (mks (readRecs w 3 e.NT 0 V))))
section post
open CombX.HybPost CombX.PostQ CombX.LkJunk CombX.PostJunk SmallX OblivRAMLib2.SecX CombX.Junk2 CombX.ExtJunk CombX.Close140 CombX.Close140X
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
noncomputable def TX (e : EG w) (teP teB teC : Trace) : Trace :=
  relT e.g.q.ovA teP ++ ((List.ofFn fun u : Fin e.g.q.B => relT (e.g.q.binA + e.g.q.st * u.val) teB).flatten ++
    (relT e.g.bC teC ++ TE e))
end post
end CombX.ExtTail
end
section
set_option autoImplicit false
namespace CombX.ExtRec
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG CombX.ExtTail CombX.RDUnif
open OblivCircuit (Circuit readRecs Rec)
variable {w : ℕ}
def xA (e : EG w) (V : Mem w) : Fin e.NT → Rec w 3 := readRecs w 3 e.NT 0 V
noncomputable def yR (e : EG w) (V : Mem w) : Fin e.g.q.n → Rec w 3 :=
  readRecs w 3 e.g.q.n 0 (VT e V)
theorem yR_eq (e : EG w) (he : EGOK e) (hn : e.g.q.n ≤ e.NT) (V : Mem w) (i : Fin e.g.q.n) :
    yR e V i = (xA e V ∘ σTC w e.NT (mks (xA e V))) ⟨i.val, by omega⟩ := by
  funext c
  have := i.2; have := c.2; have := he.hSpT
  show view 0 e.SpX (writeRecs V 0 _) (0 + 3 * i.val + c.val) = _
  simp only [view]
  rw [if_pos (by omega), Nat.zero_add]
  have h := writeRecs_apply_in V 0
    (readRecs w 3 e.NT 0 V ∘ σTC w e.NT (mks (readRecs w 3 e.NT 0 V))) ⟨i.val, by omega⟩ c
  exact h
structure EAGeo (e : EG w) (sR : Fin e.NT → ℕ) : Prop where
  hNA : e.NA = 3 * e.NT
  hdst : ∀ i < 3 * e.NT, e.dstA i = e.XA - e.g.q.binA + i
  hsrc : ∀ (j : Fin e.NT) (c : Fin 3), e.g.q.binA + e.srcA (3 * j.val + c.val) = sR j + c.val
noncomputable def yD (e : EG w) (hn : e.g.q.n ≤ e.NT) (D : Fin e.NT → Elem w) :
    Fin e.g.q.n → Rec w 3 :=
  fun i => encElem (D (σTC w e.NT (fun j => (D j).isSome) ⟨i.val, by omega⟩))
end CombX.ExtRec
end
section
set_option autoImplicit false
namespace CombX.ExtSrc
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG CombX.ExtTail CombX.ExtRec
open OblivCircuit (Circuit readRecs Rec)
variable {w : ℕ}
abbrev SrcI (nP B nB nC : ℕ) := Fin nP ⊕ (Fin B × Fin nB) ⊕ Fin nC
def sRof (e : EG w) {nP nB nC : ℕ} (ι : Fin e.NT → SrcI nP e.g.q.B nB nC) (j : Fin e.NT) : ℕ :=
  match ι j with
  | .inl i => e.g.q.ovA + 3 * i.val
  | .inr (.inl ui) => e.g.q.binA + e.g.q.st * ui.1.val + 3 * ui.2.val
  | .inr (.inr i) => e.g.bC + 3 * i.val
def Dcat {nP B nB nC N : ℕ} (XP : Fin nP → Elem w) (XB : Fin B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (ι : Fin N → SrcI nP B nB nC) (j : Fin N) : Elem w :=
  match ι j with
  | .inl i => XP i
  | .inr (.inl ui) => XB ui.1 ui.2
  | .inr (.inr i) => XC i
structure SrcGeo (e : EG w) (nP nB nC : ℕ) : Prop where
  hP : 3 * nP ≤ e.g.SpP
  hB : 3 * nB ≤ e.g.q.st
  hC : 3 * nC ≤ e.g.SpC
  hPB : e.g.q.binA + e.g.q.B * e.g.q.st ≤ e.g.q.ovA
  hBC : e.g.q.binA + e.g.q.B * e.g.q.st ≤ e.g.bC
section post
open CombX.HybPost CombX.PostQ CombX.LkJunk CombX.PostJunk SmallX OblivRAMLib2.SecX CombX.Junk2 CombX.ExtJunk CombX.Close140 CombX.Close140X
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def DX (e : EG w) (hpB : p.B = e.g.q.B) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (ι : Fin e.NT → SrcI nP e.g.q.B nB nC) (s : StH (w := w) p nP nB nC) (z : Fin e.g.q.B → Z) :
    Fin e.NT → Elem w :=
  Dcat s.1 (fun u => outArr (ℓ (Fin.cast hpB.symm u)) (s.2.1 (Fin.cast hpB.symm u))
    (θ' (marks (ℓ (Fin.cast hpB.symm u)) (s.2.1 (Fin.cast hpB.symm u))) (z u))) s.2.2 ι
end post
end CombX.ExtSrc
end
section
set_option autoImplicit false
namespace CombX.SpecW
open OblivRAM OblivHT OblivHT2 CombX.Loop
open scoped ENNReal
noncomputable def lpL {Y : Type} (ρ : PMF Y) : ℕ → PMF (List Y)
  | 0 => PMF.pure []
  | k + 1 => ρ.bind fun c => (lpL ρ k).map (c :: ·)
def trL {X : Type} (τ : List X → X → Trace) : List X → List X → Trace
  | _, [] => []
  | h, x :: l => τ h x ++ trL τ (h ++ [x]) l
end CombX.SpecW
end
section
set_option autoImplicit false
namespace CombX.SpecPi
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.ExtG CombX.PostJunk CombX.PostQ CombX.LkJunk CombX.SpecW CombX.CopyORP CombX.StashPh
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
abbrev BCo (Λ : Type) (m : ℕ) := (Λ × Equiv.Perm (Fin m)) × Trace
def trB {Λ : Type} {m : ℕ} (bA st : ℕ) : List (BCo Λ m) → List (BCo Λ m) → Trace :=
  trL fun h c => relT (bA + st * h.length) c.2
noncomputable def cLof {Λ : Type} [Nonempty Λ] {m B : ℕ} (cs : List (BCo Λ m)) (j : Fin B) :
    Λ × Equiv.Perm (Fin m) :=
  (cs.getD j.val ((Classical.arbitrary Λ, 1), [])).1
section data
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP sP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
noncomputable def XPof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) : Fin (g.q.n - g.q.nK) → Elem w :=
  OblivHTSpec.dropS (StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)))
    (pIn g β J t π)
noncomputable def StPof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) : Finset (Fin (g.q.n - g.q.nK)) :=
  StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π))
noncomputable def LBof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
    (j : Fin g.q.B) : Fin L → Option (Fin g.q.μ) :=
  lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) j)) (cLof cs j).1
noncomputable def XBof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
    (j : Fin g.q.B) : Fin g.q.μ → Elem w :=
  OblivHTSpec.dropS (OblivHTSpec.placedSet
    (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) j)) (cLof cs j).1))
    (Xb g J (RoJ g β hβ π t) j)
noncomputable def ICof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m)) :
    Fin (g.q.B * m) → Elem w :=
  combI fun j => stS g J (RoJ g β hβ π t) (stp := stp) (HB O) (cLof cs j).1 (cLof cs j).2 j
noncomputable def StCof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m)) :
    Finset (Fin (g.q.B * m)) :=
  StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O)) (ICof g β hβ J t stp (HB := HB) O π cs))
noncomputable def XCof (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m)) :
    Fin (g.q.B * m) → Elem w :=
  OblivHTSpec.dropS (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
    (ICof g β hβ J t stp (HB := HB) O π cs)
noncomputable def trS (tbP tb : Trace) (cs : List (BCo Λ m)) : Trace :=
  relT g.q.ovA (circTrace (ccTC w g.q.n)) ++ (tRD g ++ (relT g.q.ovA tbP ++
    (trB g.q.binA g.q.st [] cs ++ (relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++
      (relT g.bC tb ++ tF g)))))
end data
section specw
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP sP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (tbP tb : Trace) (ν : PMF Trace) {γ : Type}
abbrev PsiT (g : BG w) (L : ℕ) (m : ℕ) (γ : Type) :=
  Trace → (Fin g.m → Elem w) → (Fin g.m → Elem w) →
    ((Fin (g.q.n - g.q.nK) → Elem w) × (Fin g.q.B → Fin g.q.μ → Elem w) × (Fin (g.q.B * m) → Elem w)) →
    (Fin g.q.B → Fin L → Option (Fin g.q.μ)) → PMF γ
noncomputable def specC (Ψ : PsiT g L m γ) (O : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (cs : List (BCo Λ m)) : PMF γ :=
  (OblivRAMLib2.SecXComb.idealL g.m (StPof g β J t StP (HP := HP) O π)).bind fun A1 =>
    (OblivRAMLib2.SecXComb.idealL g.m (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)).bind
      fun A2 =>
        Ψ (trS g tbP tb cs) (placeArr (pIn g β J t π) A1)
          (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) A2)
          (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
            XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
          (LBof g β hβ J t lay (HB := HB) O π cs)
noncomputable def ρB : PMF (BCo Λ m) :=
  (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind fun l => ν.map fun tr => (l, tr)
end specw
end CombX.SpecPi
end
section
set_option autoImplicit false
namespace CombX.SpecS
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
noncomputable def PsiR (O' : Oracle w) (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ) (tpre : Trace)
    (hpB : o.p.B = o.e.g.q.B) (hn : o.e.g.q.n ≤ o.e.NT)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m)) :
    PsiT o.e.g L m (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)) :=
  fun tr S1 S2 σ ℓ' =>
    (lkSpec (κH o.p O' HPf HBf HCf S1 S2 adv) (τH o.p LTP' LTB LTC') (αH o.p S1 S2 adv)
      (υH o.p S1 S2 adv) T (σ.1, fun u => σ.2.1 (Fin.cast hpB u), σ.2.2) []).bind fun x =>
      (CombX.PiF.piF o.e.g.q.B fun u =>
          κE₁ (SmallX.marks ((fun u => ℓ' (Fin.cast hpB u)) (Fin.cast hpB.symm u))
            (x.1.2.1 (Fin.cast hpB.symm u)))).bind fun z =>
        (PMF.uniformOfFintype (RDLoop.cRD w o.e.g.q.n).Tape).map fun u =>
          some (tpre ++ tr, S1, S2, x.2.1,
            (fun i => decElem (OptShuffle.output (RDLoop.cRD w o.e.g.q.n) u
              (yD o.e hn (DX (θ' := θ₁) o.e hpB (fun u => ℓ' (Fin.cast hpB u)) ι x.1 z)) i)),
            TX o.e teP' teB teC')
noncomputable def Orun (adv : OblivHT.Adversary w o.e.g.q.n) {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K]
    (hBK : K * o.e.g.q.B = 2 ^ w) (a : Lat o.e.g K) (O : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n)) :
    Oracle w :=
  OcD o.e.g adv.input hBK a O (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π)
end outer
end CombX.SpecS
end
section
set_option autoImplicit false
namespace CombX.C6Count
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.ExtRec CombX.ExtSrc CombX.SpecPi CombX.SpecS CombX.Compact CombX.Outer140 CombX.RoleMem CombX.BinsLat
open OblivCircuit (Rec)
variable {w : ℕ}
def Sub {n : ℕ} (X Y : Fin n → Elem w) : Prop := ∀ i, X i ≠ none → X i = Y i
theorem Sub.refl {n : ℕ} (X : Fin n → Elem w) : Sub X X := fun _ _ => rfl
theorem Sub.trans {n : ℕ} {X Y Z : Fin n → Elem w} (h1 : Sub X Y) (h2 : Sub Y Z) : Sub X Z :=
  fun i hi => (h1 i hi).trans (h2 i (by rw [← h1 i hi]; exact hi))
def SubH {p : LkP w} {nP nB nC : ℕ} (s σ : StH (w := w) p nP nB nC) : Prop :=
  Sub s.1 σ.1 ∧ (∀ u, Sub (s.2.1 u) (σ.2.1 u)) ∧ Sub s.2.2 σ.2.2
theorem SubH.refl {p : LkP w} {nP nB nC : ℕ} (σ : StH (w := w) p nP nB nC) : SubH σ σ :=
  ⟨Sub.refl _, fun _ => Sub.refl _, Sub.refl _⟩
theorem SubH.trans {p : LkP w} {nP nB nC : ℕ} {x y z : StH (w := w) p nP nB nC} (h1 : SubH x y)
    (h2 : SubH y z) : SubH x z :=
  ⟨h1.1.trans h2.1, fun u => (h1.2.1 u).trans (h2.2.1 u), h1.2.2.trans h2.2.2⟩
end CombX.C6Count
end
section
set_option autoImplicit false
namespace CombX.C6Mass
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
section mass
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (tbP tb : Trace) (ν : PMF Trace) {γ : Type} (sC : ℕ) (Ψ : PsiT g L m γ)
noncomputable def Sfull (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) : PMF γ :=
  (lpL (ρB (Λ := Λ) (m := m) ν) g.q.B).bind
    (specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π)
end mass
end CombX.C6Mass
end
section
set_option autoImplicit false
namespace CombX.Params
open OblivCircuit OptBins CombX.Load
def xx (l : ℕ) : ℕ := Nat.log 2 l
def mu (l : ℕ) : ℕ := 2 ^ (9 * xx l)
def BB (n l : ℕ) : ℕ := 2 ^ (Nat.log 2 n - 9 * xx l)
def muP (l : ℕ) : ℕ := 4 * mu l
def nP (n l : ℕ) : ℕ := n / l ^ 2
def nK (n l : ℕ) : ℕ := n - nP n l
variable {n l : ℕ}
theorem BB_pos : 0 < BB n l := Nat.two_pow_pos _
theorem mu_pos : 0 < mu l := Nat.two_pow_pos _
theorem nP_le : nP n l ≤ n := Nat.div_le_self _ _
end CombX.Params
end
section
set_option autoImplicit false
namespace CombX.C6Clip
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub CombX.C6Mass CombX.PileLat
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
noncomputable def clipF {n : ℕ} {β : Type} (m : ℕ) (St : (Fin n → Option β) → Finset (Fin n))
    (hv : Fin n → Option β) : Finset (Fin n) := by
  classical
  exact if (St hv).card ≤ m ∧ ∀ i ∈ St hv, (hv i).isSome = true then St hv else ∅
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
variable {w : ℕ}
end CombX.C6Clip
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP
variable {w : ℕ}
structure Inp (w : ℕ) where
  n : ℕ
  l : ℕ
  τ : ℕ
  mb : ℕ
  hORP : PerfORAM.ORPStmt
  MP : Machine w 960
  MB : Machine w 960
  MC : Machine w 960
  fuP : ℕ
  fuB : ℕ
  fuC0 : ℕ
  C : ℕ
  Cl : ℕ
namespace Inp
variable (d : Inp w)
def B : ℕ := Params.BB d.n d.l
theorem B_pos : 0 < d.B := Params.BB_pos
def μ : ℕ := Params.muP d.l
theorem μ_pos : 0 < d.μ := by unfold μ Params.muP; have := Params.mu_pos (l := d.l); omega
def m : ℕ := 4 * (d.l + 1)
def st : ℕ := 2 ^ 1091 * d.μ + 3 * d.mb
def W0 : ℕ := 3 * d.n + 6 * d.m + bsz d.m
def nP : ℕ := Params.nP d.n d.l
def nK : ℕ := Params.nK d.n d.l
def q : RL := ⟨d.n, d.B, d.B_pos, d.μ, d.st, d.nK, 0, 1, d.τ, d.W0⟩
def SpP : ℕ := 2 ^ 1101 * d.n
def NC : ℕ := d.B * d.mb
def SpC : ℕ := 2 ^ 1101 * d.NC + 3 * d.m + 1
def cOff : ℕ := d.st * d.B + 3 + d.SpP
def bC : ℕ := d.q.ovA + d.SpP
def NT : ℕ := d.nP + (d.B * d.μ + d.NC)
def XA : ℕ := d.bC + d.SpC
def SpX : ℕ := 2 ^ 1004 * d.NT
def Sm : ℕ := 2 ^ 1140 * d.n
theorem binA_eq : d.q.binA = d.W0 + 2 * d.n + 2 * d.B := rfl
theorem ovA_eq : d.q.ovA = d.q.binA + d.st * d.B + 3 := rfl
theorem nP_le : d.nP ≤ d.n := Params.nP_le
theorem W0_ge : 3 * d.n + 6 * d.m ≤ d.W0 := by unfold W0; omega
theorem m_pos : 0 < d.m := by unfold m; omega
def srcE (i : ℕ) : ℕ :=
  if i < 3 * d.m then d.q.ovA + 3 * d.nP + i - 3 * d.n
  else if i < 6 * d.m then d.bC + 3 * d.NC + (i - 3 * d.m) - 3 * d.n
  else i + 1
theorem hE (i : ℕ) : d.srcE i ≠ id i := by
  have h1 := d.W0_ge
  have h2 : d.W0 ≤ d.q.ovA := by rw [d.ovA_eq, d.binA_eq]; omega
  have h3 : d.q.ovA ≤ d.bC := by unfold bC; omega
  unfold srcE; simp only [id]
  split_ifs <;> omega
def sAbsD (j : ℕ) : ℕ :=
  if j < d.nP then d.q.ovA + 3 * j
  else if j - d.nP < d.B * d.μ then
    d.q.binA + d.st * ((j - d.nP) / d.μ) + 3 * ((j - d.nP) % d.μ)
  else d.bC + 3 * (j - d.nP - d.B * d.μ)
theorem sAbsD_ge (j : ℕ) : d.q.binA ≤ d.sAbsD j := by
  have h2 : d.q.binA ≤ d.q.ovA := by rw [d.ovA_eq]; omega
  have h3 : d.q.ovA ≤ d.bC := by unfold bC; omega
  unfold sAbsD; split_ifs <;> omega
theorem sAbsD_lt (j : ℕ) (hj : j < d.NT) : d.sAbsD j + 3 ≤ d.XA := by
  have hP : 3 * d.nP ≤ d.SpP := by have := d.nP_le; unfold SpP; omega
  have hC : 3 * d.NC + 1 ≤ d.SpC := by unfold SpC; omega
  unfold sAbsD
  split_ifs with h1 h2
  · unfold XA bC; omega
  · have hμ := d.μ_pos
    have hu : (j - d.nP) / d.μ < d.B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
    have hr : (j - d.nP) % d.μ < d.μ := Nat.mod_lt _ hμ
    have hst : 3 * d.μ ≤ d.st := by unfold st; omega
    have e1 : d.st * ((j - d.nP) / d.μ) + d.st ≤ d.st * d.B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
    have : d.q.ovA ≤ d.XA := by unfold XA bC; omega
    rw [d.ovA_eq] at this; omega
  · unfold NT at hj; unfold XA; omega
def srcA (i : ℕ) : ℕ := if i < 3 * d.NT then d.sAbsD (i / 3) + i % 3 - d.q.binA else 0
def dstA (i : ℕ) : ℕ := d.XA - d.q.binA + i
theorem XA_gt : d.q.binA < d.XA := by
  have h2 : d.q.binA < d.q.ovA := by rw [d.ovA_eq]; omega
  unfold XA bC; omega
theorem hA (i : ℕ) : d.srcA i ≠ d.dstA i := by
  have hX := d.XA_gt
  unfold srcA dstA
  split_ifs with h
  · have := d.sAbsD_lt (i / 3) (by omega)
    have := d.sAbsD_ge (i / 3)
    omega
  · omega
theorem hI (i : ℕ) : srcC d.μ d.mb d.st d.cOff d.B i ≠ dstC d.cOff i := by
  unfold srcC dstC
  split_ifs with h
  · have hmb : 0 < d.mb := by
      rcases Nat.eq_zero_or_pos d.mb with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    have hu : i / (3 * d.mb) < d.B :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.mul_left_comm]; exact h)
    have hr : i % (3 * d.mb) < 3 * d.mb := Nat.mod_lt _ (by omega)
    have e1 : d.st * (i / (3 * d.mb)) + d.st ≤ d.st * d.B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu
    have : 3 * d.μ + 3 * d.mb ≤ d.st := by unfold st; omega
    unfold cOff; omega
  · omega
theorem hO (i : ℕ) : d.XA + i ≠ id i := by
  have := d.XA_gt; simp only [id]; omega
noncomputable def gF (fuC : ℕ) : BG w where
  q := d.q
  m := d.m
  hORP := d.hORP
  C := d.C
  SpP := d.SpP
  MP := d.MP
  fuP := d.fuP
  MB := d.MB
  fuBn := d.fuB
  MC := d.MC
  SpC := d.SpC
  fuC := fuC
  srcI := srcC d.μ d.mb d.st d.cOff d.B
  dstI := dstC d.cOff
  hI := d.hI
  NI := 3 * d.NC
  SpI := d.cOff + 3 * d.NC + 1
  srcE := d.srcE
  dstE := id
  hE := d.hE
  NE := 6 * d.m
  SpE := d.XA
noncomputable def eF (fuC : ℕ) : EG w where
  g := d.gF fuC
  fuPe := d.fuP
  fuBe := d.fuB
  fuCe := d.fuC0
  XA := d.XA
  NT := d.NT
  SpX := d.SpX
  srcA := d.srcA
  dstA := d.dstA
  hA := d.hA
  NA := 3 * d.NT
  SpA := d.XA - d.q.binA + 3 * d.NT
  srcO := fun i => d.XA + i
  dstO := id
  hO := d.hO
  NO := 3 * d.n
  SpO := d.XA + 3 * d.n
noncomputable def fuC : ℕ := d.fuC0 + F330 (d.eF d.fuC0)
noncomputable def g : BG w := d.gF d.fuC
noncomputable def e : EG w := d.eF d.fuC
def p : LkP w :=
  ⟨d.MP, d.q.ovA, d.SpP, d.MB, d.q.binA, d.st, d.B, d.B_pos, d.MC, d.bC, d.SpC, d.Cl, 0, d.τ⟩
noncomputable def o : OG w := ⟨d.p, d.e, d.C, d.Cl, d.C, d.Sm⟩
end Inp
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Q
open OblivRAM OblivHT2 CombX.Call CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RDLoop CombX.BuildPh SmallX.EmbedR960
variable {w : ℕ}
def NoQ1 (M : Machine w 960) : Prop :=
  ∀ ri x nx, M.step ri = .query x nx → x 1 ≠ wd w 1
end CombX.R2Q
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place
variable {w : ℕ}
def Cb (n l : ℕ) : ℕ := 2 ^ 1139 * n + 2 ^ 1139 * (n / l ^ 2 * Nat.clog 2 n)
end CombX.R2Inst
end
section
namespace OptCompactLib
open OblivCircuit
instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩
end OptCompactLib
end
section
namespace OblivRAMLib.CkPeel
variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)
def deg (st : Fin n → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v).card
def step (st : Fin n → ℕ) : Fin n → ℕ := fun i =>
  if st i = 1 then (if deg b st (b i 0) ≤ 3 then 2 else if deg b st (b i 1) ≤ 3 then 3 else 1)
  else st i
def nAct (st : Fin n → ℕ) : ℕ := (Finset.univ.filter fun i => st i = 1).card
end OblivRAMLib.CkPeel
end
section
namespace OblivRAMLib2.CLook4
open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2
variable {w : ℕ}
def iB0 : Fin (960 + 3) := 11
def iB1 : Fin (960 + 3) := 12
structure Lay where
  j : ℕ
  T0 : ℕ
  S0 : ℕ
  SCR : ℕ
  sp : ℕ
def slotBase (L : Lay) (b0 b1 i : ℕ) : ℕ :=
  if i < 3 then L.T0 + 4 * (3 * b0 + i)
  else if i < 6 then (if b1 = b0 then L.SCR + 4 * (i - 3) else L.T0 + 4 * (3 * b1 + (i - 3)))
  else L.S0 + 4 * (i - 6)
def nS (L : Lay) : ℕ := L.sp + 6
def base (L : Lay) (r : Rg w) (i : ℕ) : ℕ := slotBase L (r iB0).val (r iB1).val i
section loop
variable (L : Lay) (r0 : Rg w) (m : Mem w)
def q (i : ℕ) : ℕ := base L r0 i
variable (hw : 2 ≤ w) (hS : nS L < 2 ^ w)
include hw hS
end loop
end OblivRAMLib2.CLook4
end
section
namespace OblivRAMLib2.Embed3
open OblivRAM OblivRAMLib
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
end OblivRAMLib2.Embed3
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivCircuit OptCompact OptCompactLib
open OblivRAMLib.CkPeel
variable {w : ℕ}
def Compact {n : ℕ} (st : Fin n → ℕ) (e : Fin n → Fin n) : Prop :=
  (∀ q : Fin n, st (e q) = 1 ↔ q.val < nAct st) ∧
    ∀ q q' : Fin n, q < q' → q'.val < nAct st → e q < e q'
end OblivRAMLib2.CkShrink
end
open OblivRAM OblivHT OblivHT2


