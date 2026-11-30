-- Prove2me | Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
-- name    : RecoveryStorage3SUM_PR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:28:18.929976+00:00
-- url     : https://prove2.me/theorems/06028bfd-e045-5462-803f-f5859f63ce62
-- title:
--   Interface of the preprocessing program of the rational-$\varepsilon$ structure
-- statement:
--   The interface used to verify the host preprocessing program of Algorithm 1 phase by phase. It fixes:
--
--   1. the guest bundle: the Fiat–Naor preprocessing program of Lemma 2.3, run at a fixed guest word width, together with its time and space bounds $T_P$ and $S$;
--   2. the static data on which the program may depend (the construction constants and the word-width multiplier) and the per-input context;
--   3. a list-level version of the attempt sampler, whose draws coincide with the host coin instructions;
--   4. the host memory layout (variables, arrays, output cells and fresh guest regions);
--   5. cumulative stage predicates describing the memory after each phase (input parsed, parameters computed, sample drawn, sorted lists and marked table built, primes sieved, attempts accepted), the cost shape of each phase, and the numeric word-width facts needed to avoid overflow.
--
--   Each phase of the program is then specified by a separate theorem stating that some host code realizes the transition between consecutive stages within a constant times its cost shape.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_e0.hex_17.Def_RecoveryStorage3SUM_RR
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

/-!
# Interface of the host preprocessing program for `Variant.prep_ram`

Guest bundle, contexts, list-level attempt sampler, host layout, stage predicates, cost shapes and
width facts used by the `PR_*` stubs (design: `stmts/PREP_RAM_DESIGN.md`).
-/

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

abbrev VCfg := RecoveryStorage3SUM.Variant.Cfg

/-- `S` of `fn_prep`. -/
noncomputable def gS (C : ℝ) (e N T : ℕ) (f : ℕ → ℕ) : ℝ :=
  C * Real.log ((N : ℝ) + 2) ^ e * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))

/-- `TP` of `fn_prep`. -/
noncomputable def gTP (C : ℝ) (e N T : ℕ) (f : ℕ → ℕ) : ℕ :=
  ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + gS C e N T f)⌉₊

/-- The guest: `fn_prep` instantiated at one width parameter `bg`. -/
structure Guest (D : ℕ) where
  bg : ℕ
  e : ℕ
  C : ℝ
  P : List OInstr
  hC : 0 < C
  hbg : D + 10 ≤ bg
  spec : ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f → ∀ ω : Coins,
    ∃ mP, oexec N f P ω (gTP C e N T f) 0 0 (loadWords (wordWidth bg N) [(N : ℤ), (T : ℤ)]) =
        some mP ∧ (storedLength mP : ℝ) ≤ gS C e N T f ∧
      StoredAs (storedList N T D f (fun i => draw (ω i) (params N T D f).P)) mP

/-- Absolute size of the address operands of a guest instruction. -/
def opAbs : OInstr → ℕ
  | .base (.one i) => i.natAbs
  | .base (.add i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.sub i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.mul i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.udiv i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.umod i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.load i j) => i.natAbs + j.natAbs
  | .base (.store i j) => i.natAbs + j.natAbs
  | .base (.bltz i _) => i.natAbs
  | .base (.coin i j) => i.natAbs + j.natAbs
  | .base .halt => 0
  | .eval i j => i.natAbs + j.natAbs

/-- Every address operand of `P` has absolute value `< opBound P`. -/
def opBound (P : List OInstr) : ℕ := (P.map opAbs).sum + 1

/-- Static data: the program may depend on these only. -/
structure PSt where
  cfg : VCfg
  Gd : Guest cfg.D
  b : ℕ

/-- Region exponent of one guest run: guest address width plus slack. -/
def gx (cfg : VCfg) {D : ℕ} (Gd : Guest D) (n : ℕ) : ℕ :=
  wordWidth Gd.bg (4 * cfg.Rp n) + Nat.log 2 (opBound Gd.P) + 4

/-- Bound on every array index / counter of the host. -/
def bigI (cfg : VCfg) (n : ℕ) : ℕ := (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4 * (n + 2) ^ 10

/-- Numeric width facts available to every phase (proved once in `width_ok`). -/
def WidthOK (cfg : VCfg) (H kp : ℕ) {D : ℕ} (Gd : Guest D) (b n : ℕ) : Prop :=
  16 ≤ wordWidth b n ∧
  8 * H * (n + 2) ^ kp < 2 ^ (wordWidth b n - 2) ∧
  Win (wordWidth b n) (bigI cfg n + Gd.P.length) ∧
  (n + 2) ^ (4 * cfg.c + 4) < 2 ^ (wordWidth b n - 2) ∧
  2 * gx cfg Gd n + 2 ≤ wordWidth b n ∧
  (2 * cfg.J n * cfg.K n * cfg.L n + 2) * 2 ^ gx cfg Gd n ≤ 2 ^ (wordWidth b n - 3) ∧
  (⌈Gd.C⌉₊ + 1) ^ 2 * (4 * cfg.Rp n + 2) ^ (2 * Gd.e + 4) ≤ 2 ^ (wordWidth b n - 3)

/-- One run: static data plus input and coins. -/
structure PCtx where
  S : PSt
  H : ℕ
  kp : ℕ
  as : List ℤ
  bs : List ℤ
  ω : Coins

def envOf (ω : Coins) : Env := ⟨0, fun _ => 0, ω⟩

/-! ### List-level attempt sampler (host-side mirror of `attemptS`) -/

def idxL (m : ℕ) : List ℤ := (List.range m).map fun i => (i : ℤ)

/-- One partition at list level: index shuffle `ι` of `[0,n)`, then label shuffle `ρ` of `[0,L)`. -/
def partL (n L : ℕ) : Sampler (List ℤ × List ℤ) :=
  (fySteps n (idxL n) 0).bind fun ι => (fySteps L (idxL L) 0).map fun ρ => (ι, ρ)

abbrev AttL (K : ℕ) := ℕ × (Fin K → List ℤ × List ℤ)

def attemptL (n Rp K L : ℕ) : Sampler (AttL K) :=
  (primeS Rp).bind fun p => (vecS K (partL n L)).map fun v => (p, v)

def valsOf (as ι : List ℤ) : List ℤ := ι.map fun i => as.getD i.toNat 0

def convA (as : List ℤ) {K L : ℕ} (hL : 0 < L) (x : AttL K) :
    ℕ × (Fin K → as.toFinset → Fin L) :=
  (x.1, fun k a => labelOf L hL (valsOf as (x.2 k).1) (x.2 k).2 a.1)

namespace PCtx
variable (X : PCtx)
abbrev cfg : VCfg := X.S.cfg
abbrev Gd : Guest X.S.cfg.D := X.S.Gd
abbrev b : ℕ := X.S.b
abbrev n : ℕ := X.as.length
abbrev w : ℕ := wordWidth X.S.b X.as.length
abbrev E : Env := envOf X.ω
abbrev J : ℕ := X.cfg.J X.n
abbrev K : ℕ := X.cfg.K X.n
abbrev L : ℕ := X.cfg.L X.n
abbrev Rp : ℕ := X.cfg.Rp X.n
abbrev T : ℕ := X.cfg.T X.n
abbrev bso : List ℤ := X.bs.toFinset.sort (· ≤ ·)

noncomputable def Rl : List ℤ := ((sampleR (X.cfg.s X.n) X.as).run X.ω 0).1
noncomputable def c1 : ℕ := ((sampleR (X.cfg.s X.n) X.as).run X.ω 0).2

def okL (x : AttL X.K) : Prop :=
  LoadCheckP X.bs.toFinset X.Rl.toFinset (theta X.n) (convA X.as (X.cfg.L_pos X.n) x)

noncomputable def att : Option (Fin X.J → AttL X.K) × ℕ :=
  (seqOpt X.J (retry (attemptL X.n X.Rp X.K X.L) X.okL (X.cfg.NA X.n))).run X.ω X.c1

noncomputable def c2 : ℕ := X.att.2

def runsOf (runsL : Fin X.J → AttL X.K) : Fin X.J → ℕ × (Fin X.K → X.as.toFinset → Fin X.L) :=
  fun j => convA X.as (X.cfg.L_pos X.n) (runsL j)

noncomputable def blk (runsL : Fin X.J → AttL X.K) : (Fin X.J × Fin X.K × Fin X.L → ℕ → ℕ) × ℕ :=
  (blocksS (fun x => numCoins (fnPr X.cfg X.n X.bs.toFinset X.Rl.toFinset (X.runsOf runsL) x))
    (fun x => (fnPr X.cfg X.n X.bs.toFinset X.Rl.toFinset (X.runsOf runsL) x).P)
    (fnOrder _ _ _)).run X.ω X.c2

noncomputable def headW : List ℤ :=
  [2, (X.n : ℤ), (X.J : ℤ), (X.K : ℤ), (X.L : ℤ), (X.T : ℤ), (X.Rl.length : ℤ)] ++ X.bso ++ X.Rl

/-- The run part of `storedWords` (verbatim). -/
noncomputable def runsW (runsL : Fin X.J → AttL X.K) : List ℤ :=
  (List.finRange X.J).flatMap fun j =>
    [(((X.runsOf runsL) j).1 : ℤ)] ++
      ((List.finRange X.K).flatMap fun k => (List.finRange X.L).flatMap fun i =>
        ((part (((X.runsOf runsL) j).2 k) i).card : ℤ) ::
          (part (((X.runsOf runsL) j).2 k) i).sort (· ≤ ·)) ++
      ((List.finRange X.K).flatMap fun k => (List.finRange X.L).flatMap fun i =>
        let ws := storedList (2 * ((X.runsOf runsL) j).1) X.T X.cfg.D
          (gMap X.bs.toFinset X.Rl.toFinset ((X.runsOf runsL) j) k i) ((X.blk runsL).1 (j, k, i))
        (ws.length : ℤ) :: ws)

def Good : Prop :=
  LegalInput X.H X.kp X.n X.as X.bs ∧ WidthOK X.cfg X.H X.kp X.Gd X.b X.n ∧
    0 < X.cfg.c ∧ 2 * X.cfg.a ≤ X.cfg.c ∧ 1 ≤ X.cfg.D

end PCtx

/-! ### Host layout -/

/-- Persistent host variables `0..15`; `16..18` FN interface (`vP, vG, vXL`); `19..24` FN loops;
`25..63` scratch (`39..63` interpreter). Non-FN phases may use `16..63` as scratch. -/
def vN : Fin NV := 0
def vWH : Fin NV := 1
def vLG : Fin NV := 2
def vTAU : Fin NV := 3
def vL : Fin NV := 4
def vS : Fin NV := 5
def vRP : Fin NV := 6
def vK : Fin NV := 7
def vJ : Fin NV := 8
def vNA : Fin NV := 9
def vT : Fin NV := 10
def vTH : Fin NV := 11
def vNP : Fin NV := 12
def vFAIL : Fin NV := 13
def vWP : Fin NV := 14
def vBR : Fin NV := 15

/-- Persistent host arrays `0..9`; `10, 11` FN interface (`aXI, aPOS`); `12..31` scratch
(`28..31` interpreter code). Non-FN phases may use `10..31` as scratch. -/
def aAS : Fin NA := 0
def aBS : Fin NA := 1
def aBSO : Fin NA := 2
def aASO : Fin NA := 3
def aRV : Fin NA := 4
def aMK : Fin NA := 5
def aPRL : Fin NA := 6
def aPJ : Fin NA := 7
def aSIG : Fin NA := 8
def aRHO : Fin NA := 9

section Pred
variable {w : ℕ}

def VI (A : St w) (x : Fin NV) (z : ℤ) : Prop := (A.v x).toInt = z

def ALo (A : St w) (t : Fin NA) (off : ℕ) (l : List ℤ) : Prop :=
  ∀ i < l.length, (A.a t (off + i)).toInt = l.getD i 0

def EL (A : St w) (p : ℕ) (l : List ℤ) : Prop :=
  ∀ i < l.length, A.e (p + i) = BitVec.ofInt w (l.getD i 0)

def EZ (A : St w) (lo : ℕ) : Prop := ∀ m, lo ≤ m → A.e m = 0

/-- Final output convention (= `StoredAs` read through `Rep`). -/
def OutOK (A : St w) (ws : List ℤ) : Prop := (A.e 0).toNat = ws.length * w ∧ EL A 1 ws

end Pred

/-- Indices of `A` in increasing order of value. -/
noncomputable def asoL (as : List ℤ) : List ℤ :=
  (as.toFinset.sort (· ≤ ·)).map fun a => (as.idxOf a : ℤ)

namespace PCtx
variable (X : PCtx)

def ExtInit (A : St X.w) : Prop := ∀ m : ℕ, A.e m = loadWords X.w (prepInput X.as X.bs) m

def S_in (A : St X.w) : Prop :=
  VI A vN X.n ∧ VI A vWH X.w ∧ ALo A aAS 0 X.as ∧ ALo A aBS 0 X.bs ∧
    VI A vBR (if X.n ≤ X.cfg.n0 then -1 else 0)

def S_par (A : St X.w) : Prop :=
  X.S_in A ∧ VI A vLG (lg X.n) ∧ VI A vTAU (X.cfg.tau X.n) ∧ VI A vL X.L ∧
    VI A vS (X.cfg.s X.n) ∧ VI A vRP X.Rp ∧ VI A vK X.K ∧ VI A vJ X.J ∧
    VI A vNA (X.cfg.NA X.n) ∧ VI A vT X.T ∧ VI A vTH (theta X.n)

def S_R (A : St X.w) : Prop := X.S_par A ∧ ALo A aRV 0 X.Rl

def MKok (A : St X.w) : Prop :=
  ∀ ia ib, ia < X.n → ib < X.n → (A.a aMK (ia * X.n + ib)).toInt =
    if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1 else 0

def S_mk (A : St X.w) : Prop :=
  X.S_R A ∧ ALo A aBSO 0 X.bso ∧ ALo A aASO 0 (asoL X.as) ∧ X.MKok A

def S_pr (A : St X.w) : Prop :=
  X.S_mk A ∧ VI A vNP (primesIn X.Rp).length ∧ ALo A aPRL 0 ((primesIn X.Rp).map fun p => (p : ℤ))

def RunsStored (A : St X.w) (runsL : Fin X.J → AttL X.K) : Prop :=
  ∀ (j : Fin X.J), (A.a aPJ j).toInt = (runsL j).1 ∧ ∀ k : Fin X.K,
    ALo A aSIG ((j * X.K + k) * X.n) ((runsL j).2 k).1 ∧
    ALo A aRHO ((j * X.K + k) * X.L) ((runsL j).2 k).2

def S_att (A : St X.w) : Prop :=
  X.S_pr A ∧ VI A vFAIL (if X.att.1.isNone then -1 else 0) ∧
    ∀ runsL, X.att.1 = some runsL → X.RunsStored A runsL

/-! ### Cost shapes -/

def sh0 : ℕ := X.n + 1
def shPar : ℕ := (X.n + 1) ^ 2
def shMK : ℕ := (X.n + 1) ^ 2 * lg X.n
def shSv : ℕ := (X.Rp + 1) * lg X.Rp
def shAtt : ℕ := X.J * X.cfg.NA X.n * (X.K * ((X.n + 1) ^ 2 + X.L) + 1) + X.L * (2 * X.Rp) + 1

/-- Cost shape of FN structure `x`: part extraction, two guest runs, coins, copy. -/
noncomputable def fnOneSh (runsL : Fin X.J → AttL X.K) (x : Fin X.J × Fin X.K × Fin X.L) : ℕ :=
  let N := 2 * (runsL x.1).1
  let f := gMap X.bs.toFinset X.Rl.toFinset (X.runsOf runsL x.1) x.2.1 x.2.2
  X.n + 1 + wordWidth X.Gd.bg N + 2 * gTP X.Gd.C X.Gd.e N X.T f +
    numCoins (params N X.T X.cfg.D f) + (storedList N X.T X.cfg.D f (fun _ => 0)).length

noncomputable def shFN (runsL : Fin X.J → AttL X.K) : ℕ :=
  X.J * (1 + X.K * X.L * (X.n + 1)) + ∑ x, X.fnOneSh runsL x

noncomputable def shapeAll : ℕ :=
  if X.n ≤ X.cfg.n0 then X.sh0 + X.sh0 else
    X.sh0 + X.shPar + X.sh0 + X.shMK + X.shSv + X.shAtt +
      (match X.att.1 with
        | none => 1
        | some r => X.sh0 + X.shFN r + 1)

end PCtx

/-! ### FN sub-interface (`fn_one`) -/

/-- Prime `p` of the current FN structure. -/
def vP : Fin NV := 16
/-- Guest region counter `g`. -/
def vG : Fin NV := 17
/-- Length of the part index list in `aXI`. -/
def vXL : Fin NV := 18
/-- The part as original indices, in increasing order of value. -/
def aXI : Fin NA := 10
/-- Inverse shuffle (FN loops). -/
def aPOS : Fin NA := 11

/-- `fn_one` keeps variables `< 25` other than `vWP, vG`, and arrays `< 12`. -/
def KeepFN {w : ℕ} (A A' : St w) : Prop :=
  (∀ x : Fin NV, x.val < 25 → x ≠ vWP → x ≠ vG → A'.v x = A.v x) ∧
    ∀ t : Fin NA, t.val < 12 → A'.a t = A.a t

namespace PCtx
variable (X : PCtx)

/-- The padded self-map of `[2p]` for the part `Xs`. -/
noncomputable def fnF (Xs : Finset ℤ) (p : ℕ) : ℕ → ℕ :=
  paddedMap Xs X.bs.toFinset X.Rl.toFinset p

noncomputable def fnPar (Xs : Finset ℤ) (p : ℕ) : Params := params (2 * p) X.T X.cfg.D (X.fnF Xs p)

/-- The stored FN table when its coin block starts at host coin index `c`. -/
noncomputable def fnWS (Xs : Finset ℤ) (p c : ℕ) : List ℤ :=
  storedList (2 * p) X.T X.cfg.D (X.fnF Xs p) (fun t =>
    if t < numCoins (X.fnPar Xs p) then draw (X.ω (c + t)) (X.fnPar Xs p).P else 0)

noncomputable def fnOneShape (Xs : Finset ℤ) (p : ℕ) : ℕ :=
  X.n + 1 + wordWidth X.Gd.bg (2 * p) + 2 * gTP X.Gd.C X.Gd.e (2 * p) X.T (X.fnF Xs p) +
    numCoins (X.fnPar Xs p) + (storedList (2 * p) X.T X.cfg.D (X.fnF Xs p) (fun _ => 0)).length

/-- Base cell of guest region `g`. -/
def gBase (g : ℕ) : ℕ := 2 ^ (X.w - 2) + g * 2 ^ gx X.cfg X.Gd X.n

end PCtx

end RecoveryStorage3SUM.PR


