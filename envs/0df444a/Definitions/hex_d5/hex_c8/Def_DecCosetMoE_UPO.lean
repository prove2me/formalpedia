-- Prove2me | Definitions.hex_d5.hex_c8.Def_DecCosetMoE_UPO
-- name    : DecCosetMoE_UPO
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:57:48.66889+00:00
-- url     : https://prove2.me/theorems/d5c8581c-44ed-528e-a05e-b7d51e68ad45
-- title:
--   Unclonable puncturable obfuscation (Definitions 32–37): schemes, puncturing kits, generalized/correlated UPO and iO-security, the §10.1 construction, Theorem 24 auxiliary generator
-- statement:
--   A UPO scheme (Definition 32) is described by its obfuscation (a classical-quantum state) and the POVM of Eval; QPT, correct (on a supported class) and perfectly correct as for SDE. A keyed circuit class $\{C_k\}$ with polynomial size. A puncturing kit gives padding, GenPuncture (eq. (64)), Correlated-Puncture (eq. (67), Bob priority; with $b_B=b_C=0$ the padded base circuit, with $b_B=b_C=1$ GenPuncture) and point programming, all outputs of a common size, for replacement circuits of bounded size. $D_X$-generalized UPO (Definition 34) with a two-stage $A$; $D^2$, $\mathrm{ID}_D$, uniform. Correlated UPO samplers with $\kappa$-entropic marginals (Definition 35: eq. (66) and $\tilde H_\infty(x_X\mid z_{aux})\ge\kappa$), the correlated UPO experiment and security (Definition 36), also for a fixed sampler; iO-security (Definition 37). The construction of §10.1 with $V=\mathbb F_2^{4n}$ ($n$ a parameter) and programs $Q_0,Q_1$ from a builder; the auxiliary-information generator and simulator of the proof of Theorem 24 (pp. 87–88).
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Definitions 32–37 pp. 57–60, §10.1 pp. 82–83, pp. 84, 87–88

import Mathlib
import Definitions.hex_df.hex_a4.Def_DecCosetMoE_SDEConstr

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # Unclonable puncturable obfuscation

arXiv:2608.18841v2, §6 (Definitions 32–37, pp. 57–60), §10.1 (the construction, pp. 82–83),
§10.2 (the auxiliary-information generator of the proof of Theorem 24, pp. 83–88).

**Schemes.** A UPO scheme is given by the behaviour of its algorithms (`UPOScheme`): the
obfuscation `ρ_C ← Obf(1^λ, C)` is a classical-quantum state — a finite family of classical parts
`c` (e.g. obfuscated programs) each with a subnormalized quantum part `obf λ C c` (weight =
probability of `c`); every quantum state is of this form. `Eval(ρ, x)` is given by its POVM on the
quantum part (outcome `y`), which may depend on the classical part. As for SDE, `Efficient`
requires uniform QPT algorithms realizing `Eval` exactly and `Obf` within negligible distance.

**Puncturing.** The generalized and correlated puncturing algorithms (Definition 33, eq. (64);
eq. (67)) are deterministic polynomial-time circuit constructions with the stated functionality,
all outputs "padded to the same size" (p. 58), given by a `PunctKit` together with the padding of
the base circuit. -/

variable {G : GateSet}

/-- **A UPO scheme** `Π = (Obf, Eval)` (Definition 32, p. 57), by its behaviour. -/
structure UPOScheme where
  /-- The classical parts of `Obf(1^λ, C)` with nonzero probability (a finite set). -/
  obfSupp : ℕ → BCirc → Finset Str
  /-- The quantum part of `Obf(1^λ, C)` for classical part `c`, weighted by `Pr[c]`. -/
  obf : ℕ → BCirc → Str → QSt
  /-- The POVM of `Eval(·, x)` on an `n`-qubit quantum part with classical part `c`: element of
  output `y`. -/
  eval : (lam : ℕ) → Str → Str → (n : ℕ) → Str →₀ Matrix (Bits n) (Bits n) ℂ

/-- Well formed: the obfuscation is a classical-quantum state and every `Eval` measurement is a
POVM. -/
def UPOScheme.Valid (U : UPOScheme) : Prop :=
  (∀ lam C c, (U.obf lam C c).mat.PosSemidef) ∧
    (∀ lam C, ∑ c ∈ U.obfSupp lam C, (U.obf lam C c).mat.trace = 1) ∧
    (∀ lam c x n y, ((U.eval lam c x n) y).PosSemidef) ∧
    ∀ lam c x n, (U.eval lam c x n).sum (fun _ E => E) = 1

open Classical in
/-- **The scheme is QPT**: uniform QPT algorithms realize `Eval` exactly (input `(1^λ, c, x)`,
quantum part as register) and `Obf` within a negligible distance (input `(1^λ, ⟨C⟩)`, classical
output `c`, quantum part in `R1`). -/
def UPOScheme.Efficient (G : GateSet) (U : UPOScheme) : Prop :=
  ∃ (ObfA EvalA : QAlg G) (μ : ℕ → ℝ), Negligible μ ∧
    (∀ lam (C : BCirc) (g : Str → (n : ℕ) → Matrix (Bits n) (Bits n) ℂ),
      (∀ c n, (g c n).PosSemidef ∧ (1 - g c n).PosSemidef) →
      |ObfA.runSplit noO (tup [unary lam, C.enc]) QSt.unit (fun c σ => reTr (g c σ.n1 * σ.lmat)) -
        ∑ c ∈ U.obfSupp lam C, reTr (g c (U.obf lam C c).n * (U.obf lam C c).mat)| ≤ μ lam) ∧
    ∀ lam c x n y, EvalA.povm noO (tup [unary lam, c, x]) n (· = y) = (U.eval lam c x n) y

/-- `Pr[y = C(x) : ρ ← Obf(1^λ, C), (ρ', y) ← Eval(ρ, x)]`. -/
def UPOScheme.corrProb (U : UPOScheme) (lam : ℕ) (C : BCirc) (x : Str) : ℝ :=
  ∑ c ∈ U.obfSupp lam C,
    reTr ((U.eval lam c x (U.obf lam C c).n) (C.eval x) * (U.obf lam C c).mat)

/-- **Correctness** (eq. (63)) for the circuits in the supported class `supp λ`: a single
negligible function with `Pr[y = C(x)] ≥ 1 − negl(λ)` for all `λ`, all supported `C` and all inputs
`x ∈ {0,1}^{nIn}`. -/
def UPOScheme.Correct (U : UPOScheme) (supp : ℕ → BCirc → Prop) : Prop :=
  ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam C, supp lam C → ∀ x : Str, x.length = C.nIn →
    1 - μ lam ≤ U.corrProb lam C x

/-- **Perfect correctness** (p. 57): the probability is one. -/
def UPOScheme.PerfectlyCorrect (U : UPOScheme) (supp : ℕ → BCirc → Prop) : Prop :=
  ∀ lam C, supp lam C → ∀ x : Str, x.length = C.nIn → U.corrProb lam C x = 1

/-- **A UPO scheme for the supported class `supp`** (Definition 32): well formed, QPT, correct. -/
def UPOScheme.IsUPO (G : GateSet) (U : UPOScheme) (supp : ℕ → BCirc → Prop) : Prop :=
  U.Valid ∧ U.Efficient G ∧ U.Correct supp

/-- All well-formed circuits from `{0,1}^{ℓin(λ)}` to `{0,1}^{ℓout(λ)}` (`Circ_{ℓin,ℓout}`). -/
def allCircs (lin lout : ℕ → ℕ) : ℕ → BCirc → Prop :=
  fun lam C => C.WF ∧ C.nIn = lin lam ∧ C.outs.length = lout lam

/-! ### Keyed circuit classes and puncturing -/

/-- **A keyed circuit class** `C = {C_k : X_λ → Y_λ}_{k ∈ K_λ}`, `X_λ = {0,1}^{ℓin(λ)}`,
`Y_λ = {0,1}^{ℓout(λ)}` (p. 57): key sets `K_λ` (strings) and the circuit `C_k` of each key. -/
structure KeyedClass where
  /-- `ℓin(λ)`. -/
  lin : ℕ → ℕ
  /-- `ℓout(λ)`. -/
  lout : ℕ → ℕ
  /-- `K_λ`. -/
  keys : ℕ → Set Str
  /-- `k ↦ C_k`. -/
  circ : Str → BCirc

/-- A **polynomial-size** keyed circuit class: every `C_k` is a well-formed circuit from `X_λ` to
`Y_λ` of size at most a fixed polynomial, computed from `k` in polynomial time. -/
def KeyedClass.PolySize (K : KeyedClass) : Prop :=
  (∀ lam, ∀ k ∈ K.keys lam, allCircs K.lin K.lout lam (K.circ k)) ∧
    (∃ p : Polynomial ℕ, ∀ lam, ∀ k ∈ K.keys lam, (K.circ k).size ≤ p.eval lam) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ k, g k = (K.circ k).enc

/-- **A puncturing kit**: padding `padTo C s`, generalized puncturing `gp C x_B x_C μ_B μ_C`
(Definition 33), correlated puncturing `cp C x_B x_C b_B b_C μ_B μ_C` (eq. (67)) and point
programming `prog C x_B v_B x_C v_C`, all outputs "padded to the same size" (p. 58) `size λ`, for
replacement circuits `μ_B, μ_C` of size at most `muBound λ`. -/
structure PunctKit where
  /-- Padding to a given size. -/
  padTo : BCirc → ℕ → BCirc
  /-- `GenPuncture`. -/
  gp : BCirc → Str → Str → BCirc → BCirc → BCirc
  /-- `Correlated-Puncture`. -/
  cp : BCirc → Str → Str → Bool → Bool → BCirc → BCirc → BCirc
  /-- Programming the values `v_B` at `x_B` and `v_C` at `x_C ≠ x_B` (Bob priority). -/
  prog : BCirc → Str → Str → Str → Str → BCirc
  /-- The common size. -/
  size : ℕ → ℕ
  /-- The size bound on replacement circuits. -/
  muBound : ℕ → ℕ

open Classical in
/-- The kit is correct for inputs `{0,1}^{ℓin(λ)}` and circuits of size at most `size λ`:
`padTo C s` computes `C` with size `s` (for `s ≥ |C|`); `gp` computes eq. (64) (`μ_B` at `x_B`,
`μ_C` at `x_C ≠ x_B`, `C` elsewhere); `cp` computes eq. (67) (Bob priority: `μ_B` at `x_B` if
`b_B = 1`, `μ_C` at `x_C ≠ x_B` if `b_C = 1`, `C` elsewhere); `prog` programs the two values with
Bob priority; all outputs have size `size λ` (for `|μ_X| ≤ muBound λ`); correlated puncturing with
`b_B = b_C = 0` is the padded base circuit and with `b_B = b_C = 1` the generalized punctured
circuit (Lemma 9's proof: "the two security experiments are identically distributed"); all are
deterministic polynomial-time. -/
def PunctKit.Valid (P : PunctKit) (lin : ℕ → ℕ) : Prop :=
  (∀ C s, C.size ≤ s → (P.padTo C s).WF ∧ (P.padTo C s).size = s ∧ FunEq (P.padTo C s) C) ∧
    (∀ lam (C μB μC : BCirc) (xB xC : Str), C.nIn = lin lam → C.size ≤ P.size lam →
      μB.size ≤ P.muBound lam → μC.size ≤ P.muBound lam →
      (P.gp C xB xC μB μC).WF ∧ (P.gp C xB xC μB μC).nIn = C.nIn ∧
      (P.gp C xB xC μB μC).size = P.size lam ∧
      ∀ x : Str, x.length = lin lam → (P.gp C xB xC μB μC).eval x =
        if x = xB then μB.eval x else if x = xC ∧ xC ≠ xB then μC.eval x else C.eval x) ∧
    (∀ lam (C μB μC : BCirc) (xB xC : Str) (bB bC : Bool), C.nIn = lin lam →
      C.size ≤ P.size lam → μB.size ≤ P.muBound lam → μC.size ≤ P.muBound lam →
      (P.cp C xB xC bB bC μB μC).WF ∧ (P.cp C xB xC bB bC μB μC).nIn = C.nIn ∧
      (P.cp C xB xC bB bC μB μC).size = P.size lam ∧
      ∀ x : Str, x.length = lin lam → (P.cp C xB xC bB bC μB μC).eval x =
        if x = xB ∧ bB = true then μB.eval x
        else if x = xC ∧ xC ≠ xB ∧ bC = true then μC.eval x else C.eval x) ∧
    (∀ lam (C μB μC : BCirc) (xB xC : Str), C.nIn = lin lam → C.size ≤ P.size lam →
      P.cp C xB xC false false μB μC = P.padTo C (P.size lam) ∧
      P.cp C xB xC true true μB μC = P.gp C xB xC μB μC) ∧
    (∀ lam (C : BCirc) (xB vB xC vC : Str), C.nIn = lin lam → C.size ≤ P.size lam →
      (P.prog C xB vB xC vC).WF ∧ (P.prog C xB vB xC vC).nIn = C.nIn ∧
      (P.prog C xB vB xC vC).size = P.size lam ∧
      ∀ x : Str, x.length = lin lam → (P.prog C xB vB xC vC).eval x =
        if x = xB then vB else if x = xC ∧ xC ≠ xB then vC else C.eval x) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧
      (∀ C s, g (tup [[false], C.enc, encNat s]) = (P.padTo C s).enc) ∧
      (∀ lam C xB xC μB μC, g (tup [[true, false], unary lam, C.enc, xB, xC, μB.enc, μC.enc]) =
        (P.gp C xB xC μB μC).enc) ∧
      (∀ lam C xB xC bB bC μB μC,
        g (tup [[true, true], unary lam, C.enc, xB, xC, bstr bB, bstr bC, μB.enc, μC.enc]) =
          (P.cp C xB xC bB bC μB μC).enc) ∧
      ∀ lam C xB vB xC vC, g (tup [[false, true], unary lam, C.enc, xB, vB, xC, vC]) =
        (P.prog C xB vB xC vC).enc

/-- The kit fits the keyed class: every `C_k` has size at most the common size, and replacement
circuits may be as large as a constant circuit `X_λ → Y_λ` (size `ℓin + ℓout`). -/
def PunctKit.Fits (P : PunctKit) (K : KeyedClass) : Prop :=
  (∀ lam, ∀ k ∈ K.keys lam, (K.circ k).size ≤ P.size lam) ∧
    ∀ lam, K.lin lam + K.lout lam ≤ P.muBound lam

/-- The supported class of a UPO scheme used with a kit (p. 92): circuits `X_λ → Y_λ` padded to the
common size (base circuits and punctured/programmed circuits). -/
def paddedClass (K : KeyedClass) (P : PunctKit) : ℕ → BCirc → Prop :=
  fun lam C => allCircs K.lin K.lout lam C ∧ C.size = P.size lam

open Classical in
/-- `Circ_{ℓin,ℓout}` as a keyed class whose keys are circuit descriptions (Theorem 19). -/
def circClass (lin lout : ℕ → ℕ) : KeyedClass where
  lin := lin
  lout := lout
  keys lam := {s | ∃ C : BCirc, decBC s = some C ∧ allCircs lin lout lam C}
  circ := decBCd

open Classical in
/-- `A`'s first message `(k, μ_B, μ_C)` (components `0, 1, 2`) is valid: `k ∈ K_λ` and
`μ_B, μ_C : X_λ → Y_λ` are well-formed circuits (of size at most the kit's bound), and `C_k`
fits the common size. -/
def ValidChoice (K : KeyedClass) (P : PunctKit) (lam : ℕ) (y : Str) : Prop :=
  comp y 0 ∈ K.keys lam ∧ (K.circ (comp y 0)).size ≤ P.size lam ∧
    ∃ μB μC : BCirc, decBC (comp y 1) = some μB ∧ decBC (comp y 2) = some μC ∧
    allCircs K.lin K.lout lam μB ∧ allCircs K.lin K.lout lam μC ∧
    μB.size ≤ P.muBound lam ∧ μC.size ≤ P.muBound lam

/-- Running the second stage `A_1` of a two-stage adversary: classical input `(1^λ, y_0, c)`
(first-stage output and classical part of the obfuscation), quantum input the retained register
`R1` of the first stage tensored with the quantum part of the obfuscation. -/
def stage2 {β : Type} [AddCommMonoid β] (A1 : QAlg G) (lam : ℕ) (y0 : Str) (ret : BiSt) (c : Str)
    (ρ : QSt) (f : Str → BiSt → β) : β :=
  A1.runSplit noO (tup [unary lam, y0, c]) (QSt.tensor ret.left ρ) f

/-- `E` over `ρ ← Obf(1^λ, C)` of the second stage and the two receivers' joint acceptance. -/
def obfStage (U : UPOScheme) (A1 : QAlg G) (lam : ℕ) (y0 : Str) (ret : BiSt) (C : BCirc)
    (f : Str → BiSt → ℝ) : ℝ :=
  ∑ c ∈ U.obfSupp lam C, stage2 A1 lam y0 ret c (U.obf lam C c) f

/-! ### Generalized UPO security (Definitions 33–34) -/

open Classical in
/-- **`Pr[GenUPO_{Π, A, D_X, C}(1^λ) = 1]`** (Definition 34, p. 58): `A_0(1^λ)` sends
`(k, μ_B, μ_C)` (retaining `R1`); `(x_B, x_C) ← D_X(1^λ)` (a distribution on tuples `(x_B, x_C)`),
`b ← {0,1}`; `ρ ← Obf(1^λ, C_k)` (padded to the common size) if `b = 0`,
`ρ ← Obf(1^λ, G*_{k,x_B,x_C,μ_B,μ_C})` if `b = 1`; `A_1` splits; `B` gets `x_B`, `C` gets `x_C`;
win iff `b̃_B = b̃_C = b`. -/
def genUPOWin (U : UPOScheme) (K : KeyedClass) (P : PunctKit) (Dx : ℕ → FDist)
    (A0 A1 B C : QAlg G) (lam : ℕ) : ℝ :=
  A0.runSplit noO (unary lam) QSt.unit fun y0 ret =>
    if ValidChoice K P lam y0 then
      let Ck := K.circ (comp y0 0)
      let μB := decBCd (comp y0 1)
      let μC := decBCd (comp y0 2)
      (Dx lam).exp fun xx =>
        ∑ b : Bool, (1 / 2 : ℝ) *
          obfStage U A1 lam y0 ret
            (if b then P.gp Ck (comp xx 0) (comp xx 1) μB μC else P.padTo Ck (P.size lam))
            fun y σ => jointAcc σ (fun n => B.povm noO (tup [unary lam, y, comp xx 0]) n (· = bstr b))
              (fun n => C.povm noO (tup [unary lam, y, comp xx 1]) n (· = bstr b))
    else 0

/-- **`D_X`-generalized UPO security** (Definition 34, eq. (65)): every QPT adversarial triplet
(with two-stage `A`) wins with probability at most `1/2 + negl(λ)`. -/
def GenUPOSecure (G : GateSet) (U : UPOScheme) (K : KeyedClass) (P : PunctKit) (Dx : ℕ → FDist) :
    Prop :=
  ∀ A0 A1 B C : QAlg G, NegBound (genUPOWin U K P Dx A0 A1 B C) fun _ => 1 / 2

/-- `D²`: `x_B, x_C ← D` independent (Remark 3). -/
def prodDist (D : ℕ → FDist) : ℕ → FDist :=
  fun lam => (D lam).sum fun x p => (D lam).sum fun x' q => Finsupp.single (tup [x, x']) (p * q)

/-- `ID_D`: `x ← D`, output `(x, x)` (Remark 3). -/
def diagDist (D : ℕ → FDist) : ℕ → FDist :=
  fun lam => (D lam).sum fun x p => Finsupp.single (tup [x, x]) p

/-- The uniform distribution on `X_λ = {0,1}^{ℓin(λ)}`. -/
def unifX (lin : ℕ → ℕ) : ℕ → FDist := fun lam => unifBits (lin lam)

/-! ### Correlated-challenge UPO security (Definitions 35–36) -/

/-- The components of a correlated UPO sampler output
`(z_aux, x_B, x_C, b_B, b_C, w_B, w_C)` (a 7-tuple; bits as one-bit strings). -/
def sZ (ω : Str) : Str := comp ω 0
/-- `x_B`. -/
def sXB (ω : Str) : Str := comp ω 1
/-- `x_C`. -/
def sXC (ω : Str) : Str := comp ω 2
/-- `b_B`. -/
def sBB (ω : Str) : Bool := comp ω 3 = bstr true
/-- `b_C`. -/
def sBC (ω : Str) : Bool := comp ω 4 = bstr true
/-- `w_B`. -/
def sWB (ω : Str) : Str := comp ω 5
/-- `w_C`. -/
def sWC (ω : Str) : Str := comp ω 6

open Classical in
/-- **A correlated UPO sampler with `κ`-entropic marginals** (Definition 35, p. 59) for inputs
`{0,1}^{ℓin(λ)}`: a QPT algorithm `Samp(1^λ)` whose outputs are well-formed 7-tuples with
`x_B, x_C ∈ X_λ`, such that (1) eq. (66): conditioned on every value of
`(z_aux, x_B, x_C, w_B, w_C)`, each challenge bit `b_X` is uniform, and (2)
`H̃∞(x_X | z_aux) ≥ κ(λ)` for `X ∈ {B, C}`. -/
def CorrSampler (Samp : QAlg G) (lin : ℕ → ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ lam, let d := Samp.outDist noO (unary lam)
    (∀ ω ∈ d.support, ∃ l : List Str, untuple ω = some l ∧ l.length = 7 ∧
      (sXB ω).length = lin lam ∧ (sXC ω).length = lin lam ∧
      (comp ω 3 = bstr false ∨ comp ω 3 = bstr true) ∧ (comp ω 4 = bstr false ∨ comp ω 4 = bstr true)) ∧
    (∀ (p : Str) (a : Bool),
      ∑ ω ∈ d.support.filter (fun ω => tup [sZ ω, sXB ω, sXC ω, sWB ω, sWC ω] = p ∧ sBB ω = a), d ω =
        (1 / 2) * ∑ ω ∈ d.support.filter (fun ω => tup [sZ ω, sXB ω, sXC ω, sWB ω, sWC ω] = p), d ω) ∧
    (∀ (p : Str) (a : Bool),
      ∑ ω ∈ d.support.filter (fun ω => tup [sZ ω, sXB ω, sXC ω, sWB ω, sWC ω] = p ∧ sBC ω = a), d ω =
        (1 / 2) * ∑ ω ∈ d.support.filter (fun ω => tup [sZ ω, sXB ω, sXC ω, sWB ω, sWC ω] = p), d ω) ∧
    κ lam ≤ avgMinEnt d sXB sZ ∧ κ lam ≤ avgMinEnt d sXC sZ

open Classical in
/-- **`Pr[Correlated-UPO_{Π, A, Samp, C}(1^λ) = 1]`** (Definition 36, p. 59–60):
`(z_aux, x_B, x_C, b_B, b_C, w_B, w_C) ← Samp(1^λ)`; `A_0(1^λ, z_aux)` sends `(k, μ_B, μ_C)`,
retaining `R1`; `G^{ac} ← Correlated-Puncture(k, x_B, x_C, b_B, b_C, μ_B, μ_C)`,
`ρ ← Obf(1^λ, G^{ac})`; `A_1` splits; `B` gets `(x_B, w_B)`, `C` gets `(x_C, w_C)`; win iff
`b̃_B = b_B` and `b̃_C = b_C`. -/
def corrUPOWin (U : UPOScheme) (K : KeyedClass) (P : PunctKit) (Samp A0 A1 B C : QAlg G)
    (lam : ℕ) : ℝ :=
  (Samp.outDist noO (unary lam)).exp fun ω =>
    A0.runSplit noO (tup [unary lam, sZ ω]) QSt.unit fun y0 ret =>
      if ValidChoice K P lam y0 then
        obfStage U A1 lam y0 ret
          (P.cp (K.circ (comp y0 0)) (sXB ω) (sXC ω) (sBB ω) (sBC ω)
            (decBCd (comp y0 1)) (decBCd (comp y0 2)))
          fun y σ => jointAcc σ
            (fun n => B.povm noO (tup [unary lam, y, sXB ω, sWB ω]) n (· = bstr (sBB ω)))
            (fun n => C.povm noO (tup [unary lam, y, sXC ω, sWC ω]) n (· = bstr (sBC ω)))
      else 0

/-- **`κ`-entropic correlated UPO security** (Definition 36, eq. (68)): for every correlated UPO
sampler with `κ`-entropic marginals and every QPT adversarial triplet, `Pr ≤ 1/2 + negl(λ)`. -/
def CorrUPOSecure (G : GateSet) (U : UPOScheme) (K : KeyedClass) (P : PunctKit) (κ : ℕ → ℝ) :
    Prop :=
  ∀ Samp : QAlg G, CorrSampler Samp K.lin κ →
    ∀ A0 A1 B C : QAlg G, NegBound (corrUPOWin U K P Samp A0 A1 B C) fun _ => 1 / 2

/-- Correlated UPO security **for a fixed sampler** `Samp` (as invoked in Theorem 30:
"correlated-UPO security for `Samp_PRCP`"). -/
def CorrUPOSecureFor (G : GateSet) (U : UPOScheme) (K : KeyedClass) (P : PunctKit) (Samp : QAlg G) :
    Prop :=
  ∀ A0 A1 B C : QAlg G, NegBound (corrUPOWin U K P Samp A0 A1 B C) fun _ => 1 / 2

/-! ### iO-security (Definition 37) -/

open Classical in
/-- **`Pr[b̃ = b]` in the iO-security experiment** (Definition 37, eq. (69)): `A_0(1^λ)` outputs
`(C_0, C_1, σ_aux)`; `b ← {0,1}`; `ρ_b ← Obf(1^λ, C_b)`; `A_1(σ_aux, ρ_b)` outputs `b̃`. -/
def ioUPOWin (U : UPOScheme) (A0 A1 : QAlg G) (lam : ℕ) : ℝ :=
  A0.runSplit noO (unary lam) QSt.unit fun y0 ret =>
    ∑ b : Bool, (1 / 2 : ℝ) * ∑ c ∈ U.obfSupp lam (decBCd (comp y0 (if b then 1 else 0))),
      stage2 A1 lam y0 ret c (U.obf lam (decBCd (comp y0 (if b then 1 else 0))) c)
        fun y σ => if y = bstr b then σ.tr else 0

open Classical in
/-- **iO-security for UPO** (Definition 37, p. 60) for the circuit class `supp`: for every QPT pair
`(A_0, A_1)` where `A_0` always outputs same-size circuits `C_0, C_1 ∈ supp λ` with
`C_0(x) = C_1(x)` for every input, `Pr[b̃ = b] ≤ 1/2 + negl(λ)`. -/
def IOSecureUPO (G : GateSet) (U : UPOScheme) (supp : ℕ → BCirc → Prop) : Prop :=
  ∀ A0 A1 : QAlg G,
    (∀ lam, A0.allSplit noO (unary lam) QSt.unit fun y0 _ =>
      ∃ C0 C1 : BCirc, decBC (comp y0 0) = some C0 ∧ decBC (comp y0 1) = some C1 ∧
        supp lam C0 ∧ supp lam C1 ∧ C0.size = C1.size ∧ FunEq C0 C1) →
    NegBound (ioUPOWin U A0 A1) fun _ => 1 / 2

/-! ### The construction of Section 10.1 -/

/-- Builders for the programs `Q_0, Q_1` of §10.1 with their sizes. -/
structure QBuilder where
  /-- `(M̂_0, C_k, K) ↦ Q_0`. -/
  build0 : BCirc → BCirc → Str → BCirc
  /-- `(M̂_1, K) ↦ Q_1`. -/
  build1 : BCirc → Str → BCirc
  /-- Size of `Q_0` as a function of `λ, |M̂_0|, |C_k|`. -/
  size0 : ℕ → ℕ → ℕ → ℕ
  /-- Size of `Q_1` as a function of `λ, |M̂_1|`. -/
  size1 : ℕ → ℕ → ℕ

open Classical in
/-- The builders are correct (pp. 82–83) for `V = 𝔽₂^{4n}`, inputs `{0,1}^{ℓin}`, outputs
`{0,1}^{ℓout}` and the PRF `F`: on input `(a, x)`, `Q_0` outputs `⊥` if `M̂_0(a) = 0` and otherwise
`F_K(x) ⊕ C_k(x)`; `Q_1` outputs `⊥` if `M̂_1(a) = 0` and otherwise `F_K(x)`. Outputs are
`0 ∥ value` and `⊥ = 1 ∥ 0^{ℓout}`. They are deterministic polynomial-time with the given sizes. -/
def QBuilder.Valid (qb : QBuilder) (F : PPRF) (n lin lout : ℕ → ℕ) : Prop :=
  (∀ lam (M0 Ck : BCirc) (K : Str),
      (qb.build0 M0 Ck K).WF ∧ (qb.build0 M0 Ck K).nIn = 4 * n lam + lin lam ∧
      (qb.build0 M0 Ck K).size = qb.size0 lam M0.size Ck.size ∧
      ∀ (a : Bits (4 * n lam)) (x : Bits (lin lam)),
        (qb.build0 M0 Ck K).eval (List.ofFn a ++ List.ofFn x) =
          if M0.eval (List.ofFn a) = [true]
          then false :: xorStr (F.eval (pair K (List.ofFn x))) (Ck.eval (List.ofFn x))
          else true :: List.replicate (lout lam) false) ∧
    (∀ lam (M1 : BCirc) (K : Str),
      (qb.build1 M1 K).WF ∧ (qb.build1 M1 K).nIn = 4 * n lam + lin lam ∧
      (qb.build1 M1 K).size = qb.size1 lam M1.size ∧
      ∀ (a : Bits (4 * n lam)) (x : Bits (lin lam)),
        (qb.build1 M1 K).eval (List.ofFn a ++ List.ofFn x) =
          if M1.eval (List.ofFn a) = [true] then false :: F.eval (pair K (List.ofFn x))
          else true :: List.replicate (lout lam) false) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧
      (∀ lam M0 Ck K, g (tup [unary lam, [false], M0.enc, Ck.enc, K]) = (qb.build0 M0 Ck K).enc) ∧
      ∀ lam M1 K, g (tup [unary lam, [true], M1.enc, K]) = (qb.build1 M1 K).enc

open Classical in
/-- **The UPO construction of §10.1** (pp. 82–83), with `V = 𝔽₂^{4n}`:
`Obf(1^λ, C)`: uniform `2n`-dimensional `A ≤ V`, uniform `s, t`; `M̂_0 ← iO(P_{A+s})`,
`M̂_1 ← iO(P_{A^⊥+t})`; `K ← PPRF.Gen(1^λ)`; `Q̂_0 ← iO(Q_0)`, `Q̂_1 ← iO(Q_1)`; output
`(|A_{s,t}⟩, Q̂_0, Q̂_1)` (classical part `(Q̂_0, Q̂_1)`). `Eval(ρ, x)`: evaluate `Q̂_0(·, x)` coherently
on the coset register and measure `y_0`, apply `H^{⊗4n}`, evaluate `Q̂_1(·, x)` and measure `y_1`,
apply `H^{⊗4n}`, output (the value part of) `y_0 ⊕ y_1`. (The paper takes `n := ⌈λ^c/3⌉`; here
`n` is a parameter.) -/
def upoConstr (O : Obfuscator) (F : PPRF) (n : ℕ → ℕ) (mem : MemBuilder) (qb : QBuilder) :
    UPOScheme where
  obfSupp lam C :=
    ((subspacesDim (4 * n lam) (2 * n lam)) ×ˢ (Finset.univ : Finset (F2V (4 * n lam) × F2V (4 * n lam)))).biUnion
      fun Ast => (obfDist O lam (mem (4 * n lam) Ast.1 Ast.2.1)).support.biUnion fun o0 =>
        (obfDist O lam (mem (4 * n lam) (perpF Ast.1) Ast.2.2)).support.biUnion fun o1 =>
          (pptDist F.gen (unary lam)).support.biUnion fun K =>
            (obfDist O lam (qb.build0 (decBCd o0) C K)).support.biUnion fun q0 =>
              (obfDist O lam (qb.build1 (decBCd o1) K)).support.image fun q1 => tup [q0, q1]
  obf lam C c :=
    ⟨4 * n lam,
      ∑ A ∈ subspacesDim (4 * n lam) (2 * n lam), ∑ s : F2V (4 * n lam), ∑ t : F2V (4 * n lam),
        (obfDist O lam (mem (4 * n lam) A s)).sum fun o0 p0 =>
          (obfDist O lam (mem (4 * n lam) (perpF A) t)).sum fun o1 p1 =>
            (pptDist F.gen (unary lam)).sum fun K pK =>
              (obfDist O lam (qb.build0 (decBCd o0) C K)).sum fun q0 r0 =>
                (obfDist O lam (qb.build1 (decBCd o1) K)).sum fun q1 r1 =>
                  if tup [q0, q1] = c then
                    (((p0 * p1 * pK * r0 * r1 / ((subspacesDim (4 * n lam) (2 * n lam)).card *
                      (2 : ℝ) ^ (4 * n lam) * (2 : ℝ) ^ (4 * n lam)) : ℝ) : ℂ) •
                      ofF2Mat (cosetState A s t))
                  else 0⟩
  eval lam c x k :=
    if h : k = 4 * n lam then
      h ▸ (let f : ℕ → F2V (4 * n lam) → Str := fun j a => (decBCd (comp c j)).eval (f2Str a ++ x)
        ∑ y0 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image (f 0),
          ∑ y1 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image (f 1),
            Finsupp.single (xorStr y0 y1).tail
              (ofF2Mat (valProj (f 0) y0 * hadamardN (4 * n lam) * valProj (f 1) y1 *
                hadamardN (4 * n lam) * valProj (f 0) y0)))
    else Finsupp.single [] 1

/-! ### The auxiliary-information generator of the proof of Theorem 24 (pp. 84, 87–88) -/

/-- `L(x)` for a function `L` given by its circuit description. -/
def evalDesc (L x : Str) : Str := (decBCd L).eval x

/-- **The auxiliary-information generator of the proof of Theorem 24** (pp. 87–88), for the
sampler `Samp`, the injective/lossy family `LF`, the universal hash family `H` (to
`{0,1}^m`, `m = 8n`): `Aux.Setup(1^λ)` samples `h_B, h_C ← H` and `L_B, L_C ← LF.Gen_loss(1^λ)`,
`pp = (L_B, L_C, h_B, h_C)`; `Aux.Gen(pp, A, u, v)` runs `Samp(1^λ)`, sets `Δ = b'_B ⊕ b'_C`,
`η_X = L_X(x_X)`, `str_X = msg(u, v) ⊕ h_X(x_X)` with `msg(u, v) = u ∥ v`, and outputs
`z_{1,B} = (z_aux, Δ, η_B, η_C, str_B, str_C)`, `z_{2,B} = (x_B, w_B)`, `z_{1,C} = ⊥`,
`z_{2,C} = (x_C, w_C)`. -/
def thm24Aux (Samp : QAlg G) (LF : LossyFam) (H : HashFam) : AuxGen where
  setup lam :=
    (pptDist H.keyGen (unary lam)).sum fun hB p1 => (pptDist H.keyGen (unary lam)).sum fun hC p2 =>
      (pptDist LF.genLoss (unary lam)).sum fun LB p3 =>
        (pptDist LF.genLoss (unary lam)).sum fun LC p4 =>
          Finsupp.single (tup [LB, LC, hB, hC]) (p1 * p2 * p3 * p4)
  gen lam pp _ u v :=
    (Samp.outDist noO (unary lam)).sum fun ω p =>
      Finsupp.single
        (tup [tup [sZ ω, bstr (xor (sBB ω) (sBC ω)), evalDesc (comp pp 0) (sXB ω),
            evalDesc (comp pp 1) (sXC ω), xorStr (u ++ v) (H.ev (pair (comp pp 2) (sXB ω))),
            xorStr (u ++ v) (H.ev (pair (comp pp 3) (sXC ω)))],
          tup [sXB ω, sWB ω], [], tup [sXC ω, sWC ω]]) p

/-- **The simulator of the proof of Theorem 24** (p. 87–88): `Aux.Sim(pp)` runs `Samp(1^λ)`,
computes `Δ, η_B, η_C`, discards `w_B, w_C`, samples independent uniform `U_B, U_C ∈ {0,1}^m`, and
outputs `z̃_{1,B} = (z_aux, Δ, η_B, η_C, U_B, U_C)` and `z̃_{1,C} = ⊥`. -/
def thm24Sim (Samp : QAlg G) (n : ℕ → ℕ) : ℕ → Str → FDist :=
  fun lam pp => (Samp.outDist noO (unary lam)).sum fun ω p =>
    (unifBits (8 * n lam)).sum fun UB q1 => (unifBits (8 * n lam)).sum fun UC q2 =>
      Finsupp.single
        (tup [tup [sZ ω, bstr (xor (sBB ω) (sBC ω)), evalDesc (comp pp 0) (sXB ω),
          evalDesc (comp pp 1) (sXC ω), UB, UC], []]) (p * q1 * q2)

end DecCosetMoE


