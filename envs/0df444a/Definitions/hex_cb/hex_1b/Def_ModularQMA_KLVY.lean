-- Prove2me | Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY
-- name    : ModularQMA_KLVY
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:58.587317+00:00
-- url     : https://prove2.me/theorems/cb1b4c5e-4e9e-5386-8d81-4e6a2f65c53d
-- title:
--   Pauli notation (Eq. (16)), Definitions 26–29, Lemma 37 form, blind delegation (Definition 38, Remark 39), KLVY compiler (Definitions 42–44), Protocols 1–7, honest Alice, prover model (§6.4)
-- statement:
--   $\sigma_w(a)=\bigotimes_i\sigma_{w_i}^{a_i}$ and $\pi^w_u$ (Eq. (16)) for $w\in\{1,X,Z\}^n$. X/Z Hamiltonians $H=1-\mathbb E_{w\sim D}\sum_{u\in Q(w)}\pi^w_u$ and reductions with the guarantees of Lemma 37 (polynomial-time computable, ground energy $\le\alpha(|x|)$ on yes, $\ge\beta(|x|)$ on no, $\beta-\alpha\ge1-\mathrm{negl}$, thresholds in $[0,1]$). Public circuits, circuit depth, blind classical delegation (Definition 38: PPT client, QPT server, correctness up to $X^rZ^s$ in diamond distance, security of the client's input; Remark 39's extra message). Game rounds and the generalized KLVY compiler (Definition 44). Alice and Bob questions (§6.1.1) and Protocols 1–6 (commutation, Magic Square anticommutation, Pauli braiding, mixed-versus-pure, Hamiltonian test, each test of Protocol 1 with probability 1/3); Protocol 7. Honest Alice's ideal measurements and circuits implementing them. The prover model of §6.4: post-measurement states $\psi^x$ after the blind delegation of Alice's question, Bob's POVMs $B^y_b$ at the prover's next move, pure-basis observables $W(a)$ (Definition 27), mixed-basis measurements post-processed to answer 0 where $w_i=1$ (Definition 26) and observables $O^w(a)$ (Definition 28), the state-dependent norm summed over branches.
--
--   **Formalization Note** Protocol 4 includes the Magic Square parity check on Alice's answers and compares Bob's value with $u_k$ for $i_k=j$ (the text's "$u_k=j$" is a typo); products of answer bits are XORs. The thresholds of Lemma 37 are functions of $|x|$ and lie in $[0,1]$, the range of the spectrum of $H$.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, §6.1–§6.4, pp. 35–48

import Mathlib
import Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments

set_option autoImplicit false

/-!
# Section 6: blind delegation, the generalized KLVY compiler, Protocols 1–7, the prover model

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §6.1 (pp. 35–41: Pauli notation and Eq. (16),
Definitions 26–29, Hamiltonian problems and the form of Lemma 37, Definition 38, Remark 39,
Definitions 42–44), §6.2 (pp. 42–46: Protocols 1–6), §6.3 (p. 47: Protocol 7), §6.4 (pp. 47–48:
the prover model, Alice's post-measurement states `ψ^x`, Bob's measurements).

Conventions. A Pauli label is `0 = 1`, `1 = X`, `2 = Z`. A nonlocal game round is sampled by a
program and consists of Alice's question, Bob's question, the answer lengths and the verification
predicate. The compiled verifier (Definition 44) runs the blind-delegation client on Alice's
question with Alice's circuit (Remark 39: one more message returns `a ⊕ r`), then sends Bob's
question in the clear. Bit outcomes `u` correspond to `±1` outcomes `(−1)^u`; a product of `±1`
outcomes is the XOR of the bits.
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-! ### Pauli matrices and projections (§6.1.1, Eq. (16)) -/

/-- A Pauli string `w ∈ {1, X, Z}^n` (`0 = 1`, `1 = X`, `2 = Z`). -/
abbrev PauliStr (n : ℕ) := Fin n → Fin 3

/-- Entries `⟨y|σ_l|z⟩` of the single-qubit Pauli `σ_l` (`σ_1 = 1`). -/
def sig1 (l : Fin 3) (y z : Bool) : ℂ :=
  if l = 1 then (if y ≠ z then 1 else 0)
  else if l = 2 then (if y = z then (if y then -1 else 1) else 0)
  else (if y = z then 1 else 0)

/-- `σ_w(a) = ⊗_i σ_{w_i}^{a_i}`. -/
def sigmaW {n : ℕ} (w : PauliStr n) (a : Basis n) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y z => ∏ i, if a i then sig1 (w i) (y i) (z i) else (if y i = z i then 1 else 0)

/-- `π^w_u = ⊗_i (1 + (−1)^{u_i} σ_{w_i})/2` (Eq. (16)). -/
def piW {n : ℕ} (w : PauliStr n) (u : Basis n) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y z => ∏ i,
    ((if y i = z i then (1 : ℂ) else 0) + (if u i then -1 else 1) * sig1 (w i) (y i) (z i)) / 2

/-- The constant Pauli string `W^n` for `W ∈ {X, Z}` (`true = Z`). -/
def constW (n : ℕ) (W : Bool) : PauliStr n := fun _ => if W then 2 else 1

/-- `A ⊗ 1_aux`. -/
def tensorId {n : ℕ} (aux : ℕ) (A : Matrix (Basis n) (Basis n) ℂ) :
    Matrix (Basis (n + aux)) (Basis (n + aux)) ℂ :=
  Matrix.of fun y z => if sndPart y = sndPart z then A (fstPart y) (fstPart z) else 0

/-- Code of a Pauli string (two bits per position). -/
def encPauli {n : ℕ} (w : PauliStr n) : Str :=
  (List.finRange n).flatMap fun i => [decide ((w i).val = 1), decide ((w i).val = 2)]

/-! ### X/Z Hamiltonians and the reduction of Lemma 37 (§6.1.3) -/

/-- An `n`-qubit Hamiltonian `H = 1 − E_{w∼D} Σ_{u ∈ Q(w)} π^w_u` (Lemma 37, Protocol 1): `D` is
the image of `dCoins` uniform bits under `dMap`, and `Q(w) ⊆ {0,1}^n`. -/
structure XZHam where
  /-- Qubits. -/
  n : ℕ
  /-- Random bits of the sampler of `D`. -/
  dCoins : ℕ
  /-- The sampler of `D`. -/
  dMap : Basis dCoins → PauliStr n
  /-- Membership in `Q(w)`. -/
  qset : PauliStr n → Basis n → Bool

/-- The Hamiltonian `H`. -/
def XZHam.H (h : XZHam) : Matrix (Basis h.n) (Basis h.n) ℂ :=
  1 - ∑ r : Basis h.dCoins, ((2 : ℂ) ^ h.dCoins)⁻¹ •
    ∑ u : Basis h.n, if h.qset (h.dMap r) u then piW (h.dMap r) u else 0

/-- A reduction from instances to Hamiltonian problems `(H, α, β)` (Definition 33). -/
structure XZReduction where
  /-- The Hamiltonian of an instance. -/
  ham : Str → XZHam
  /-- `α` as a function of the input length. -/
  α : ℕ → ℝ
  /-- `β` as a function of the input length. -/
  β : ℕ → ℝ

/-- The guarantees of Lemma 37 for the QMA promise problem `L` (`α, β` are functions of the
input length `|x|`, as in Lemma 37): `(H, α, β)` is computed from `x` in polynomial time
(`n = poly(|x|)`, `D` efficiently sampleable, `Q(w)` decidable in polynomial time), `x ∈ L_yes`
gives ground energy `≤ α(|x|)`, `x ∈ L_no` gives ground energy `≥ β(|x|)`, and
`β(|x|) − α(|x|) ≥ 1 − negl(|x|)`; the thresholds lie in the range `[0, 1]` of the spectrum of
`H = 1 − E_w Σ_{u∈Q(w)} π^w_u`. -/
def XZReduction.IsFor (R : XZReduction) (L : PromiseProblem) : Prop :=
  (∃ P : Polynomial ℕ, ∀ x, (R.ham x).n ≤ P.eval x.length ∧ (R.ham x).dCoins ≤ P.eval x.length) ∧
  (∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ x (r : Basis (R.ham x).dCoins), f (encList [x, toBits r]) = encPauli ((R.ham x).dMap r)) ∧
  (∃ g : Str → Str, PolyTimeComputable g ∧
    ∀ x (w : PauliStr (R.ham x).n) (u : Basis (R.ham x).n),
      g (encList [x, encPauli w, toBits u]) = [(R.ham x).qset w u]) ∧
  (∀ m, 0 ≤ R.α m ∧ R.β m ≤ 1) ∧
  (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ m, 1 - μ m ≤ R.β m - R.α m) ∧
  (∀ x ∈ L.yes, ∃ ρ, IsDensity ρ ∧ (((R.ham x).H * ρ).trace).re ≤ R.α x.length) ∧
  (∀ x ∈ L.no, ∀ ρ, IsDensity ρ → R.β x.length ≤ (((R.ham x).H * ρ).trace).re)

/-! ### Public circuits and blind classical delegation (Definition 38, Remark 39) -/

/-- A public quantum circuit `Q : {0,1}^{kx} × H_V → H_W`: a Clifford+T circuit on the classical
input register (`kx` qubits), the register `V` (`kb` qubits) and `ka` ancillas in `|0⟩`; its
output register `W` is the wires `oW`. -/
structure QCirc where
  /-- Classical input bits. -/
  kx : ℕ
  /-- `|V|`. -/
  kb : ℕ
  /-- Ancillas. -/
  ka : ℕ
  /-- `|W|`. -/
  ko : ℕ
  /-- The circuit. -/
  circ : Circ (kx + kb + ka)
  /-- The output register. -/
  oW : Fin ko ↪ Fin (kx + kb + ka)

/-- Code of a public circuit. -/
def QCirc.encode (Q : QCirc) : Str :=
  encNat Q.kx ++ encNat Q.kb ++ encNat Q.ka ++ encNat Q.ko ++ encodeGates Q.circ ++
    (List.ofFn fun i => encNat (Q.oW i).val).flatten

/-- Size. -/
def QCirc.size (Q : QCirc) : ℕ := Q.kx + Q.kb + Q.ka + Q.ko + Q.circ.length

/-- The depth of a circuit: gates are scheduled as early as possible; a gate starts after the
latest of its wires and adds one layer. -/
def cDepth {n : ℕ} (c : Circ n) : ℕ :=
  Finset.univ.sup <| c.foldl
    (fun lv g =>
      let m := Finset.univ.sup fun a => lv (g.targets a)
      fun w => if ∃ a, g.targets a = w then m + 1 else lv w)
    (fun _ => 0)

/-- `Z^s X^r` on the first `k` of `k + r'` qubits: `Z^s X^r |z⟩ = (−1)^{⟨s, z ⊕ r⟩} |z ⊕ r⟩`. -/
def pauliCorr {k r' : ℕ} (rk sk : Basis k) : Matrix (Basis (k + r')) (Basis (k + r')) ℂ :=
  Matrix.of fun y z =>
    if fstPart y = bxor (fstPart z) rk ∧ sndPart y = sndPart z then
      (if dotF2 sk (fstPart y) then -1 else 1) else 0

/-- The state of `(all wires, reference)` after `Q` on input `x` and `ρ_{VR}`, ancillas `|0⟩`. -/
def QCirc.applied (Q : QCirc) (x : Basis Q.kx) {r : ℕ}
    (ρ : Matrix (Basis (Q.kb + r)) (Basis (Q.kb + r)) ℂ) :
    Matrix (Basis (Q.kx + Q.kb + Q.ka + r)) (Basis (Q.kx + Q.kb + Q.ka + r)) ℂ :=
  let N := Q.kx + Q.kb + Q.ka
  let inp : Matrix (Basis (N + r)) (Basis (N + r)) ℂ := Matrix.of fun y z =>
    if fstPart (fstPart (fstPart y)) = x ∧ fstPart (fstPart (fstPart z)) = x ∧
        sndPart (fstPart y) = zeroBasis Q.ka ∧ sndPart (fstPart z) = zeroBasis Q.ka then
      ρ (Fin.append (sndPart (fstPart (fstPart y))) (sndPart y))
        (Fin.append (sndPart (fstPart (fstPart z))) (sndPart z))
    else 0
  conjM (circuitMatrix (Q.circ.map (Instr.mapWires (Fin.castAddEmb r)))) inp

/-- The ideal map `IDEAL[Q, x] ⊗ id_R` on `ρ_{VR}`: the state of `W R`. -/
def QCirc.idealOut (Q : QCirc) (x : Basis Q.kx) {r : ℕ}
    (ρ : Matrix (Basis (Q.kb + r)) (Basis (Q.kb + r)) ℂ) :
    Matrix (Basis (Q.ko + r)) (Basis (Q.ko + r)) ℂ :=
  ptraceKeep (fun i : Fin (Q.ko + r) =>
      if h : i.val < Q.ko then Fin.castAdd r (Q.oW ⟨i.val, h⟩)
      else Fin.natAdd (Q.kx + Q.kb + Q.ka) ⟨i.val - Q.ko, by omega⟩)
    (Q.applied x ρ)

/-- The honest server of a blind delegation protocol for `Q`: its register is `V` (`kb` qubits)
followed by `work` qubits in `|0⟩`; its output register `W` is the wires `oW`. -/
structure HonestBD (kb ko : ℕ) where
  /-- Message register. -/
  nM : ℕ
  /-- Work qubits. -/
  work : ℕ
  /-- Moves. -/
  moves : ℕ
  /-- The circuits. -/
  circ : Fin moves → Circ (nM + (kb + work))
  /-- The output register. -/
  oW : Fin ko ↪ Fin (kb + work)

/-- The honest server on input `ρ_{VR}` (the reference `R`, `r` qubits, is never touched). -/
def HonestBD.withInput {kb ko : ℕ} (H : HonestBD kb ko) (r : ℕ)
    (ρ : Matrix (Basis (kb + r)) (Basis (kb + r)) ℂ) : Server :=
  (⟨H.nM, kb + H.work, 0, H.moves, H.circ⟩ : Server).withRef r
    (Matrix.of fun y z =>
      if sndPart (fstPart y) = zeroBasis H.work ∧ sndPart (fstPart z) = zeroBasis H.work then
        ρ (Fin.append (fstPart (fstPart y)) (sndPart y)) (Fin.append (fstPart (fstPart z)) (sndPart z))
      else 0)

/-- A blind classical delegation scheme: the client `C(1^λ, Q, x)` (canonical, input
`encList [|Q|, x]`) outputs the keys `r ‖ s` (`2·ko` bits), and the honest server
`S(1^λ, Q, V)`. -/
structure BDScheme where
  /-- The client. -/
  C : ℕ → Str → CVer
  /-- The honest server. -/
  S : (lam : ℕ) → (Q : QCirc) → HonestBD Q.kb Q.ko

/-- The client program for `Q` and `x`. -/
def BDScheme.client (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (x : Str) : VProg Str :=
  (Pi.C lam (encList [Q.encode, x])).toProg

/-- **Definition 38** (blind classical delegation of quantum computation): the client is PPT and
the honest server QPT (in `λ + |Q|`); **correctness**: for every polynomial-size circuit family
`Q`, running the protocol and applying `X^r Z^s` to `W` (equal to `Z^s X^r` up to a global phase, which does
not change the state) realizes `Q(x, ·)` up to diamond distance
`negl(λ)` (trace distance after the map on every `ρ_{VR}`, uniformly in `x` and `R`);
**security**: for every polynomial-size circuit family `Q`, QPT adversary and inputs `x₀, x₁`
(of polynomial length), the adversary's final bit (a QPT measurement of its register) has
negligible advantage. -/
def BDScheme.IsBlindDelegation (Pi : BDScheme) : Prop :=
  CVer.IsPPT Pi.C ∧
    (∃ P : Polynomial ℕ, ∀ lam Q, (Pi.S lam Q).nM + (Pi.S lam Q).work +
      circSize (Pi.S lam Q).circ ≤ P.eval (lam + Q.encode.length)) ∧
    (∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam (x : Basis (Q lam).kx) (r : ℕ)
        (ρ : Matrix (Basis ((Q lam).kb + r)) (Basis ((Q lam).kb + r)) ℂ), IsDensity ρ →
        let Hs := Pi.S lam (Q lam)
        let srv := Hs.withInput r ρ
        let keep : Fin ((Q lam).ko + r) → Fin srv.nP := fun i =>
          if h : i.val < (Q lam).ko then Fin.castAdd r (Hs.oW ⟨i.val, h⟩)
          else Fin.natAdd ((Q lam).kb + Hs.work) ⟨i.val - (Q lam).ko, by omega⟩
        traceDist
          ((exec (Pi.client lam (Q lam) (toBits x)) srv).map fun br =>
            conjM (pauliCorr (r' := r) (ofBits (Q lam).ko br.1)
              (ofBits (Q lam).ko (br.1.drop (Q lam).ko)))
              (ptraceKeep keep br.2.2)).sum
          ((Q lam).idealOut x ρ) ≤ μ lam) ∧
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
      ∀ A : ℕ → Server, IsQPTServer A → ∀ x0 x1 : ℕ → Str,
        PolyBound (fun lam => (x0 lam).length + (x1 lam).length) →
        ∀ D : (lam : ℕ) → QDist (A lam).nP, IsQPTDist D →
          Negligible fun lam =>
            |(D lam).accept (stateOf (exec (Pi.client lam (Q lam) (x0 lam)) (A lam))) -
              (D lam).accept (stateOf (exec (Pi.client lam (Q lam) (x1 lam)) (A lam)))|

/-- The round complexity of the scheme is `poly(D, λ)`, `D` the depth of the delegated circuit
(the property of the [BK25] protocol stated in Claim 41). -/
def BDScheme.RoundsPolyDepth (Pi : BDScheme) : Prop :=
  ∃ P : Polynomial ℕ, ∀ lam (Q : QCirc) (x : Str),
    (Pi.client lam Q x).RoundsWithin (P.eval (lam + cDepth Q.circ))

/-- The blind-delegation phase with classical output (Remark 39): the client runs with input `x`;
the server then sends `y ⊕ r` (`ko` bits) and the client outputs `a = y`. -/
def delegPhase (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (x : Str) : VProg Str :=
  (Pi.client lam Q x).bind fun o => .send [] Q.ko fun yr =>
    .ret (toBits (bxor (ofBits Q.ko yr) (ofBits Q.ko o)))

/-! ### Nonlocal games and the generalized KLVY compiler (Definitions 42–44) -/

/-- One round of a nonlocal game: Alice's question, Bob's question, the answer lengths, and the
verification predicate `V(x, y, a, b)` (as a function of the answers). -/
structure GameRound where
  /-- Alice's question. -/
  xA : Str
  /-- Bob's question. -/
  yB : Str
  /-- Alice's answer length. -/
  la : ℕ
  /-- Bob's answer length. -/
  lb : ℕ
  /-- The predicate. -/
  pred : Str → Str → Bool

/-- **Definition 44** (the generalized KLVY compiler): the verifier samples a round of the game
`G`, runs the blind delegation of Alice's circuit `Q` on her question (classical output `a`),
sends Bob's question in the clear, receives `b` and outputs `V(x, y, a, b)` (`[1]` = accept). -/
def klvyProg (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (G : VProg GameRound) : VProg Str :=
  G.bind fun g => (delegPhase Pi lam Q g.xA).bind fun a =>
    .send g.yB g.lb fun b => .ret [g.pred (a.take g.la) b]

/-! ### Questions (§6.1.1) and Protocols 1–6 (§6.2) -/

/-- Alice question `(a, b)`: measure `σ_Z(a)` and `σ_X(b)`. -/
def aqAB {n : ℕ} (a b : Basis n) : Str := [false, false, false] ++ toBits a ++ toBits b
/-- Alice question `(MS, a, b, i₁, i₂, i₃)`. -/
def aqMS {n : ℕ} (a b : Basis n) (i1 i2 i3 : Fin 9) : Str :=
  [false, false, true] ++ toBits a ++ toBits b ++ encNat i1 ++ encNat i2 ++ encNat i3
/-- Alice question `W ∈ {X, Z}` (`true = Z`). -/
def aqBasis (W : Bool) : Str := [false, true, false, W]
/-- Alice question `w` (mixed basis). -/
def aqMixed {n : ℕ} (w : PauliStr n) : Str := [false, true, true] ++ encPauli w
/-- Alice question `tele`. -/
def aqTele : Str := [true, false, false]
/-- Bob question `W ∈ {X, Z}`. -/
def bqBasis (W : Bool) : Str := [false, false, W]
/-- Bob question `(MS, a, b, j)`. -/
def bqMS {n : ℕ} (a b : Basis n) (j : Fin 9) : Str :=
  [false, true] ++ toBits a ++ toBits b ++ encNat j
/-- Bob question `w`. -/
def bqMixed {n : ℕ} (w : PauliStr n) : Str := [true] ++ encPauli w

/-- **Protocol 3** (commutation test) with questions `a, b`: Alice gets `(a, b)` and answers
`(u_a, u_b)`; Bob gets a uniform `W ∈ {X, Z}` and answers `v ∈ {0,1}^n`; for `W = Z` accept iff
`⊕_{i: a_i = 1} v_i = u_a`, for `W = X` iff `⊕_{i: b_i = 1} v_i = u_b`. -/
def commTest (n : ℕ) (a b : Basis n) : VProg GameRound :=
  .coin 1 fun Wb =>
    let W := Wb 0
    .ret ⟨aqAB a b, bqBasis W, 2, n, fun u v =>
      if W then dotF2 a (ofBits n v) == u.getD 0 false
      else dotF2 b (ofBits n v) == u.getD 1 false⟩

/-- The cells (indices `0 … 8` for cells `1 … 9`) of the row (`col = false`) or column
(`col = true`) through cell `j`. -/
def msLine (j : Fin 9) (col : Bool) (k : Fin 3) : Fin 9 :=
  if col then ⟨j.val % 3 + 3 * k.val, by omega⟩ else ⟨3 * (j.val / 3) + k.val, by omega⟩

/-- **Protocol 4** (anticommutation test, Magic Square) with questions `a, b`: a uniform cell
`j ∈ [9]` and a uniform row or column through it; Alice measures the three cells; Bob is asked `Z`
(cell 2, compared through `⊕_{i:a_i=1} v_i`), `X` (cell 4, through `⊕_{i:b_i=1} v_i`) or
`(MS, a, b, j)`; accept iff Bob's value equals Alice's answer `u_k` for the `k` with `i_k = j`,
and Alice's answers satisfy the Magic Square parity (`u₁ ⊕ u₂ ⊕ u₃ = 0` for a row, `1` for a
column). -/
def anticommTest (n : ℕ) (a b : Basis n) : VProg GameRound :=
  .samp 8 fun j => .coin 1 fun cb =>
    let col := cb 0
    let pos : ℕ := if col then j.val / 3 else j.val % 3
    let bob : Str × ℕ × (Str → Bool) :=
      if j.val = 1 then (bqBasis true, n, fun v => dotF2 a (ofBits n v))
      else if j.val = 3 then (bqBasis false, n, fun v => dotF2 b (ofBits n v))
      else (bqMS a b j, 1, fun v => v.getD 0 false)
    .ret ⟨aqMS a b (msLine j col 0) (msLine j col 1) (msLine j col 2), bob.1, 3, bob.2.1,
      fun u v => (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == col) &&
        (bob.2.2 v == u.getD pos false)⟩

/-- **Protocol 2** (Pauli braiding test): uniform `a, b ∈ {0,1}^n`; the commutation test if
`a · b = 0`, the anticommutation test if `a · b = 1`. -/
def braidTest (n : ℕ) : VProg GameRound :=
  .coin (n + n) fun ab =>
    if dotF2 (fstPart ab) (sndPart ab) then anticommTest n (fstPart ab) (sndPart ab)
    else commTest n (fstPart ab) (sndPart ab)

/-- **Protocol 5** (mixed-versus-pure basis test) for `D`: Alice gets a uniform `W ∈ {X, Z}` and
answers `u ∈ {0,1}^n`; with a uniform bit `b`: if `b = 0` Bob gets `W` and the verifier accepts
iff `u = v`; if `b = 1` Bob gets `w ← D` and the verifier accepts iff `u_i = v_i` for all `i` with
`w_i = W`. -/
def mixedPureTest (h : XZHam) : VProg GameRound :=
  .coin 1 fun Wb => .coin 1 fun bb =>
    let W := Wb 0
    if bb 0 then .coin h.dCoins fun r =>
      let w := h.dMap r
      .ret ⟨aqBasis W, bqMixed w, h.n, h.n, fun u v =>
        decide (∀ i : Fin h.n, w i = (if W then 2 else 1) → u.getD i false = v.getD i false)⟩
    else .ret ⟨aqBasis W, bqBasis W, h.n, h.n, fun u v => ofBits h.n u == ofBits h.n v⟩

/-- **Protocol 6** (Hamiltonian test) for `D` and `Q(·)`: Alice gets `tele` and answers
`u_x, u_z ∈ {0,1}^n`; Bob gets `w ← D` and answers `v`; with `s_i = v_i ⊕ (u_x)_i 1[w_i = Z] ⊕
(u_z)_i 1[w_i = X]` for `w_i ≠ 1` and `s_i = 0` for `w_i = 1`, accept iff `s ∈ Q(w)`. -/
def hamTest (h : XZHam) : VProg GameRound :=
  .coin h.dCoins fun r =>
    let w := h.dMap r
    .ret ⟨aqTele, bqMixed w, h.n + h.n, h.n, fun u v =>
      h.qset w fun i =>
        if (w i).val = 0 then false
        else xor (xor (v.getD i false) ((u.getD i false) && (w i).val = 2))
          ((u.getD (h.n + i) false) && (w i).val = 1)⟩

/-- **Protocol 1** (the nonlocal game for QMA) for the Hamiltonian `h`: each of the Pauli braiding
test, the mixed-versus-pure basis test and the Hamiltonian test with probability `1/3`. -/
def protocol1 (h : XZHam) : VProg GameRound :=
  .samp 2 fun t =>
    if t.val = 0 then braidTest h.n else if t.val = 1 then mixedPureTest h else hamTest h

/-! ### Honest Alice (Protocol 1, Claim 45) -/

/-- `1 ⊗ M` on `1 + n` qubits. -/
def onLast {n : ℕ} (M : Matrix (Basis n) (Basis n) ℂ) : Matrix (Basis (1 + n)) (Basis (1 + n)) ℂ :=
  Matrix.of fun y z => if fstPart y = fstPart z then M (sndPart y) (sndPart z) else 0

/-- `m ⊗ M` on `1 + n` qubits. -/
def kronOp {n : ℕ} (m : Matrix (Basis 1) (Basis 1) ℂ) (M : Matrix (Basis n) (Basis n) ℂ) :
    Matrix (Basis (1 + n)) (Basis (1 + n)) ℂ :=
  Matrix.of fun y z => m (fstPart y) (fstPart z) * M (sndPart y) (sndPart z)

/-- Single-qubit `σ_l`. -/
def sigQ (l : Fin 3) : Matrix (Basis 1) (Basis 1) ℂ := Matrix.of fun y z => sig1 l (y 0) (z 0)

/-- The Magic Square observables of Protocol 4 (cells `1 … 9` at indices `0 … 8`), on the first
EPR qubit and the last `n`:
`σZ⊗1, 1⊗σZ(a), σZ⊗σZ(a) / 1⊗σX(b), σX⊗1, σX⊗σX(b) / −σZ⊗σX(b), −σX⊗σZ(a), −σZσX⊗σZ(a)σX(b)`. -/
def msObs {n : ℕ} (a b : Basis n) (j : Fin 9) : Matrix (Basis (1 + n)) (Basis (1 + n)) ℂ :=
  let Za := sigmaW (constW n true) a
  let Xb := sigmaW (constW n false) b
  match j.val with
  | 0 => kronOp (sigQ 2) 1
  | 1 => kronOp 1 Za
  | 2 => kronOp (sigQ 2) Za
  | 3 => kronOp 1 Xb
  | 4 => kronOp (sigQ 1) 1
  | 5 => kronOp (sigQ 1) Xb
  | 6 => -kronOp (sigQ 2) Xb
  | 7 => -kronOp (sigQ 1) Za
  | _ => -kronOp (sigQ 2 * sigQ 1) (Za * Xb)

/-- The projector `(1 + (−1)^u O)/2`. -/
def obsProj {ι : Type} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) (u : Bool) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (1 + (if u then (-1 : ℂ) else 1) • O)

/-- An operator on the EPR halves `(e₀, e₁, …, e_n)` of Alice's register `V = (e₀, …, e_n,
w₁, …, w_n)` (witness qubits `w_i` last). -/
def onEPR {n : ℕ} (M : Matrix (Basis (1 + n)) (Basis (1 + n)) ℂ) :
    Matrix (Basis (1 + n + n)) (Basis (1 + n + n)) ℂ :=
  Matrix.of fun y z => if sndPart y = sndPart z then M (fstPart y) (fstPart z) else 0

/-- The Bell projector of the teleportation measurement with outcomes `(u_x, u_z)` on the pairs
`(w_i, e_i)`: `|β_{x,z}⟩ = (X^x Z^z ⊗ 1)|Φ⁺⟩`, so that Bob's half becomes `X^{u_x} Z^{u_z}|ψ⟩`
(up to sign). -/
def teleProj {n : ℕ} (ux uz : Basis n) : Matrix (Basis (1 + n + n)) (Basis (1 + n + n)) ℂ :=
  let β : Bool → Bool → Bool → Bool → ℂ := fun x zz p q =>
    if p = xor q x then (if zz && q then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)) else 0
  Matrix.of fun y z => (if fstPart (fstPart y) = fstPart (fstPart z) then 1 else 0) *
    ∏ i : Fin n, β (ux i) (uz i) (sndPart y i) (sndPart (fstPart y) i) *
      star (β (ux i) (uz i) (sndPart z i) (sndPart (fstPart z) i))

open Classical in
/-- Honest Alice's measurement on her register `V` (`1 + n + n` qubits) for a question of
Protocol 1: the answer length and the projector of each answer. `none` for strings that are not
questions of Protocol 1 (and for `(a, b)` with `a · b = 1` or Magic Square lines with
`a · b = 0`, which Protocol 1 never asks). -/
def aliceMeas (n : ℕ) (q : Str) :
    Option (ℕ × (Str → Matrix (Basis (1 + n + n)) (Basis (1 + n + n)) ℂ)) :=
  if h : ∃ a b : Basis n, q = aqAB a b ∧ dotF2 a b = false then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    some (2, fun u => onEPR (onLast (obsProj (sigmaW (constW n true) a) (u.getD 0 false) *
      obsProj (sigmaW (constW n false) b) (u.getD 1 false))))
  else if h : ∃ (a b : Basis n) (j : Fin 9) (col : Bool), q = aqMS a b (msLine j col 0)
      (msLine j col 1) (msLine j col 2) ∧ dotF2 a b = true then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    let j := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let col := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))
    some (3, fun u => onEPR (obsProj (msObs a b (msLine j col 0)) (u.getD 0 false) *
      obsProj (msObs a b (msLine j col 1)) (u.getD 1 false) *
      obsProj (msObs a b (msLine j col 2)) (u.getD 2 false)))
  else if h : ∃ W : Bool, q = aqBasis W then
    some (n, fun u => onEPR (onLast (piW (constW n (Classical.choose h)) (ofBits n u))))
  else if h : ∃ w : PauliStr n, q = aqMixed w then
    some (n, fun u => onEPR (onLast (piW (Classical.choose h) (ofBits n u))))
  else if q = aqTele then
    some (n + n, fun u => teleProj (ofBits n u) (ofBits n (u.drop n)))
  else none

/-- A circuit for Alice in Protocol 1 on `n`-qubit Hamiltonians: classical input `kx` bits (the
question, padded), register `V` of `1 + n + n` qubits, `ka` ancillas, output wires `oW`. -/
structure AliceCirc (n : ℕ) where
  /-- Question bits. -/
  kx : ℕ
  /-- Ancillas. -/
  ka : ℕ
  /-- Output bits. -/
  ko : ℕ
  /-- The circuit. -/
  circ : Circ (kx + (1 + n + n) + ka)
  /-- The output wires. -/
  oW : Fin ko ↪ Fin (kx + (1 + n + n) + ka)

/-- The public circuit of Alice's circuit. -/
def AliceCirc.toQCirc {n : ℕ} (A : AliceCirc n) : QCirc := ⟨A.kx, 1 + n + n, A.ka, A.ko, A.circ, A.oW⟩

/-- `A` implements honest Alice's measurement: for every question `q` of Protocol 1 (padded into
the `kx` input bits, `|q| ≤ kx`), every reference `R` and every state `ρ` on `V R`, the reference's
state on the branches where the first `la` output bits equal `u` is `Tr_V[(P_u ⊗ 1_R)ρ]`. -/
def AliceCirc.ImplementsHonest {n : ℕ} (A : AliceCirc n) : Prop :=
  ∀ q : Str, ∀ m ∈ aliceMeas n q, q.length ≤ A.kx ∧ m.1 ≤ A.ko ∧
    ∀ (r : ℕ) (ρ : Matrix (Basis (1 + n + n + r)) (Basis (1 + n + n + r)) ℂ), IsDensity ρ →
      ∀ u : Basis m.1,
        ptraceKeep (fun i : Fin r => Fin.natAdd (A.kx + (1 + n + n) + A.ka) i)
          (∑ o : Basis A.ko, if (toBits o).take m.1 = toBits u then
            conjM (outcomeProj ((List.finRange A.ko).map fun i => Fin.castAdd r (A.oW i))
              (toBits o)) (A.toQCirc.applied (ofBits A.kx q) ρ) else 0) =
        ptraceKeep (fun i : Fin r => Fin.natAdd (1 + n + n) i)
          (Matrix.of fun y z => ∑ v : Basis (1 + n + n + r),
            (Matrix.of fun y' z' : Basis (1 + n + n + r) =>
              if sndPart y' = sndPart z' then m.2 (toBits u) (fstPart y') (fstPart z') else 0) y v *
              ρ v z)

/-! ### The compiled protocol (Protocol 7) and the prover model (§6.3, §6.4) -/

/-- **Protocol 7**: Protocol 1 for the Hamiltonian of the instance `x` under the generalized KLVY
compiler with the blind delegation scheme `Π` and Alice's circuit `A x`. -/
def protocol7 (Pi : BDScheme) (R : XZReduction) (A : (x : Str) → AliceCirc (R.ham x).n)
    (lam : ℕ) (x : Str) : VProg Str :=
  klvyProg Pi lam (A x).toQCirc (protocol1 (R.ham x))

/-- Success probability of a prover in the compiled game `G`. -/
def compiledSucc (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (G : VProg GameRound) (S : Server) : ℝ :=
  acceptProbP (klvyProg Pi lam Q G) S

/-- The branches after Alice's (blind) measurement for Alice question `x` (§6.4): the client's
decoded answer `a`, the prover's next move and its register. The post-measurement state is
`ψ^x = Σ_a ψ^x_a`. -/
def postAlice (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (x : Str) (S : Server) :
    List (Branch Str S.nP) :=
  exec (delegPhase Pi lam Q x) S

/-- `ψ^x`. -/
def psiX (Pi : BDScheme) (lam : ℕ) (Q : QCirc) (x : Str) (S : Server) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  stateOf (postAlice Pi lam Q x S)

/-- Bob's measurement (§6.4) at the prover's move `j` for question `y` with answer length `lb`:
the POVM element of answer `b`, `B^y_b = Σ_{a': a'[0,lb) = b} K_{a'}† K_{a'}` with
`K_{a'} = (⟨a'| ⊗ 1) U_j (|y⟩ ⊗ 1)`. -/
def bobPOVM (S : Server) (j : ℕ) (y : Str) (lb : ℕ) (b : Str) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  ∑ a' : Basis S.nM, if (toBits a').take lb = b then
    let K : Matrix (Basis S.nP) (Basis S.nP) ℂ := Matrix.of fun p q =>
      S.unitary j (Fin.append a' p) (Fin.append (ofBits S.nM y) q)
    Kᴴ * K else 0

/-- **Definition 27**: Bob's pure-basis observables `W(a) = Σ_u (−1)^{u·a} P^W_u` on
`n`-bit answers (`W = Z` for `true`). -/
def pureObs (S : Server) (j n : ℕ) (W : Bool) (a : Basis n) : Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  ∑ u : Basis n, (if dotF2 u a then (-1 : ℂ) else 1) • bobPOVM S j (bqBasis W) n (toBits u)

/-- **Definition 26** (2): Bob's mixed-basis measurement `{M^w_u}`, post-processed to answer `0`
where `w_i = 1`. -/
def mixedPOVM (S : Server) (j n : ℕ) (w : PauliStr n) (u : Basis n) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  ∑ u' : Basis n, if (fun i => if (w i).val = 0 then false else u' i) = u then
    bobPOVM S j (bqMixed w) n (toBits u') else 0

/-- **Definition 28**: `O^w(a) = Σ_u (−1)^{a·u} M^w_u`. -/
def mixedObs (S : Server) (j n : ℕ) (w : PauliStr n) (a : Basis n) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  ∑ u : Basis n, (if dotF2 a u then (-1 : ℂ) else 1) • mixedPOVM S j n w u

/-- `Σ_branches ‖A_j‖²_{ψ_branch}` (Definition 29), each branch with the operator of the
prover's next move `j`. -/
def brNorm {α : Type} {n : ℕ} (l : List (Branch α n)) (A : ℕ → Matrix (Basis n) (Basis n) ℂ) : ℝ :=
  (l.map fun b => sdNormSq (A b.2.1) b.2.2).sum

end ModularQMA

end


