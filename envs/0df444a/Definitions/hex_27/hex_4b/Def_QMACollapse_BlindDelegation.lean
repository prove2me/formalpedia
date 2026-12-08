-- Prove2me | Definitions.hex_27.hex_4b.Def_QMACollapse_BlindDelegation
-- name    : QMACollapse_BlindDelegation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:14.621071+00:00
-- url     : https://prove2.me/theorems/274bfc9d-da0a-568d-9c57-41c70e619b9c
-- title:
--   Blind delegation of quantum computation (Definition 5.4), public Clifford+T circuits and their T-depth
-- statement:
--   **Public circuits.** $Q:XB\to O$ is a Clifford+T circuit on the classical input register $X$, the quantum input register $B$ and ancillas in $|0\rangle$, with output register $O$ (other wires discarded). Its T-depth $\delta$ is the number of $T$ layers when gates are scheduled as early as possible.
--
--   **Definition 5.4 (pp. 20–21).** A blind delegation scheme gives, for every security parameter and public circuit $Q$, a client (private classical input $x$; output either abort or one-time-pad keys $(r,s)$) and an honest server (input register $B$, output register $O$).
--   - *Correctness:* for every $x$, reference $R$ and $\rho_{BR}$, the server's output and reference after the client's correction $Z^sX^r$ on $O$ when it does not abort, with abort an orthogonal flag, is within trace distance $\mathrm{negl}(\lambda)$ of $(Q\otimes I_R)(|x\rangle\langle x|_X\otimes\rho_{BR})$ embedded in the non-abort subspace.
--   - *Blindness:* for every QPT server (with any input $\rho_{BR}$ in its initial state) and all inputs $x_0,x_1$ of the same length, the views (the server's entire register, which contains $R$, and the abort flag) are computationally indistinguishable.
--   - The client always outputs abort or keys (well-formedness).
--   - *Round complexity* $\mathrm{poly}(\lambda,\delta)$: at most $C(\lambda+\delta+2)^k$.
--   - *Efficiency:* the client is generated from $(1^\lambda,Q)$ in polynomial time; the honest server has size polynomial in $\lambda+|Q|$.
--
--   **Formalization Note** The public circuit is given as public input (its code), so a scheme is uniform in $Q$; a polynomial-size family $Q_\lambda$ selects one protocol per family.
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §5.1, Definition 5.4, pp. 20–21

import Mathlib
import Definitions.hex_79.hex_55.Def_QMACollapse_Interaction

set_option autoImplicit false

/-!
# Blind delegation of quantum computation (Definition 5.4)

Bartusek–Malavolta, arXiv:2609.35633v1, §5.1 (pp. 20–21, Definition 5.4) and the T-depth used in
Lemmas 5.5 and 5.6.

A blind delegation protocol is a protocol whose public input is (the code of) a circuit `Q`; the
client has a private classical input `x`, the honest server a quantum input on `B` and an output
register `O`. The client outputs either `abort` (the string `[1]`) or one-time-pad keys `(r, s)`
(the string `0 r s`). A *scheme* is a uniform family of such protocols, one for every circuit.
-/

noncomputable section

namespace QMACollapse

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-! ### Public circuits -/

/-- A public quantum circuit `Q : XB → O` (Definition 5.4): a Clifford+T circuit on the classical
input register `X` (`kx` qubits), the quantum input register `B` (`kb` qubits) and `ka` ancillas
in `|0⟩`, whose output register `O` is the wires `oW`; the other wires are discarded. -/
structure QCirc where
  /-- `|X|`. -/
  kx : ℕ
  /-- `|B|`. -/
  kb : ℕ
  /-- Ancillas. -/
  ka : ℕ
  /-- `|O|`. -/
  ko : ℕ
  /-- The circuit. -/
  circ : Circ (kx + kb + ka)
  /-- The output register. -/
  oW : Fin ko ↪ Fin (kx + kb + ka)

/-- Code of a public circuit. -/
def QCirc.encode (Q : QCirc) : Str :=
  encNat Q.kx ++ encNat Q.kb ++ encNat Q.ka ++ encNat Q.ko ++ encodeGates Q.circ ++
    (List.ofFn fun i => encNat (Q.oW i).val).flatten

/-- Size of a public circuit. -/
def QCirc.size (Q : QCirc) : ℕ := Q.kx + Q.kb + Q.ka + Q.ko + Q.circ.length

/-- A polynomial-size circuit family. -/
def IsPolySizeCirc (Q : ℕ → QCirc) : Prop := PolyBound fun lam => (Q lam).size

/-- The T-depth of a Clifford+T circuit: gates are scheduled as early as possible, each wire
carrying the number of `T` layers before it; a gate starts after the latest of its wires and a
`T` gate (position `2` of `{H, CNOT, T}`) adds one layer. -/
def tDepth {n : ℕ} (c : Circ n) : ℕ :=
  Finset.univ.sup <| c.foldl
    (fun lv g =>
      let m := Finset.univ.sup fun a => lv (g.targets a)
      let m' := if g.gate.val = 2 then m + 1 else m
      fun w => if ∃ a, g.targets a = w then m' else lv w)
    (fun _ => 0)

/-! ### Partial traces, Pauli corrections -/

/-- Partial trace keeping the wires `keep` (in order) of an `N`-qubit operator. -/
def ptraceKeep {N k : ℕ} (keep : Fin k → Fin N) (ρ : Matrix (Basis N) (Basis N) ℂ) :
    Matrix (Basis k) (Basis k) ℂ :=
  Matrix.of fun y z => ∑ u : Basis N,
    if u ∘ keep = y then
      ρ u (fun i => if h : ∃ j, keep j = i then z (Classical.choose h) else u i)
    else 0

/-- `Z^s X^r` on `k` qubits tensored with the identity on `r'` more qubits:
`Z^s X^r |z⟩ = (-1)^{⟨s, z ⊕ r⟩} |z ⊕ r⟩`. -/
def pauliCorr {k r' : ℕ} (rk sk : Basis k) : Matrix (Basis (k + r')) (Basis (k + r')) ℂ :=
  Matrix.of fun y z =>
    if fstPart y = bxor (fstPart z) rk ∧ sndPart y = sndPart z then
      (if dotF2 sk (fstPart y) then -1 else 1) else 0

/-- The ideal output `(Q ⊗ I_R)(|x⟩⟨x|_X ⊗ ρ_{BR})` on `O R`. -/
def idealOut (Q : QCirc) (x : Basis Q.kx) {r : ℕ} (ρ : Matrix (Basis (Q.kb + r)) (Basis (Q.kb + r)) ℂ) :
    Matrix (Basis (Q.ko + r)) (Basis (Q.ko + r)) ℂ :=
  let N := Q.kx + Q.kb + Q.ka
  let inp : Matrix (Basis (N + r)) (Basis (N + r)) ℂ := Matrix.of fun y z =>
    if fstPart (fstPart (fstPart y)) = x ∧ fstPart (fstPart (fstPart z)) = x ∧
        sndPart (fstPart y) = zeroBasis Q.ka ∧ sndPart (fstPart z) = zeroBasis Q.ka then
      ρ (Fin.append (sndPart (fstPart (fstPart y))) (sndPart y))
        (Fin.append (sndPart (fstPart (fstPart z))) (sndPart z))
    else 0
  let U := circuitMatrix (Q.circ.map (Instr.mapWires (Fin.castAddEmb r)))
  ptraceKeep (fun i : Fin (Q.ko + r) =>
      if h : i.val < Q.ko then Fin.castAdd r (Q.oW ⟨i.val, h⟩)
      else Fin.natAdd N ⟨i.val - Q.ko, by omega⟩)
    (conjM U inp)

/-! ### Blind delegation schemes -/

/-- The honest server of a blind delegation protocol: its register is `B` (`kb` qubits) followed
by `work` qubits in `|0⟩`; it runs `circ`; its output register `O` is the wires `oW`. -/
structure HonestBDServer (nM rounds kb ko : ℕ) where
  /-- Work qubits. -/
  work : ℕ
  /-- The circuits. -/
  circ : Fin rounds → Circ (nM + (kb + work))
  /-- The output register. -/
  oW : Fin ko ↪ Fin (kb + work)

/-- The honest server on input `ρ_{BR}`: `B` holds the `B` part, the reference `R` (`r` qubits) is
appended and never touched, the work qubits start in `|0⟩`. -/
def HonestBDServer.withInput {nM rounds kb ko : ℕ} (H : HonestBDServer nM rounds kb ko) (r : ℕ)
    (ρ : Matrix (Basis (kb + r)) (Basis (kb + r)) ℂ) : QServer nM rounds :=
  (⟨kb + H.work, 0, H.circ⟩ : QServer nM rounds).withRef r
    (Matrix.of fun y z =>
      if sndPart (fstPart y) = zeroBasis H.work ∧ sndPart (fstPart z) = zeroBasis H.work then
        ρ (Fin.append (fstPart (fstPart y)) (sndPart y)) (Fin.append (fstPart (fstPart z)) (sndPart z))
      else 0)

/-- A blind delegation scheme: a client for every security parameter and public circuit code,
and an honest server for every public circuit. -/
structure BDScheme where
  /-- The client on `(1^λ, code of Q)`. -/
  K : ℕ → Str → Client
  /-- The honest server for `Q`. -/
  H : (lam : ℕ) → (Q : QCirc) →
    HonestBDServer (K lam Q.encode).nM (K lam Q.encode).rounds Q.kb Q.ko

/-- The scheme is efficient: the client is generated in polynomial time from `(1^λ, Q)` and the
honest server has size polynomial in `λ + |Q|`. -/
def BDScheme.IsEfficient (S : BDScheme) : Prop :=
  EfficientClient S.K ∧ ∃ P : Polynomial ℕ, ∀ lam Q,
    (S.H lam Q).work + circSize (S.H lam Q).circ ≤ P.eval (lam + Q.encode.length)

/-- The client's output never leaves the format `abort` / `0 r s`: against every server with a
normalized initial state, the probabilities of these outputs sum to one. -/
def BDScheme.WellFormed (S : BDScheme) (Q : ℕ → QCirc) : Prop :=
  ∀ lam (A : QServer (S.K lam (Q lam).encode).nM (S.K lam (Q lam).encode).rounds),
    IsDensity A.init → ∀ x : Basis (Q lam).kx,
      (S.K lam (Q lam).encode).outProb A (toBits x) [true] +
        ∑ rs : Basis (Q lam).ko × Basis (Q lam).ko,
          (S.K lam (Q lam).encode).outProb A (toBits x) (false :: (toBits rs.1 ++ toBits rs.2)) = 1

/-- **Correctness** (Definition 5.4): for every input `x`, every reference `R` and every `ρ_{BR}`,
the server's output and reference after the client's correction `Z^s X^r` on `O` when it does not
abort, with abort as an orthogonal flag, is within trace distance `negl(λ)` of
`(Q ⊗ I_R)(|x⟩⟨x| ⊗ ρ_{BR})` embedded in the non-abort subspace. -/
def BDScheme.Correct (S : BDScheme) (Q : ℕ → QCirc) : Prop :=
  ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam (x : Basis (Q lam).kx) (r : ℕ)
    (ρ : Matrix (Basis ((Q lam).kb + r)) (Basis ((Q lam).kb + r)) ℂ), IsDensity ρ →
    let K := S.K lam (Q lam).encode
    let Hs := S.H lam (Q lam)
    let srv := Hs.withInput r ρ
    let keep : Fin ((Q lam).ko + r) → Fin (srv.nP) := fun i =>
      if h : i.val < (Q lam).ko then Fin.castAdd r (Hs.oW ⟨i.val, h⟩)
      else Fin.natAdd ((Q lam).kb + Hs.work) ⟨i.val - (Q lam).ko, by omega⟩
    let okPart : Matrix (Basis ((Q lam).ko + r)) (Basis ((Q lam).ko + r)) ℂ :=
      ∑ rs : Basis (Q lam).ko × Basis (Q lam).ko,
        conjM (pauliCorr rs.1 rs.2)
          (ptraceKeep keep (K.run srv (toBits x) (false :: (toBits rs.1 ++ toBits rs.2))))
    let abortPart := ptraceKeep keep (K.run srv (toBits x) [true])
    traceDist
      (Matrix.of fun (a : Bool × Basis ((Q lam).ko + r)) b =>
        if a.1 = b.1 then (if a.1 then abortPart a.2 b.2 else okPart a.2 b.2) else 0)
      (Matrix.of fun (a : Bool × Basis ((Q lam).ko + r)) b =>
        if a.1 = false ∧ b.1 = false then idealOut (Q lam) x ρ a.2 b.2 else 0) ≤ μ lam

/-- The server's view: its entire final register (which holds its input `ρ_{BR}`, reference
included) and the abort flag (flag qubit first, `1` = abort). -/
def BDScheme.view (S : BDScheme) (Q : QCirc) (lam : ℕ)
    (A : QServer (S.K lam Q.encode).nM (S.K lam Q.encode).rounds) (x : Basis Q.kx) :
    Matrix (Basis (1 + A.nP)) (Basis (1 + A.nP)) ℂ :=
  tensorDM (basisDM (fun _ => true)) ((S.K lam Q.encode).run A (toBits x) [true]) +
    tensorDM (basisDM (fun _ => false))
      (∑ rs : Basis Q.ko × Basis Q.ko,
        (S.K lam Q.encode).run A (toBits x) (false :: (toBits rs.1 ++ toBits rs.2)))

/-- **Blindness** (Definition 5.4): for every QPT server (with any input state `ρ_{BR}`, part of
its initial state) and all inputs `x₀, x₁` (of the same length `|X|`), the views are
computationally indistinguishable. -/
def BDScheme.Blind (S : BDScheme) (Q : ℕ → QCirc) : Prop :=
  ∀ A : (lam : ℕ) → QServer (S.K lam (Q lam).encode).nM (S.K lam (Q lam).encode).rounds,
    IsQPTServer A → ∀ x0 x1 : (lam : ℕ) → Basis (Q lam).kx,
      CompIndist (k := fun lam => 1 + (A lam).nP)
        (fun lam => S.view (Q lam) lam (A lam) (x0 lam))
        (fun lam => S.view (Q lam) lam (A lam) (x1 lam))

/-- **Definition 5.4**: the scheme is a blind delegation protocol for the circuit family `Q`. -/
def BDScheme.IsBlindDelegationFor (S : BDScheme) (Q : ℕ → QCirc) : Prop :=
  S.WellFormed Q ∧ S.Correct Q ∧ S.Blind Q

/-- Round complexity `poly(λ, δ)`, `δ` the T-depth of the delegated circuit:
`rounds ≤ C (λ + δ + 2)^k` for every circuit. -/
def BDScheme.RoundsWithin (S : BDScheme) (C k : ℕ) : Prop :=
  ∀ lam (Q : QCirc), (S.K lam Q.encode).rounds ≤ C * (lam + tDepth Q.circ + 2) ^ k

end QMACollapse

end


