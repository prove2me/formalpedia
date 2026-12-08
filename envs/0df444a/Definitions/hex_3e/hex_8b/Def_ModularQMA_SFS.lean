-- Prove2me | Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS
-- name    : ModularQMA_SFS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:08.825815+00:00
-- url     : https://prove2.me/theorems/3e8b2667-cda0-5ef9-bb3b-ac4e7b671e70
-- title:
--   Committed SFS (Definition 19, random and chosen input), the protocol of §5.2, the first-round state (Eq. (2)), Π^{(eq)}, Π^{(sub)}, |ψ_tar⟩ and |φ_adv⟩ (Eq. (6))
-- statement:
--   Functions $f:\{0,1\}^n\times\{0,1\}^\ell\to\{0,1\}^m$ given by Boolean circuits; QPT environments $E(\mathrm{Com})$ outputting $y$ (and, for chosen input, $x$) and $\rho_{A,E}$. Definition 19 (committed SFS for a deterministic commitment): PPT verifier, QPT prover, correctness in trace distance, simulation security ($\mathrm{Exp_{REAL}}$ versus $\mathrm{Exp_{IDEAL}}$ with $x\leftarrow\{0,1\}^n$ uniform), and efficiency (communication $\le p(\lambda+1/\varepsilon+n)$, run-time $\le(|f|+1)p(\lambda+1/\varepsilon+n)$); the chosen-input variant (§5.1) gives the verifier an input $x$ and the functionality $f(x,y)$. The protocol of §5.2, one iteration with the round fixed: the claw state over $z_b=(x_b,r_b,s_b)$, the reply $(c,d)$ with abort if $d=0^\lambda$, $\theta_b=\langle x_b,c\rangle\oplus\langle r_b,d\rangle$, the computational and Hadamard tests (commitment $\tilde c$, AoK of an opening, revealed values, AoK of the test relation) and the measurement round. The prover's register after the first round (Eq. (2), purification traced out), QPT isometries, the weights of $\Pi^{(eq)}$ (Claim 22) and $\Pi^{(sub)}$ (Claim 23), the branch maps of Eq. (2), $\mathrm{Tr}_R|\phi_{adv}\rangle$ (Eq. (6)), $\mathrm{Tr}_R|\psi_{tar}\rangle$ (Claim 24) and simulators acting on $SA$.
--
--   **Formalization Note** Definition 19's "$x\leftarrow X$" is the uniform $x\in\{0,1\}^n$ and its final display's experiment arguments are those of the games defined (typos). The commitment key is public (an input of both parties and of $E$). The verifier announces the kind of round (2 bits); "$\mathrm{Com}(u,v,w)$" commits to the concatenation. $\mathrm{Tr}_R|\phi_{adv}\rangle$ is computed with the purification register traced out, so the auxiliary states $|\xi\rangle$ of Eq. (3) do not appear.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Definition 19 and §5.1–§5.3, pp. 18–27

import Mathlib
import Definitions.hex_99.hex_f7.Def_ModularQMA_Primitives

set_option autoImplicit false

/-!
# Committed secure function sampling (Definition 19) and the protocol of §5.2

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §5.1 (pp. 18–19: Definition 19, random- and
chosen-input committed SFS), §5.2 (pp. 19–21: the random-input committed SFS protocol), §5.3
(pp. 21–26: β-security, the purified state after the first round, Eq. (2), the extractor
projections `Π^{(eq)}`, `Π^{(sub)}` of Claims 22 and 23, `|ψ_tar⟩` and `|φ_adv⟩` of Claim 24 and
Eq. (6)).

Conventions. A function `f : {0,1}^n × {0,1}^ℓ → {0,1}^m` is given by a Boolean circuit (its
description size is `|f|`). The commitment is a keyed succinct commitment `Com_k` (Remark 10);
the key is public. The environment `E(Com)` of the security game is a QPT algorithm that receives
the key and outputs `y` (and, for chosen-input SFS, the verifier's input `x`) and the joint state
`ρ_{A,E}` of the adversary's register `A` and its own register `E`.
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-! ### Functions and environments -/

/-- A function `f : {0,1}^n × {0,1}^ℓ → {0,1}^m` given by a Boolean circuit on `x ‖ y`. -/
structure SFSFun where
  /-- `n`. -/
  n : ℕ
  /-- `ℓ`. -/
  ℓ : ℕ
  /-- `m`. -/
  m : ℕ
  /-- The circuit. -/
  circ : BoolCirc

/-- `f(x, y)`. -/
def SFSFun.eval (F : SFSFun) (x : Basis F.n) (y : Basis F.ℓ) : Basis F.m :=
  ofBits F.m (F.circ.eval (toBits x ++ toBits y))

/-- The description of `f`. -/
def SFSFun.encode (F : SFSFun) : Str := encNat F.n ++ encNat F.ℓ ++ encNat F.m ++ F.circ.encode

/-- `|f|`: the description size. -/
def SFSFun.size (F : SFSFun) : ℕ := F.encode.length

/-- A QPT environment `E(Com)` at one security parameter: from its advice on `nA + nE` qubits it
receives the key in `keyW`, applies `circ`, and measures `yW` (the string `y`) and `xW` (the
verifier's chosen input, used by chosen-input SFS only). The adversary's register `A` is the first
`nA` qubits, `E` the remaining `nE` (which keep the measured values). -/
structure EnvAlg (nA : ℕ) where
  /-- The register `E`. -/
  nE : ℕ
  /-- Advice. -/
  advice : Matrix (Basis (nA + nE)) (Basis (nA + nE)) ℂ
  /-- Key wires. -/
  keyW : List (Fin (nA + nE))
  /-- The circuit. -/
  circ : Circ (nA + nE)
  /-- The output `y`. -/
  yW : List (Fin (nA + nE))
  /-- The output `x` (chosen input). -/
  xW : List (Fin (nA + nE))

/-- The environment's outputs: for each `(y, x)`, the subnormalized state of `(A, E)`. -/
def EnvAlg.outs {nA : ℕ} (Env : EnvAlg nA) (key : Str) :
    List ((Str × Str) × Matrix (Basis (nA + Env.nE)) (Basis (nA + Env.nE)) ℂ) :=
  let ρ := conjM (circuitMatrix Env.circ * loadX Env.keyW key) Env.advice
  (allBasis Env.yW.length).flatMap fun y => (allBasis Env.xW.length).map fun x =>
    ((toBits y, toBits x), conjM (outcomeProj Env.yW (toBits y) * outcomeProj Env.xW (toBits x)) ρ)

/-- A QPT environment family. -/
def IsQPTEnv {nA : ℕ → ℕ} (Env : (lam : ℕ) → EnvAlg (nA lam)) : Prop :=
  (∀ lam, IsDensity (Env lam).advice) ∧ PolyBound fun lam => (Env lam).nE + (Env lam).circ.length

/-! ### Definition 19 -/

/-- A committed-SFS protocol, uniform in the function: the verifier `V(1^λ, ε, c)` on
`(λ, k, f, key, c, x)` (`ε = 1/k`; `x` is the chosen input, ignored by random-input SFS) whose
output decodes to `x ∈ {0,1}^n ∪ {⊥}`, and the honest prover `P(1^λ, ε, y)` on
`(λ, k, f, key, y)`, whose output `z` is the register `zW`. In the security experiments, the
string `y` output by the environment is read as an element of `{0,1}^ℓ` (padded/truncated). -/
structure SFSProtocol where
  /-- The verifier. -/
  V : ℕ → ℕ → SFSFun → Str → Str → Str → CVer
  /-- The honest prover. -/
  P : ℕ → ℕ → SFSFun → Str → Str → Server
  /-- The prover's output register. -/
  zW : (lam k : ℕ) → (F : SFSFun) → (key y : Str) → Fin F.m → Fin (P lam k F key y).nP

/-- The real security experiment `Exp_REAL[E, A, ε]` for a verifier program `prog key c x`: the
key is sampled, `E` outputs `(y, x, ρ_{A,E})`, the protocol runs with the adversary on `A`, and
the distinguisher receives the verifier's output and `(A, E)`; result: `Pr[D = 1]`. -/
def sfsReal (Com : ComFn) (lam : ℕ) (F : SFSFun)
    (prog : Basis (Com.keyLen lam) → Str → Str → VProg (Option Str)) (A : Server)
    (Env : EnvAlg A.nP) (D : QCDist (A.nP + Env.nE)) : ℝ :=
  avg fun key : Basis (Com.keyLen lam) => ((Env.outs (toBits key)).map fun e =>
    accJoint D (fun o => encIdx (o.map (ofBits F.n)))
      (exec (prog key (Com.com lam key (toBits (ofBits F.ℓ e.1.1))) e.1.2)
      (A.withRef Env.nE e.2))).sum

/-- The ideal experiment `Exp_IDEAL[E, Sim, ε]`: `E` outputs `(y, x, ρ_{A,E})`; the simulator's
first stage outputs `b`; if `b = 1` the functionality samples `x ← {0,1}^n` (random input) or
uses `E`'s `x` (chosen input) and hands `z = f(x, y)` to the second stage; if `b = 0`,
`x = z = ⊥` (the second stage receives `|0⟩`); the distinguisher receives `(x, A, E)`. -/
def sfsIdeal (Com : ComFn) (lam : ℕ) (F : SFSFun) (chosen : Bool) {nA : ℕ}
    (Sim : Sim2 nA F.m) (Env : EnvAlg nA) (D : QCDist (nA + Env.nE)) : ℝ :=
  avg fun key : Basis (Com.keyLen lam) => ((Env.outs (toBits key)).map fun e =>
    let y := ofBits F.ℓ e.1.1
    (if chosen then
        D.accept (encIdx (some (ofBits F.n e.1.2)))
          (Sim.out Env.nE e.2 true (basisDM (F.eval (ofBits F.n e.1.2) y)))
      else ∑ x : Basis F.n, ((2 : ℝ) ^ F.n)⁻¹ *
        D.accept (encIdx (some x)) (Sim.out Env.nE e.2 true (basisDM (F.eval x y)))) +
    D.accept (encIdx (none : Option (Basis F.n))) (Sim.out Env.nE e.2 false (zeroDM F.m))).sum

/-- **Definition 19** (committed SFS for the commitment `Com`), random-input (`chosen = false`)
or chosen-input (`chosen = true`, §5.1 "From Random-Input to Chosen-Input": the verifier's input
`x` is chosen and the functionality outputs `f(x, y)`), for every polynomial-size function family
`f_λ`:
* the verifier is PPT and the honest prover QPT;
* correctness: for every `ε = 1/poly(λ)`, all keys and all `y` (and `x`), the joint output
  `(x, z)` is within trace distance `negl(λ)` of `2^{−n} Σ_x |x⟩⟨x| ⊗ |f(x,y)⟩⟨f(x,y)|`
  (of `|x⟩⟨x| ⊗ |f(x,y)⟩⟨f(x,y)|`);
* security: for every `ε = 1/poly(λ)`, QPT environment `E` and QPT prover `A` there is a QPT
  simulator such that every QPT distinguisher has advantage at most `ε(λ) + negl(λ)`;
* efficiency (fixed polynomial `p`): communication `≤ p(λ + 1/ε + n)`, verifier run-time
  `≤ (|f| + 1)·p(λ + 1/ε + n)`. -/
def SFSProtocol.IsCommittedSFS (Pr : SFSProtocol) (Com : ComFn) (chosen : Bool) : Prop :=
  (∃ p : Polynomial ℕ,
    (∀ lam k F key c x, (Pr.V lam k F key c x).toProg.CommWithin (p.eval (lam + k + F.n))) ∧
    CVer.RunsWithinG (fun i : ℕ × ℕ × SFSFun × Str × Str × Str =>
        Pr.V i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) Prod.fst
      (fun i => encList [encNat i.2.1, i.2.2.1.encode, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2])
      (fun i => (i.2.2.1.size + 1) * p.eval (i.1 + i.2.1 + i.2.2.1.n))) ∧
  (∀ lam k F key c x, (Pr.V lam k F key c x).IsClassical) ∧
  (∃ Ph : Polynomial ℕ, ∀ lam k F key y, (Pr.P lam k F key y).size ≤
      Ph.eval (lam + k + F.size + key.length + y.length) ∧
    IsDensity (Pr.P lam k F key y).init) ∧
  ∀ Fs : ℕ → SFSFun, PolyBound (fun lam => (Fs lam).size) →
  ∀ q : Polynomial ℕ, PosPoly q →
    (∀ (keys : (lam : ℕ) → Basis (Com.keyLen lam)) (ys : (lam : ℕ) → Basis (Fs lam).ℓ)
        (xs : (lam : ℕ) → Basis (Fs lam).n),
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        let F := Fs lam
        let k := q.eval lam
        let key := toBits (keys lam)
        let y := toBits (ys lam)
        let br := exec (Pr.V lam k F key (Com.com lam (keys lam) y) (toBits (xs lam))).toProg
          (Pr.P lam k F key y)
        traceDist
          (cqMat fun i => (br.map fun b =>
            if (decodeOut b.1).map (ofBits F.n) = i then ptraceKeep (Pr.zW lam k F key y) b.2.2
            else 0).sum)
          (cqMat fun i => match i with
            | some x => if chosen then (if x = xs lam then basisDM (F.eval x (ys lam)) else 0)
                else ((2 : ℂ) ^ F.n)⁻¹ • basisDM (F.eval x (ys lam))
            | none => 0) ≤ μ lam) ∧
    ∀ (A : ℕ → Server), IsQPTServer A → ∀ Env : (lam : ℕ) → EnvAlg (A lam).nP, IsQPTEnv Env →
      ∃ Sim : (lam : ℕ) → Sim2 (A lam).nP (Fs lam).m, IsQPTSim2 Sim ∧
        ∀ D : (lam : ℕ) → QCDist ((A lam).nP + (Env lam).nE), IsQPTQCDist D →
          ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            |sfsReal Com lam (Fs lam)
                (fun key c x => (Pr.V lam (q.eval lam) (Fs lam) (toBits key) c x).toProg.map
                  decodeOut) (A lam) (Env lam) (D lam) -
              sfsIdeal Com lam (Fs lam) chosen (Sim lam) (Env lam) (D lam)| ≤
              invPoly q lam + μ lam

/-- "Committed SFS for `Com` exists" (random-input or chosen-input). -/
def CommittedSFSExists (Com : ComFn) (chosen : Bool) : Prop :=
  ∃ Pr : SFSProtocol, Pr.IsCommittedSFS Com chosen

/-! ### The random-input committed SFS protocol of §5.2 -/

/-- `z = (x, r, s) ∈ {0,1}^n × {0,1}^λ × {0,1}^λ`. -/
abbrev ZStr (n lam : ℕ) := Basis (n + (lam + lam))

/-- `x` of `z`. -/
def zx {n lam : ℕ} (z : ZStr n lam) : Basis n := fstPart z
/-- `r` of `z`. -/
def zr {n lam : ℕ} (z : ZStr n lam) : Basis lam := fstPart (sndPart z)
/-- `s` of `z`. -/
def zs {n lam : ℕ} (z : ZStr n lam) : Basis lam := sndPart (sndPart z)

/-- The claw state `(|0, z₀⟩ + |1, z₁⟩)/√2` (step 1). -/
def clawDM {N : ℕ} (z0 z1 : Basis N) : Matrix (Basis (1 + N)) (Basis (1 + N)) ℂ :=
  pureDM ((1 / Real.sqrt 2 : ℂ) • (ketB (Fin.append (fun _ : Fin 1 => false) z0) +
    ketB (Fin.append (fun _ : Fin 1 => true) z1)))

/-- `θ_b = ⟨x_b, c⟩ ⊕ ⟨r_b, d⟩` (step 2). -/
def thetaOf {n lam : ℕ} (z : ZStr n lam) (c : Basis n) (d : Basis lam) : Bool :=
  xor (dotF2 (zx z) c) (dotF2 (zr z) d)

/-- The relation of the first AoK of both tests: knowledge of an opening `t` of the commitment
`c̃` (instance `(λ, key, c̃)`). -/
def relOpen (Com : Commitment) : Str → Str → Bool := fun inst t => by
  classical exact decide (∃ (lam : ℕ) (key : Basis (Com.keyLen lam)),
    inst = encList [encNat lam, toBits key, toBits (Com.com lam key t)])

/-- The relation of the second AoK of the computational test (instance
`(λ, key, f, c̃, c, s₀, s₁, x₀, x₁)`, witness `(t, y)` with `t = (u, v, w)`): `Com(t) = c̃`,
`Com(y) = c`, and `t = (0, s₀, f(x₀, y))` or `t = (1, s₁, f(x₁, y))`. -/
def relComp (Com : Commitment) : Str → Str → Bool := fun inst wit => by
  classical exact decide (∃ (lam : ℕ) (key : Basis (Com.keyLen lam)) (F : SFSFun)
    (s0 s1 : Basis lam) (x0 x1 : Basis F.n) (t : Str) (y : Basis F.ℓ),
    inst = encList [encNat lam, toBits key, F.encode, toBits (Com.com lam key t),
      toBits (Com.com lam key (toBits y)), toBits s0, toBits s1, toBits x0, toBits x1] ∧
    wit = encList [t, toBits y] ∧
    (t = false :: (toBits s0 ++ toBits (F.eval x0 y)) ∨
      t = true :: (toBits s1 ++ toBits (F.eval x1 y))))

/-- The relation of the second AoK of the Hadamard test (instance
`(λ, key, f, c̃, c, θ₀, θ₁, s₀, s₁, x₀, x₁)`, witness `(t, y)` with `t = (u, v, w)` of
`1 + λ + m` bits): `Com(t) = c̃`, `Com(y) = c` and
`θ₀ ⊕ θ₁ = u ⊕ ⟨v, s₀ ⊕ s₁⟩ ⊕ ⟨w, f(x₀,y) ⊕ f(x₁,y)⟩`. -/
def relHad (Com : Commitment) : Str → Str → Bool := fun inst wit => by
  classical exact decide (∃ (lam : ℕ) (key : Basis (Com.keyLen lam)) (F : SFSFun)
    (θ0 θ1 : Bool) (s0 s1 : Basis lam) (x0 x1 : Basis F.n) (t : Basis (1 + (lam + F.m)))
    (y : Basis F.ℓ),
    inst = encList [encNat lam, toBits key, F.encode, toBits (Com.com lam key (toBits t)),
      toBits (Com.com lam key (toBits y)), [θ0], [θ1], toBits s0, toBits s1, toBits x0,
      toBits x1] ∧
    wit = encList [toBits t, toBits y] ∧
    xor θ0 θ1 = xor (xor (t 0) (dotF2 (fstPart (sndPart t)) (bxor s0 s1)))
      (dotF2 (sndPart (sndPart t)) (bxor (F.eval x0 y) (F.eval x1 y))))

/-- The verifier of an AoK sub-protocol, as a program with a Boolean decision. -/
def aokProg (Sch : AoKScheme) (R : Str → Str → Bool) (lam : ℕ) (inst : Str) : VProg Bool :=
  ((Sch R).V lam inst).toProg.map fun o => o == [true]

/-- The kind of the round after the first round (step 3): computational test, Hadamard test, or
measurement round. -/
inductive SFSRound
  | comp
  | had
  | meas

/-- One iteration of the protocol of §5.2 for `f`, commitment key `key` and `c = Com(y)`, with
the kind of the round fixed: step 1 (the claw state over `z_b = (x_b, r_b, s_b)`), step 2 (the
reply `(c, d)`, abort if `d = 0^λ`, the angles `θ_b`), then the verifier announces the round and
runs the computational test, the Hadamard test (output `some [1]` iff both AoKs accept, `⊥`
otherwise) or the measurement round (output `x_b` if the reply is `(b, s_b)`, `⊥` otherwise). -/
def sfsIter (Com : Commitment) (Sch : AoKScheme) (F : SFSFun) (lam : ℕ)
    (key : Basis (Com.keyLen lam)) (c : Basis lam) (kind : SFSRound) : VProg (Option Str) :=
  .coin (F.n + (lam + lam) + (F.n + (lam + lam))) fun zz =>
    let z0 : ZStr F.n lam := fstPart zz
    let z1 : ZStr F.n lam := sndPart zz
    .sendQ _ (clawDM z0 z1) (F.n + lam) fun rep =>
      let cH : Basis F.n := ofBits F.n rep
      let dH : Basis lam := ofBits lam (rep.drop F.n)
      if dH = zeroBasis lam then .ret none else
      let θ0 := thetaOf z0 cH dH
      let θ1 := thetaOf z1 cH dH
      let rev := [toBits (zs z0), toBits (zs z1), toBits (zx z0), toBits (zx z1)]
      match kind with
      | .comp => .send [false, false] lam fun ct =>
          (aokProg Sch (relOpen Com) lam (encList [encNat lam, toBits key, ct])).bind fun ok1 =>
          if ok1 = false then .ret none else
          .send (encList rev) 0 fun _ =>
          (aokProg Sch (relComp Com) lam
            (encList ([encNat lam, toBits key, F.encode, ct, toBits c] ++ rev))).bind fun ok2 =>
          .ret (if ok2 then some [true] else none)
      | .had => .send [false, true] lam fun ct =>
          (aokProg Sch (relOpen Com) lam (encList [encNat lam, toBits key, ct])).bind fun ok1 =>
          if ok1 = false then .ret none else
          .send (encList ([[θ0], [θ1]] ++ rev)) 0 fun _ =>
          (aokProg Sch (relHad Com) lam
            (encList ([encNat lam, toBits key, F.encode, ct, toBits c, [θ0], [θ1]] ++ rev))).bind
            fun ok2 => .ret (if ok2 then some [true] else none)
      | .meas => .send [true, false] (1 + lam) fun uv =>
          if uv = false :: toBits (zs z0) then .ret (some (toBits (zx z0)))
          else if uv = true :: toBits (zs z1) then .ret (some (toBits (zx z1)))
          else .ret none

/-- The probability that the prover `S` passes the test `kind` (output `some [1]`). -/
def sfsPass (Com : Commitment) (Sch : AoKScheme) (F : SFSFun) (lam : ℕ)
    (key : Basis (Com.keyLen lam)) (c : Basis lam) (kind : SFSRound) (S : Server) : ℝ :=
  probOf (exec (sfsIter Com Sch F lam key c kind) S) fun o => o == some [true]

/-- The prover of Lemma 21 and Claims 22–24 with the (public) commitment key written into the
wires `keyW` of its register at the start. -/
def Server.withKey (S : Server) (keyW : List (Fin S.nP)) (key : Str) : Server :=
  { S with init := conjM (loadX keyW key) S.init }

/-- The probability that the prover `S`, given the uniformly random key, passes the test `kind`
for the fixed input `y` (`c = Com(y)`). -/
def passAvg (Com : Commitment) (Sch : AoKScheme) (F : SFSFun) (lam : ℕ) (y : Basis F.ℓ)
    (kind : SFSRound) (S : Server) (keyW : List (Fin S.nP)) : ℝ :=
  avg fun key : Basis (Com.keyLen lam) =>
    sfsPass Com Sch F lam key (Com.com lam key (toBits y)) kind (S.withKey keyW (toBits key))

/-- The probability that the prover `A`, on the state `ρ_{A,E}` and input `y` output by the
environment `E(Com)` for a uniformly random key, passes the test `kind`. -/
def envPass (Com : Commitment) (Sch : AoKScheme) (F : SFSFun) (lam : ℕ) (kind : SFSRound)
    (A : Server) (Env : EnvAlg A.nP) : ℝ :=
  avg fun key : Basis (Com.keyLen lam) => ((Env.outs (toBits key)).map fun e =>
    sfsPass Com Sch F lam key (Com.com lam key (toBits (ofBits F.ℓ e.1.1))) kind
      (A.withRef Env.nE e.2)).sum

/-! ### The state after the first round (Eq. (2)) and the extractor projections -/

/-- The prover's register after the first round (Eq. (2), the purification register traced out):
for the verifier's values `z₀, z₁` and the reply `(c, d)`, the subnormalized state of the
prover's private register (weight `2^{−2(n+2λ)}` per `(z₀, z₁)` included). -/
def firstRound (S : Server) (n lam : ℕ) (z0 z1 : ZStr n lam) (c : Basis n) (d : Basis lam) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  let ρ := conjM (S.unitary 0) (tensorDM (fitDM S.nM (clawDM z0 z1)) S.init)
  ((2 : ℂ) ^ (2 * (n + (lam + lam))))⁻¹ •
    ∑ a : Basis S.nM, if (toBits a).take (n + lam) = toBits c ++ toBits d then projFst a ρ else 0

/-- A QPT isometry acting on the prover's register: `e` ancillas in `|0⟩` are appended (the last
`eOut` of them form the register `E`) and the circuit `circ` is applied. -/
structure IsoCirc (nP eOut : ℕ) where
  /-- Ancillas besides `E`. -/
  extra : ℕ
  /-- The circuit on prover register, other ancillas and `E`. -/
  circ : Circ (nP + extra + eOut)

/-- Size. -/
def IsoCirc.size {nP eOut : ℕ} (E : IsoCirc nP eOut) : ℕ := E.extra + E.circ.length

/-- The matrix of the isometry `ℂ^{2^{nP}} → ℂ^{2^{nP + extra + eOut}}`. -/
def IsoCirc.mat {nP eOut : ℕ} (E : IsoCirc nP eOut) :
    Matrix (Basis (nP + E.extra + eOut)) (Basis nP) ℂ :=
  circuitMatrix E.circ * (Matrix.of fun (y : Basis (nP + E.extra + eOut)) (z : Basis nP) =>
    if fstPart (fstPart y) = z ∧ sndPart (fstPart y) = zeroBasis E.extra ∧
      sndPart y = zeroBasis eOut then (1 : ℂ) else 0)

/-- A non-uniform QPT isometry family. -/
def IsQPTIso {nP eOut : ℕ → ℕ} (E : (lam : ℕ) → IsoCirc (nP lam) (eOut lam)) : Prop :=
  PolyBound fun lam => (E lam).size

/-- The projector onto `E ∈ T` for a set `T` of basis states of `E` (the last `eOut` qubits). -/
def projE {nP extra eOut : ℕ} (T : Basis eOut → Prop) [DecidablePred T] :
    Matrix (Basis (nP + extra + eOut)) (Basis (nP + extra + eOut)) ℂ :=
  Matrix.diagonal fun y => if T (sndPart y) then 1 else 0

/-- The triple `(b, s_b, f(x_b, y))` as a basis state of `E` (`1 + λ + m` qubits). -/
def eqTriple {n lam : ℕ} (F : SFSFun) (hn : F.n = n) (y : Basis F.ℓ) (b : Bool) (z : ZStr n lam) :
    Basis (1 + (lam + F.m)) :=
  Fin.append (fun _ : Fin 1 => b) (Fin.append (zs z) (F.eval (hn ▸ zx z) y))

/-- `Tr(Π^{(eq)}_{VE} (Id ⊗ E)|φ⟩⟨φ|(Id ⊗ E)†)` (Claim 22): `Π^{(eq)}` accepts `E = (b, s_b,
f(x_b, y))` for `b ∈ {0, 1}`, controlled on the verifier's register. -/
def eqWeight (S : Server) (F : SFSFun) (lam : ℕ) (y : Basis F.ℓ)
    (E : IsoCirc S.nP (1 + (lam + F.m))) : ℝ :=
  ∑ z0 : ZStr F.n lam, ∑ z1 : ZStr F.n lam, ∑ c : Basis F.n, ∑ d : Basis lam,
    ((projE (nP := S.nP) (extra := E.extra)
        (fun t => t = eqTriple F rfl y false z0 ∨ t = eqTriple F rfl y true z1) *
      conjM E.mat (firstRound S F.n lam z0 z1 c d)).trace).re

/-- `(u, v, w) ∈ S_{s₀,s₁,x₀,x₁,θ₀,θ₁}`: `θ₀ ⊕ θ₁ = u ⊕ ⟨v, s₀ ⊕ s₁⟩ ⊕ ⟨w, f(x₀,y) ⊕ f(x₁,y)⟩`
(Claim 23). -/
def inSub {n lam : ℕ} (F : SFSFun) (hn : F.n = n) (y : Basis F.ℓ) (z0 z1 : ZStr n lam)
    (θ0 θ1 : Bool) (t : Basis (1 + (lam + F.m))) : Prop :=
  xor θ0 θ1 = xor (xor (t 0) (dotF2 (fstPart (sndPart t)) (bxor (zs z0) (zs z1))))
    (dotF2 (sndPart (sndPart t)) (bxor (F.eval (hn ▸ zx z0) y) (F.eval (hn ▸ zx z1) y)))

open Classical in
/-- `Tr(Π^{(sub)}_{VE} (Id ⊗ E)|φ⟩⟨φ|(Id ⊗ E)†)` (Claim 23). -/
def subWeight (S : Server) (F : SFSFun) (lam : ℕ) (y : Basis F.ℓ)
    (E : IsoCirc S.nP (1 + (lam + F.m))) : ℝ :=
  ∑ z0 : ZStr F.n lam, ∑ z1 : ZStr F.n lam, ∑ c : Basis F.n, ∑ d : Basis lam,
    ((projE (nP := S.nP) (extra := E.extra)
        (inSub F rfl y z0 z1 (thetaOf z0 c d) (thetaOf z1 c d)) *
      conjM E.mat (firstRound S F.n lam z0 z1 c d)).trace).re

/-! ### Claim 24: `|ψ_tar⟩` and `|φ_adv⟩` -/

/-- The verifier register `V = (x₀, x₁, s₀, s₁, θ₀, θ₁)`. -/
abbrev VReg (n lam : ℕ) := Basis (n + n + (lam + lam) + 2)

/-- The value of `V`. -/
def vVal {n lam : ℕ} (x0 x1 : Basis n) (s0 s1 : Basis lam) (θ0 θ1 : Bool) : VReg n lam :=
  Fin.append (Fin.append (Fin.append x0 x1) (Fin.append s0 s1)) ![θ0, θ1]

/-- The first-round branch map `K_{b,a}` (Eq. (2)): the prover's private register before the
first round is mapped to its register after the first round when the measured message register
is `a`, on the branch where the claw register holds `|b, z_b⟩` (the factor `1/√2` of the claw state
included). The message register is assumed to hold the whole claw register (`1 + n + 2λ ≤ nM`;
the map is `0` otherwise). -/
def branchMap (S : Server) (n lam : ℕ) (b : Bool) (z : ZStr n lam) (a : Basis S.nM) :
    Matrix (Basis S.nP) (Basis S.nP) ℂ :=
  let msg : Basis S.nM := fun i =>
    if h : i.val < 1 + (n + (lam + lam)) then
      (Fin.append (fun _ : Fin 1 => b) z) ⟨i.val, h⟩ else false
  if 1 + (n + (lam + lam)) ≤ S.nM then
    (1 / Real.sqrt 2 : ℂ) • Matrix.of fun y w => S.unitary 0 (Fin.append a y) (Fin.append msg w)
  else 0

/-- The reply `(c, d)` read from the measured message register. -/
def replyCD {N : ℕ} (n lam : ℕ) (a : Basis N) : Basis n × Basis lam :=
  (ofBits n (toBits a), ofBits lam ((toBits a).drop n))

/-- `Tr_R |φ_adv⟩⟨φ_adv|` (Eq. (6)) on `V ⊗ (prover register, ancillas, E)`: for the verifier's
values `(z₀, z₁)` and the measured reply register `a` (whose first bits are `(c, d)`) with
`d ≠ 0^λ`, the prover's state after `E^{(comp)}` and `Π^{(eq,b)}` on the branch `b`,
`Σ_b Π^{(eq,b)} E^{(comp)} K_{b,a} |α⟩`, weight `2^{−2(n+2λ)}`; `V` holds
`(x₀, x₁, s₀, s₁, θ₀, θ₁)`. -/
def phiAdv (S : Server) (F : SFSFun) (lam : ℕ) (y : Basis F.ℓ)
    (E : IsoCirc S.nP (1 + (lam + F.m))) :
    Matrix (VReg F.n lam × Basis (S.nP + E.extra + (1 + (lam + F.m))))
      (VReg F.n lam × Basis (S.nP + E.extra + (1 + (lam + F.m)))) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then
    ∑ z0 : ZStr F.n lam, ∑ z1 : ZStr F.n lam, ∑ a : Basis S.nM,
      let c := (replyCD F.n lam a).1
      let d := (replyCD F.n lam a).2
      if d ≠ zeroBasis lam ∧ p.1 = vVal (zx z0) (zx z1) (zs z0) (zs z1) (thetaOf z0 c d)
          (thetaOf z1 c d) then
        let W : Matrix _ (Basis S.nP) ℂ :=
          projE (nP := S.nP) (extra := E.extra) (fun t => t = eqTriple F rfl y false z0) *
              E.mat * branchMap S F.n lam false z0 a +
            projE (nP := S.nP) (extra := E.extra) (fun t => t = eqTriple F rfl y true z1) *
              E.mat * branchMap S F.n lam true z1 a
        ((2 : ℂ) ^ (2 * (F.n + (lam + lam))))⁻¹ * (conjM W S.init) p.2 q.2
      else 0
  else 0

/-- `Tr_R |ψ_tar⟩⟨ψ_tar|` (Claim 24) on `V ⊗ S`, `S = (b, s, w)` of `1 + λ + m` qubits:
`2^{−(2n+2λ+2)} Σ |x₀,x₁,s₀,s₁,θ₀,θ₁⟩⟨·|_V ⊗ |t⟩⟨t|_S` with
`|t⟩ = (1/√2) Σ_b (−1)^{θ_b} |b, s_b, f(x_b, y)⟩`. -/
def psiTar (F : SFSFun) (lam : ℕ) (y : Basis F.ℓ) :
    Matrix (VReg F.n lam × Basis (1 + (lam + F.m))) (VReg F.n lam × Basis (1 + (lam + F.m))) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then
    ∑ x0 : Basis F.n, ∑ x1 : Basis F.n, ∑ s0 : Basis lam, ∑ s1 : Basis lam,
      ∑ θ0 : Bool, ∑ θ1 : Bool,
        if a.1 = vVal x0 x1 s0 s1 θ0 θ1 then
          let tri : Bool → Basis (1 + (lam + F.m)) := fun bb =>
            Fin.append (fun _ : Fin 1 => bb)
              (Fin.append (if bb then s1 else s0) (F.eval (if bb then x1 else x0) y))
          let t : Ket (1 + (lam + F.m)) := (1 / Real.sqrt 2 : ℂ) •
            ((if θ0 then (-1 : ℂ) else 1) • ketB (tri false) +
              (if θ1 then (-1 : ℂ) else 1) • ketB (tri true))
          ((2 : ℂ) ^ (2 * F.n + 2 * lam + 2))⁻¹ * pureDM t a.2 b.2
        else 0
  else 0

/-- A simulator acting on `S A` (Claim 24): with `w` work qubits in `|0⟩` it applies `circ` to
`S` (`1 + λ + m` qubits), the prover's initial register `A` (`nP`) and its work qubits; its
output is the `nP + extra + eOut` qubits after `S` (the prover register, ancillas and `E`). -/
structure SimSA (sS nP outN : ℕ) where
  /-- Work qubits (at least `outN − nP` of them are output). -/
  w : ℕ
  /-- The circuit. -/
  circ : Circ (sS + (nP + w))
  /-- Output size fits. -/
  fits : outN ≤ nP + w

/-- The simulator's output on `S A`. -/
def SimSA.out {sS nP outN : ℕ} (Sm : SimSA sS nP outN) (ρS : Matrix (Basis sS) (Basis sS) ℂ)
    (α : Matrix (Basis nP) (Basis nP) ℂ) : Matrix (Basis outN) (Basis outN) ℂ :=
  ptraceKeep (fun i : Fin outN => (⟨sS + i.val, by have := Sm.fits; omega⟩ : Fin (sS + (nP + Sm.w))))
    (conjM (circuitMatrix Sm.circ) (tensorDM ρS (tensorDM α (zeroDM Sm.w))))

/-- The simulator applied on the `S` part of a state on `V ⊗ S` with `V` classical, and `|α⟩` on
`A`. -/
def SimSA.onV {sS nP outN : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Sm : SimSA sS nP outN) (ρ : Matrix (ι × Basis sS) (ι × Basis sS) ℂ)
    (α : Matrix (Basis nP) (Basis nP) ℂ) : Matrix (ι × Basis outN) (ι × Basis outN) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then
    Sm.out (Matrix.of fun u v => ρ (a.1, u) (a.1, v)) α a.2 b.2 else 0

/-- Size. -/
def SimSA.size {sS nP outN : ℕ} (Sm : SimSA sS nP outN) : ℕ := Sm.w + Sm.circ.length

end ModularQMA

end


