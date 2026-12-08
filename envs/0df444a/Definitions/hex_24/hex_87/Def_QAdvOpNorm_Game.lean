-- Prove2me | Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
-- name    : QAdvOpNorm_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:52.183439+00:00
-- url     : https://prove2.me/theorems/2487beff-edc9-508b-8d53-dc87a4727f0d
-- title:
--   Games, online algorithms, the game operator E^H and M_E, quantum auxiliary-input and bit-fixing advantages, salted games and (γ, ∆)-diffuse games
-- statement:
--   - **Game** $G=(\mathrm{Sample},\mathrm{Query},\mathrm{Verify})$, purified: challenger register $C$ and public register $\mathrm{Pub}$ (challenge, answer, Query registers) started in a unit vector (purified coins); Sample and Verify make $T_{\mathrm{Sample}}$, $T_{\mathrm{Verify}}$ queries; one Query call makes one oracle query; the verification bit is a predicate of the final basis state. Search games have advantage $\Pr[\mathrm{win}]$, decision games $|\Pr[\mathrm{win}]-1/2|$.
--   - **Online algorithm** with at most $T$ Query calls (each possibly controlled on its own registers), input register $A$ and any finite workspace; the joint unitary $V^H$ of sampler, online algorithm and verifier.
--   - **Game operator** (Theorem 3.3): $E^H=(I_A\otimes\langle0|)(V^H)^\dagger\Pi V^H(I_A\otimes|0\rangle)$ (search), $(E^H_T-E^H_F)/2$ (decision); $M_E=\sum_H|H\rangle\langle H|\otimes E^H$.
--   - **QAI adversary** (Def. 3.2): $S$-qubit advice $\rho_H$ then an online algorithm; **bit-fixing adversary** (Def. 3.1): offline phase with at most $P$ queries on $O\otimes A\otimes Z\otimes B$, postselection on $B=0$ with positive probability, online algorithm on $A$. Winning probabilities are computed by running the experiment; $\mathrm{Adv}^{QAI}_G(S,T)$, $\mathrm{Adv}^{BF}_G(P,T)$ are the suprema.
--   - $\sup_A\|\Pi_{\le P}M_{E_A}\Pi_{\le P}\|_{op}$; the uniform-security hypothesis of Theorem 4.2 (no advice, oracle-independent input).
--   - **Salted game** $G_S$ (Def. 4.1), fixed-salt experiments, $M_{E(K)}=\frac1K\sum_sM_{E_s}$, and $\sup_A\|\Pi^{(K)}_{\le P}M_{E(K)_A}\Pi^{(K)}_{\le P}\|_{op}$.
--   - **$(\gamma,\Delta)$-diffuse game** (Def. 4.4): $0<\gamma\le1$, $\Delta>0$, $\tau_T\ge0$, $\kappa>0$ and $|\langle\psi|M_E|\psi\rangle|\le\tau_T+\kappa(\langle\psi|\Lambda|\psi\rangle/\Delta)^\gamma$ for every $T$-query online algorithm and unit $|\psi\rangle$ on the oracle, input and auxiliary registers.
--
--   **Formalization Note** Phase-oracle queries throughout (p. 10). Each Query call of an online algorithm may be controlled on the algorithm's own registers: Lemma 4.3 (p. 21) needs it, and for the concrete games a controlled call is a call with response label 0. In $G_S$ the adversary's Query_S register holds a salt $s'$, a direct query register $(x,u)$ for $H_{s'}$ with $s'\ne s$, and the base public register.
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, §3.1–3.3, pp. 13–15; Definitions 3.1, 3.2, 4.1, 4.4, pp. 13–23

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle

set_option autoImplicit false

open Matrix

/-!
Games, online algorithms, the game operator `E^H` and purified game operator `M_E`, the bit-fixing
and quantum auxiliary-input models with their advantages, salted games and `(γ, ∆)`-diffuse games
(Hhan, Jo, Liu, arXiv:2609.37467v1, §3.1–3.3, pp. 13–15; Definition 4.1, pp. 19–20;
Definition 4.4, p. 23).

Everything is purified with measurements deferred (p. 15): for a fixed oracle `H`, the sampler,
the online algorithm and the verifier form one matrix `V^H` on the joint register
`A ⊗ W ⊗ C ⊗ Pub` (input register `A`, online workspace `W`, the challenger's private register `C`
and the public register `Pub` through which the challenge, the answer and the `Query` calls pass).
The oracle register `O` only controls the computation (phase oracles are diagonal in `|H⟩`).
-/

namespace QAdvOpNorm

/-- Search games (advantage = winning probability) and decision games
(advantage = `|Pr[win] − 1/2|`), p. 14. -/
inductive GameKind
  | search
  | decision
  deriving DecidableEq

/-- The advantage of a winning probability `p`: `p` for a search game, `|p − 1/2|` for a decision
game (§3.2, p. 14). -/
noncomputable def advOf : GameKind → ℝ → ℝ
  | .search, p => p
  | .decision, p => |p - 1 / 2|

/-- A game `G = (C)`, `C = (Sample, Query, Verify)` (§3.1, p. 13), purified (p. 15).

* `C` is the challenger's private register (sampling coins, retained state, verifier workspace),
  `Pub` the public register (challenge, answer and the registers of `Query` calls); the challenger's
  registers start in the unit vector `init` (purified sampling randomness).
* `sample` is `Sample^H` with `TS` oracle queries, `verify` is `Verify^H` with `TV` oracle
  queries, and `iface` is one call of `Query^H` (one underlying oracle query; a call that makes no
  query uses response label `0`). All act on `C ⊗ Pub`.
* The verification result is the predicate `win` of the final basis state of `C ⊗ Pub` (the bit
  written to `V`; `Π = |1⟩⟨1|_V` is the projector onto `win`). -/
structure Game (Ω : OracleSpace) where
  /-- Search or decision game. -/
  kind : GameKind
  /-- The challenger's private register. -/
  C : Type
  [instFC : Fintype C]
  [instDC : DecidableEq C]
  /-- The public register (challenge, answer, `Query` registers). -/
  Pub : Type
  [instFP : Fintype Pub]
  [instDP : DecidableEq Pub]
  /-- The initial state of `C ⊗ Pub` (purified sampling randomness). -/
  init : C × Pub → ℂ
  /-- `T_Sample`. -/
  TS : ℕ
  /-- `T_Verify`. -/
  TV : ℕ
  /-- `Sample^H`. -/
  sample : QCirc Ω (C × Pub) TS
  /-- One call of `Query^H` (one oracle query). -/
  iface : QCirc Ω (C × Pub) 1
  /-- `Verify^H`. -/
  verify : QCirc Ω (C × Pub) TV
  /-- The verification bit `V` of a final basis state. -/
  win : C × Pub → Bool

attribute [instance] Game.instFC Game.instDC Game.instFP Game.instDP

/-- A well-formed game: unit initial state and unitary circuits. -/
def Game.WF {Ω : OracleSpace} (G : Game Ω) : Prop :=
  IsUnitVec G.init ∧ G.sample.WF ∧ G.iface.WF ∧ G.verify.WF

/-- `r = 2(T_Sample + T + T_Verify)`. -/
def Game.r {Ω : OracleSpace} (G : Game Ω) (T : ℕ) : ℕ :=
  2 * (G.TS + T + G.TV)

/-- An online algorithm (the algorithm used after the challenge is generated, p. 15) making at most
`T` calls to `Query^H`, with input register `A` (the advice register in the QAI model, the
register shared with the offline phase in the bit-fixing model) and any finite workspace `W`
started in `|w0⟩`: `t ≤ T` calls interleaved with the oracle-independent operations
`U_0, …, U_t` on `Pub ⊗ A ⊗ W`. Call `k` is applied controlled on `ctrl k` (a classical
predicate of `A ⊗ W`; `ctrl k ≡ true` is an ordinary call). -/
structure OnlineAlg (Pub : Type) (T : ℕ) (A : Type) where
  /-- The online workspace. -/
  W : Type
  [instFW : Fintype W]
  [instDW : DecidableEq W]
  /-- Its initial basis state. -/
  w0 : W
  /-- The number of `Query` calls. -/
  t : ℕ
  ht : t ≤ T
  /-- The operations `U_0, …, U_t` on `Pub ⊗ A ⊗ W`. -/
  U : ℕ → Matrix (Pub × A × W) (Pub × A × W) ℂ
  /-- Control of call `k`. -/
  ctrl : ℕ → A × W → Bool

attribute [instance] OnlineAlg.instFW OnlineAlg.instDW

/-- A well-formed online algorithm: `U_0, …, U_t` are unitary. -/
def OnlineAlg.WF {Pub : Type} [Fintype Pub] [DecidableEq Pub] {T : ℕ} {A : Type} [Fintype A]
    [DecidableEq A] (alg : OnlineAlg Pub T A) : Prop :=
  ∀ i, i ≤ alg.t → IsUnitaryMat (alg.U i)

section Experiment

variable {Ω : OracleSpace} (G : Game Ω) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]

/-- The joint register `A ⊗ (W ⊗ (C ⊗ Pub))`. -/
abbrev Full (alg : OnlineAlg G.Pub T A) : Type := A × (alg.W × (G.C × G.Pub))

/-- A challenger operation on `C ⊗ Pub`, identity on `A ⊗ W`. -/
def liftG (alg : OnlineAlg G.Pub T A) (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 then X r.2.2 c.2.2 else 0

/-- A `Query` call on `C ⊗ Pub` controlled on the predicate `b` of `A ⊗ W`. -/
def liftCtrl (alg : OnlineAlg G.Pub T A) (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (b : A × alg.W → Bool) : Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 then
    (if b (r.1, r.2.1) then X r.2.2 c.2.2 else if r.2.2 = c.2.2 then 1 else 0) else 0

/-- An adversary operation on `Pub ⊗ A ⊗ W`, identity on `C`. -/
def liftA (alg : OnlineAlg G.Pub T A) (Y : Matrix (G.Pub × A × alg.W) (G.Pub × A × alg.W) ℂ) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.2.2.1 = c.2.2.1 then Y (r.2.2.2, r.1, r.2.1) (c.2.2.2, c.1, c.2.1) else 0

/-- The online phase up to operation `k`: `U_k · Query^H · U_{k−1} ⋯ Query^H · U_0`. -/
noncomputable def advRunTo (alg : OnlineAlg G.Pub T A) (H : Ω.F) :
    ℕ → Matrix (Full G alg) (Full G alg) ℂ
  | 0 => liftA G alg (alg.U 0)
  | k + 1 => liftA G alg (alg.U (k + 1)) * liftCtrl G alg (G.iface.run H) (alg.ctrl k) *
      advRunTo alg H k

/-- The joint unitary `V^H = Verify^H · (online algorithm with Query^H) · Sample^H` (p. 15). -/
noncomputable def jointU (alg : OnlineAlg G.Pub T A) (H : Ω.F) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  liftG G alg (G.verify.run H) * advRunTo G alg H alg.t * liftG G alg (G.sample.run H)

/-- The initial state of `W ⊗ C ⊗ Pub` (everything but `A`): `|w0⟩ ⊗ init`. -/
def restInit (alg : OnlineAlg G.Pub T A) : alg.W × (G.C × G.Pub) → ℂ :=
  fun r => if r.1 = alg.w0 then G.init r.2 else 0

/-- The projector `Π_T` onto the accepting final states (`V = 1`), on the joint register. -/
def accProj (alg : OnlineAlg G.Pub T A) : Matrix (Full G alg) (Full G alg) ℂ :=
  Matrix.diagonal fun r => if G.win r.2.2 then 1 else 0

/-- The projector `Π_F = I − Π_T` onto the rejecting final states (`V = 0`). -/
def rejProj (alg : OnlineAlg G.Pub T A) : Matrix (Full G alg) (Full G alg) ℂ :=
  Matrix.diagonal fun r => if G.win r.2.2 then 0 else 1

/-- `(I_A ⊗ ⟨0|_W)(V^H)† Π V^H (I_A ⊗ |0⟩_W)` for a final projector `Π` (p. 15), where `|0⟩_W`
is the initial state of all registers other than `A`. -/
noncomputable def pulledOp (alg : OnlineAlg G.Pub T A) (H : Ω.F)
    (Pr : Matrix (Full G alg) (Full G alg) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ r, ∑ r', star (restInit G alg r) *
    ((jointU G alg H)ᴴ * Pr * jointU G alg H) (a, r) (a', r') * restInit G alg r'

/-- The game operator `E^H` of Theorem 3.3 (p. 15): `E^H = (I ⊗ ⟨0|)(V^H)†ΠV^H(I ⊗ |0⟩)` for a
search game and `E^H = (E^H_T − E^H_F)/2` for a decision game. -/
noncomputable def gameOp (alg : OnlineAlg G.Pub T A) (H : Ω.F) : Matrix A A ℂ :=
  match G.kind with
  | .search => pulledOp G alg H (accProj G alg)
  | .decision => (1 / 2 : ℂ) • (pulledOp G alg H (accProj G alg) - pulledOp G alg H (rejProj G alg))

/-- The purified game operator `M_E = Σ_H |H⟩⟨H|_O ⊗ E^H` on `O ⊗ A` (p. 15). -/
noncomputable def purOp (alg : OnlineAlg G.Pub T A) : Matrix (Ω.F × A) (Ω.F × A) ℂ :=
  fun r c => if r.1 = c.1 then gameOp G alg r.1 r.2 c.2 else 0

/-- The winning probability of a quantum auxiliary-input adversary (Definition 3.2, p. 14) with
online algorithm `alg` and advice family `{ρ_H}` on its input register:
`E_H Tr(Π V^H (ρ_H ⊗ |0⟩⟨0|) (V^H)†)`, computed by running the experiment. -/
noncomputable def winQAI (alg : OnlineAlg G.Pub T A) (ρ : Ω.F → Matrix A A ℂ) : ℝ :=
  (1 / (Fintype.card Ω.F : ℝ)) * ∑ H, (Matrix.trace (accProj G alg * jointU G alg H *
    (Matrix.of fun (r c : Full G alg) => ρ H r.1 c.1 * restInit G alg r.2 *
      star (restInit G alg c.2)) *
    (jointU G alg H)ᴴ)).re

/-- The offline phase of a `(P, T)`-bit-fixing adversary (Definition 3.1, pp. 13–14), purified:
registers `A` (shared with the online algorithm), an internal register `Z` and the flag `B`,
started in `|Ω_F⟩_O |a0, z0, 0⟩_{AZB}`, then at most `P` phase-oracle queries interleaved with
oracle-independent operations. -/
structure Offline (Ω : OracleSpace) (A : Type) (P : ℕ) where
  /-- The internal register `Z`. -/
  Z : Type
  [instFZ : Fintype Z]
  [instDZ : DecidableEq Z]
  /-- The initial basis state `|0⟩_A`. -/
  a0 : A
  /-- The initial basis state `|0⟩_Z`. -/
  z0 : Z
  /-- The number of offline queries. -/
  p : ℕ
  hp : p ≤ P
  /-- The offline circuit on `A ⊗ Z ⊗ B`. -/
  circ : QCirc Ω (A × (Z × Bool)) p

attribute [instance] Offline.instFZ Offline.instDZ

namespace Offline

variable {P : ℕ}

/-- Well-formedness: unitary operations. -/
def WF (off : Offline Ω A P) : Prop := off.circ.WF

/-- The purified offline state `Σ_H |F|^{−1/2} |H⟩_O ⊗ U^H |a0, z0, 0⟩` on `O ⊗ A ⊗ Z ⊗ B`. -/
noncomputable def state (off : Offline Ω A P) : Ω.F × (A × (off.Z × Bool)) → ℂ :=
  fun p => ((Real.sqrt (Fintype.card Ω.F : ℝ))⁻¹ : ℂ) *
    (off.circ.run p.1 *ᵥ ket (off.a0, (off.z0, false))) p.2

/-- `Pr[b = 0]`. -/
noncomputable def postProb (off : Offline Ω A P) : ℝ :=
  ∑ H, ∑ a, ∑ z, Complex.normSq (off.state (H, (a, (z, false))))

/-- The postselected state `|ψ_0⟩_{OAZB}` (flag `B = 0`, normalized). -/
noncomputable def postState (off : Offline Ω A P) : (Ω.F × A) × (off.Z × Bool) → ℂ :=
  fun p => if p.2.2 = false then
    off.state (p.1.1, (p.1.2, p.2)) / ((Real.sqrt off.postProb : ℝ) : ℂ) else 0

end Offline

/-- The winning probability of the bit-fixing adversary with online algorithm `alg` and offline
phase `off`: the online experiment is run on registers `A` of `|ψ_0⟩_{OAZB}` (controlled by the
oracle register `O`; `Z`, `B` untouched). -/
noncomputable def winBF {P : ℕ} (alg : OnlineAlg G.Pub T A) (off : Offline Ω A P) : ℝ :=
  ∑ H, ∑ zb : off.Z × Bool, normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
    fun r => off.postState ((H, r.1), zb) * restInit G alg r.2))

end Experiment

/-- `δ^QAI_G(S, T)` / `ε^QAI_G(S, T)` (`Adv^QAI_G(S, T)`, §3.2, p. 14): the supremum of the
advantage over `(S, T)`-quantum-auxiliary-input adversaries, i.e. an `S`-qubit advice state `ρ_H`
(a density matrix on `(ℂ²)^{⊗S}`) depending arbitrarily on `H`, followed by an online algorithm
with at most `T` `Query` calls and any workspace. -/
noncomputable def advQAI {Ω : OracleSpace} (G : Game Ω) (S T : ℕ) : ℝ :=
  sSup {x | ∃ alg : OnlineAlg G.Pub T (Fin S → Bool), alg.WF ∧
    ∃ ρ : Ω.F → Matrix (Fin S → Bool) (Fin S → Bool) ℂ, (∀ H, IsDensity (ρ H)) ∧
      x = advOf G.kind (winQAI G alg ρ)}

/-- `δ^BF_G(P, T)` / `ε^BF_G(P, T)` (`Adv^BF_G(P, T)`, §3.2, p. 14): the supremum of the advantage
over `(P, T)`-bit-fixing adversaries: any shared register `A`, an offline phase with at most `P`
queries whose postselection succeeds with positive probability, and an online algorithm on `A`
with at most `T` `Query` calls. -/
noncomputable def advBF {Ω : OracleSpace} (G : Game Ω) (P T : ℕ) : ℝ :=
  sSup {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A)
    (off : Offline Ω A P), alg.WF ∧ off.WF ∧ 0 < off.postProb ∧
      x = advOf G.kind (winBF G alg off)}

/-- The database-size-restricted operator norm `‖Π_{≤P} M Π_{≤P}‖_op` with `Π_{≤P} ⊗ I_A`. -/
noncomputable def sizeNorm {F A : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
    (Pi : Matrix F F ℂ) (M : Matrix (F × A) (F × A) ℂ) : ℝ :=
  opNorm (tensorId A Pi * M * tensorId A Pi)

/-- `sup_A ‖Π_{≤P} M_{E_A} Π_{≤P}‖_op` over online algorithms with at most `T` `Query` calls and
their input registers (Theorem 3.5, Corollary 3.6, pp. 16, 19), for a base model. -/
noncomputable def opSup (Ω : BaseModel) (G : Game Ω.space) (P T : ℕ) : ℝ :=
  sSup {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A),
    alg.WF ∧ x = sizeNorm (Ω.projLe P) (purOp G alg)}

/-- "Uniform success probability at most `ν`" / "uniform advantage at most `ε`" (Theorem 4.2,
p. 21): every online algorithm with at most `T` `Query` calls, started from an oracle-independent
input state `ρ` (no advice, no offline queries), has advantage at most `ν`. -/
def IsUniformBound {Ω : OracleSpace} (G : Game Ω) (T : ℕ) (ν : ℝ) : Prop :=
  ∀ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A), alg.WF →
    ∀ ρ : Matrix A A ℂ, IsDensity ρ → advOf G.kind (winQAI G alg (fun _ => ρ)) ≤ ν

/-! ### Salted games (Definition 4.1, pp. 19–20) -/

section Salting

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K)

/-- The public register of the salted game: the challenge salt, the salt `s′` of the adversary's
`Query_S` register, a direct query register `(x, u)` for oracles `H_{s′}` with `s′ ≠ s`, and the
base game's public register. -/
abbrev SaltPub : Type := (Fin K × Fin K × (Ω.X × Fin Ω.m)) × G.Pub

/-- A base-game circuit run on the oracle `H_s` of the challenge salt `s`. -/
def saltLiftCirc {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) :
    QCirc (saltSpace Ω K hK) ((Fin K × G.C) × SaltPub G K) t where
  U := fun i r c' => if r.1.1 = c'.1.1 ∧ r.2.1 = c'.2.1 then
    c.U i (r.1.2, r.2.2) (c'.1.2, c'.2.2) else 0
  q := fun i r => (((r.1.1, (c.q i (r.1.2, r.2.2)).1)), (c.q i (r.1.2, r.2.2)).2)

/-- One call of `Query_S((s, t), (s′, x)) = Query^{H_s}(t, x)` if `s′ = s`, `H_{s′}(x)` if
`s′ ≠ s` (p. 20): the base call on `H_s` when `s′ = s`, otherwise one query of `H_{s′}` on the
direct query register. -/
def saltIface : QCirc (saltSpace Ω K hK) ((Fin K × G.C) × SaltPub G K) 1 where
  U := fun i r c' => if r.1.1 = c'.1.1 ∧ r.2.1 = c'.2.1 then
    (if r.2.1.2.1 = r.1.1 then G.iface.U i (r.1.2, r.2.2) (c'.1.2, c'.2.2)
     else if r.1.2 = c'.1.2 ∧ r.2.2 = c'.2.2 then 1 else 0) else 0
  q := fun i r => if r.2.1.2.1 = r.1.1 then
      ((r.1.1, (G.iface.q i (r.1.2, r.2.2)).1), (G.iface.q i (r.1.2, r.2.2)).2)
    else ((r.2.1.2.1, r.2.1.2.2.1), r.2.1.2.2.2)

/-- The salted game with salt amplitudes `w`: the challenger holds the salt `s` (amplitude `w s`)
and the base challenger register; `Sample_S` outputs `(s, y)` (the salt is copied to the public
register and initializes the adversary's query salt), runs `Sample^{H_s}`; `Query_S` as in
`saltIface`; `Verify_S = Verify^{H_s}`. -/
noncomputable def saltedWith (w : Fin K → ℂ) : Game (saltSpace Ω K hK) where
  kind := G.kind
  C := Fin K × G.C
  Pub := SaltPub G K
  init := fun r => w r.1.1 * (if r.2.1.1 = r.1.1 ∧ r.2.1.2.1 = r.1.1 ∧ r.2.1.2.2 = Ω.q0 then 1 else 0) *
    G.init (r.1.2, r.2.2)
  TS := G.TS
  TV := G.TV
  sample := saltLiftCirc G K hK G.sample
  iface := saltIface G K hK
  verify := saltLiftCirc G K hK G.verify
  win := fun r => G.win (r.1.2, r.2.2)

/-- The salted game `G_S` (Definition 4.1): a uniformly random challenge salt `s ← [K]`. -/
noncomputable def saltedGame : Game (saltSpace Ω K hK) :=
  saltedWith G K hK (fun _ => ((Real.sqrt K)⁻¹ : ℂ))

/-- The fixed-salt experiment with challenge salt `s` (p. 20). -/
noncomputable def saltedFixed (s : Fin K) : Game (saltSpace Ω K hK) :=
  saltedWith G K hK (fun s' => if s' = s then 1 else 0)

/-- The averaged purified game operator `M_{E(K)} = (1/K) Σ_s M_{E_s}` of a salted online
algorithm, `E^H_(K) = (1/K) Σ_s E^H_s` (p. 20). -/
noncomputable def avgSaltOp {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (alg : OnlineAlg (SaltPub G K) T A) :
    Matrix ((Fin K → Ω.F) × A) ((Fin K → Ω.F) × A) ℂ :=
  (1 / (K : ℂ)) • ∑ s, purOp (saltedFixed G K hK s) alg

end Salting

/-- `sup_A ‖Π^(K)_{≤P} M_{E(K)_A} Π^(K)_{≤P}‖_op` over salted online algorithms with at most `T`
`Query_S` calls (Corollary 3.6 for the salted database hierarchy, p. 20). -/
noncomputable def saltedOpSup (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K)
    (P T : ℕ) : ℝ :=
  sSup {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg (SaltPub G K) T A),
    alg.WF ∧ x = sizeNorm (saltedProjLe Ω K P) (avgSaltOp G K hK alg)}

/-- A `(γ, ∆)`-diffuse game at query budget `T` with parameters `τ_T`, `κ` (Definition 4.4,
p. 23): `0 < γ ≤ 1`, `∆ > 0`, `τ_T ≥ 0`, `κ > 0`, and every online algorithm with at most `T`
`Query` calls and every unit vector `|ψ⟩` on the purified-oracle, input and auxiliary registers
satisfy `|⟨ψ|M_E|ψ⟩| ≤ τ_T + κ (⟨ψ|Λ|ψ⟩/∆)^γ` (`Λ` the model's database-size observable). -/
def IsDiffuse (Ω : BaseModel) (G : Game Ω.space) (T : ℕ) (γ Δ τ κ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 0 < Δ ∧ 0 ≤ τ ∧ 0 < κ ∧
  ∀ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A), alg.WF →
    ∀ (Aux : Type) (_ : Fintype Aux) (_ : DecidableEq Aux) (ψ : (Ω.space.F × A) × Aux → ℂ),
      IsUnitVec ψ →
      ‖expect (tensorId Aux (purOp G alg)) ψ‖ ≤
        τ + κ * ((expect (tensorId Aux (tensorId A Ω.Lam)) ψ).re / Δ) ^ γ

end QAdvOpNorm


