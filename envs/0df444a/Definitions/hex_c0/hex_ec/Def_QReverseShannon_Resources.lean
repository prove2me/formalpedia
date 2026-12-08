-- Prove2me | Definitions.hex_c0.hex_ec.Def_QReverseShannon_Resources
-- name    : QReverseShannon_Resources
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:34.561937+00:00
-- url     : https://prove2.me/theorems/c0ec1b35-12cc-5552-8783-3b998f364665
-- title:
--   Asymptotic resource calculus: protocols, standard and channel resources, reducibility $\le$ and clean reducibility $\le_{CL}$
-- statement:
--   A **protocol** runs a finite number of rounds. In round $t$ Alice applies an isometry to her memory and emits a forward register; it passes through the round's forward link to Bob. Bob applies an isometry to his memory and the received register and emits a backward register, which passes through the backward link and joins Alice's memory. Static resources are present at the start. At the end each party applies an isometry onto its output and a junk register. For standard resources the links carry $q$ qubits (identity) and $c$ classical bits (complete dephasing: a cbit channel leaks the bit to the environment). The static state is $|\Phi_2\rangle^{\otimes e}\otimes|\phi_N\rangle$, where $|\phi_N\rangle=(\sum_{j=1}^N1/j)^{-1/2}\sum_{j=1}^Nj^{-1/2}|jj\rangle$ is the embezzling state of Eq. (5).
--
--   A **target** block has Alice inputs $X_F\times X_A$, Bob inputs $X_B$, outputs $Y_A$ (Alice) and $Y_B$ (Bob), and an ideal map $T$. On $X_F$ only a fixed input $\sigma$ is required (relative resource, $\sigma=\rho^{\otimes n}$); on $X_A$, $X_B$ every input is required (diamond norm). A protocol achieves the target within $\varepsilon$ if, for every state $\tau$ of the free inputs, $\|(\mathrm{id}\otimes(P-T))(\Phi_\sigma\otimes\Phi_\tau)\|_1\le\varepsilon$. Here $P$ is the protocol with the junk discarded ($\le$), or $P$ is compared with $T\otimes|j_Aj_B\rangle\langle j_Aj_B|$ ($\le_{CL}$: the junk must be left in a fixed state).
--
--   $\beta\le\alpha$ for a standard source $\alpha=Q_1[q\to q]+Q_2[q\leftarrow q]+C_1[c\to c]+C_2[c\leftarrow c]+E[qq](+[\text{¤¤}])$ means: for all $\varepsilon,\delta>0$ and all large $n$ there is a protocol with isometric local operations using at most $\lceil(1+\delta)nQ_1\rceil$ forward qubits in total (and likewise for the other rates; $E$ may be unlimited; an embezzling state of any rank only with $[\text{¤¤}]$) that achieves an admissible $n$-block of $\beta$ within $\varepsilon$. Target families: $\langle\mathcal N_F\rangle$, $\langle\mathcal N\rangle$ ($n$ uses, worst case), $\langle\mathcal N_F:\rho\rangle$, $\langle\mathcal N:\rho\rangle$ (on $\Phi_\rho^{\otimes n}$), $c\langle W\rangle$ ($\lceil cn\rceil$ uses of an isometry $W$), standard targets with finite rates ($\lceil n\cdot\text{rate}\rceil$ units; $[\text{¤¤}]$ as a target means outputting some $|\phi_M\rangle$), and sums (tensor products). As a **source**, $\langle\mathcal N_F:\rho\rangle$ is only guaranteed on $\rho^{\otimes m}$: $\beta\le\langle\mathcal N_F:\rho\rangle$ means that for all $\varepsilon,\delta>0$ and all large $n$ there are a protocol on $m=\lceil(1+\delta)n\rceil$ parallel uses and a tolerance $\eta>0$ (which may depend on $n$) such that the protocol works within $\varepsilon$ for every channel implementation $\eta$-close to $\mathcal N_F^{\otimes m}$ on $\Phi_\rho^{\otimes m}$: $m$ exact uses of $\mathcal N_F$, guaranteed only on the support of $\rho^{\otimes m}$.
--
--   **Formalization Note.** Every local operation with discarding is an isometry followed by a later discard, so isometric protocols with a final discard are the general LO protocols. A clean protocol is one whose discarded registers end in a fixed state up to the error; the environment of a cbit channel is part of the resource, not a discarded register. Errors are written as bounds, never as suprema.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. I-B, p. 3; Eq. (5), p. 4; Sec. II-C, pp. 12-13

import Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# The asymptotic resource calculus: protocols, standard resources, channel resources, `≤` and `≤_CL`

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5:

* Sec. I-B, p. 3: "Many independent uses of a noisy channel N, i.e. `N^{⊗n}`, corresponds to an
  asymptotic resource `⟨N⟩`, while standard resources such as ebits … or instances of a noiseless
  qubit channel from Alice to Bob are denoted `[qq]` and `[q → q]` … Communication from Bob to
  Alice is denoted by `[q ← q]` and `[c ← c]`." "A resource β is said to be locally asymptotically
  reducible to α if there is an asymptotically faithful transformation from α to β via local
  operations: that is, for any ε, δ > 0 and for all sufficiently large n, n(1 + δ) copies of α can
  be transformed into n copies of β with overall error < ε." "The clean version of this
  reducibility, `≤_CL`, … adds the restriction that any quantum subsystem discarded during the
  transformation be in the `|0⟩` state up to an error that vanishes in the limit of large n."
  "When α ≤ β and β ≤ α we have a resource equivalence."
* Sec. I-B, p. 3: the relative resource `⟨N : ρ⟩` "whose asymptotic accuracy is guaranteed or
  required only when n uses of N are fed an input of the form `ρ^{⊗n}`"; the coherent feedback
  channel `N_F^{A→BE}` "in which the part of the output that does not go to Bob is retained by
  Alice".
* Sec. I-C, Eq. (5), p. 4: the embezzling state `|ϕ_N⟩ = (∑_{j=1}^N 1/j)^{-1/2} ∑_{j=1}^N j^{-1/2}|j⟩|j⟩`;
  Sec. II-C, p. 13: "`[¤¤] = ⋃_{N ≥ 1} ⟨ϕ_N⟩`".
* Sec. II-C, p. 13: "sending any classical message leaks the message to the environment by
  definition" (a cbit channel is `|x⟩ ↦ |x⟩_B|x⟩_{Env}`; tracing the environment dephases).

**Model.** A protocol is a finite sequence of rounds between Alice and Bob. In round `t` Alice
applies an isometry to her memory and emits a forward register, which passes through the round's
forward link to Bob; Bob applies an isometry to his memory and the received register and emits a
backward register, which passes through the backward link and is appended to Alice's memory.
Static resources (ebits, an embezzling state, or an arbitrary shared state) are present at the
start. All local operations are isometries; whatever Alice and Bob do not output is kept in junk
registers `J_A`, `J_B` until the end. A non-clean protocol discards the junk (every local
operation with discarding is an isometry followed by a later discard); a clean protocol must
leave the junk in a fixed state `|j_A⟩|j_B⟩`, up to the error. The cbit links leak to the
environment (dephasing); the environment of a resource is not a discarded subsystem.
-/

open Matrix WildeQIT
open scoped Kronecker

namespace QReverseShannon

/-! ## Operator helpers -/

/-- Conjugation `X ↦ V X V†`. -/
def conjBy {m n : Type} [Fintype n] (V : Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ :=
  V * X * Vᴴ

/-- Reindex a square matrix along an equivalence of index types. -/
def reidx {m n : Type} (e : m ≃ n) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  Matrix.reindex e e X

/-- `(a × b) × c ≃ (a × c) × b`. -/
def swap23 (a b c : Type) : (a × b) × c ≃ (a × c) × b :=
  (Equiv.prodAssoc a b c).trans
    ((Equiv.prodCongr (Equiv.refl a) (Equiv.prodComm b c)).trans (Equiv.prodAssoc a c b).symm)

/-- A map on operators is a **quantum channel** (CPTP) when it has a Choi–Kraus form, i.e. agrees
with a published Kraus-form channel. -/
def IsChannelMap {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix X X ℂ → Matrix Y Y ℂ) : Prop :=
  ∃ N : QChannel X Y, ∀ M, Φ M = N.apply M

/-! ## The round engine -/

/-- Alice's memory at the start of round `t`: her initial memory, and after round `t` her
retained register `MA' t` together with Bob's backward register `GB t`. -/
def memA (MA0 : Type) (MA' GB : ℕ → Type) : ℕ → Type
  | 0 => MA0
  | t + 1 => MA' t × GB t

instance instFintypeMemA (MA0 : Type) (MA' GB : ℕ → Type) [Fintype MA0] [∀ t, Fintype (MA' t)]
    [∀ t, Fintype (GB t)] : ∀ t, Fintype (memA MA0 MA' GB t)
  | 0 => inferInstanceAs (Fintype MA0)
  | t + 1 => inferInstanceAs (Fintype (MA' t × GB t))

instance instDecEqMemA (MA0 : Type) (MA' GB : ℕ → Type) [DecidableEq MA0] [∀ t, DecidableEq (MA' t)]
    [∀ t, DecidableEq (GB t)] : ∀ t, DecidableEq (memA MA0 MA' GB t)
  | 0 => inferInstanceAs (DecidableEq MA0)
  | t + 1 => inferInstanceAs (DecidableEq (MA' t × GB t))

/-- An **interactive two-party protocol** with Alice input `XA`, Bob input `XB`, Alice output
`YA`, Bob output `YB`, static shared registers `SA` (Alice) and `SB` (Bob), and per-round
forward registers `FA t` (sent) / `FB t` (received) and backward registers `GB t`. The links
themselves and the static state are supplied when the protocol is run (`Proto.map`). -/
structure Proto (XA XB YA YB SA SB : Type) (FA FB GB : ℕ → Type) where
  /-- number of rounds -/
  r : ℕ
  /-- Alice's initial memory -/
  MA0 : Type
  /-- Alice's memory after emitting in round `t` -/
  MA' : ℕ → Type
  /-- Bob's memory at the start of round `t` -/
  MB : ℕ → Type
  /-- junk registers kept to the end -/
  JA : Type
  JB : Type
  [fMA0 : Fintype MA0]
  [dMA0 : DecidableEq MA0]
  [fMA' : ∀ t, Fintype (MA' t)]
  [dMA' : ∀ t, DecidableEq (MA' t)]
  [fMB : ∀ t, Fintype (MB t)]
  [dMB : ∀ t, DecidableEq (MB t)]
  [fJA : Fintype JA]
  [dJA : DecidableEq JA]
  [fJB : Fintype JB]
  [dJB : DecidableEq JB]
  /-- the fixed state `|j_A⟩` that a clean protocol must leave in Alice's junk -/
  jA : JA
  /-- the fixed state `|j_B⟩` for Bob's junk -/
  jB : JB
  /-- Alice's initial isometry on her input and static share -/
  encA : Matrix MA0 (XA × SA) ℂ
  /-- Bob's initial isometry on his input and static share -/
  encB : Matrix (MB 0) (XB × SB) ℂ
  /-- Alice's isometry in round `t`: memory → retained memory ⊗ forward register -/
  UA : ∀ t, Matrix (MA' t × FA t) (memA MA0 MA' GB t) ℂ
  /-- Bob's isometry in round `t`: memory ⊗ received register → memory ⊗ backward register -/
  UB : ∀ t, Matrix (MB (t + 1) × GB t) (MB t × FB t) ℂ
  /-- Alice's final isometry onto output ⊗ junk -/
  decA : Matrix (YA × JA) (memA MA0 MA' GB r) ℂ
  /-- Bob's final isometry onto output ⊗ junk -/
  decB : Matrix (YB × JB) (MB r) ℂ

attribute [instance] Proto.fMA0 Proto.dMA0 Proto.fMA' Proto.dMA' Proto.fMB Proto.dMB Proto.fJA
  Proto.dJA Proto.fJB Proto.dJB

namespace Proto

variable {XA XB YA YB SA SB : Type} {FA FB GB : ℕ → Type}
  [Fintype XA] [DecidableEq XA] [Fintype XB] [DecidableEq XB]
  [Fintype YA] [DecidableEq YA] [Fintype YB] [DecidableEq YB]
  [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB]
  [∀ t, Fintype (FA t)] [∀ t, DecidableEq (FA t)] [∀ t, Fintype (FB t)] [∀ t, DecidableEq (FB t)]
  [∀ t, Fintype (GB t)] [∀ t, DecidableEq (GB t)]

/-- Every local operation of the protocol is an isometry. -/
def IsIsometric (P : Proto XA XB YA YB SA SB FA FB GB) : Prop :=
  IsIsometry P.encA ∧ IsIsometry P.encB ∧ (∀ t, IsIsometry (P.UA t)) ∧ (∀ t, IsIsometry (P.UB t)) ∧
    IsIsometry P.decA ∧ IsIsometry P.decB

/-- Alice's memory at the start of round `t`. -/
abbrev MA (P : Proto XA XB YA YB SA SB FA FB GB) (t : ℕ) : Type := memA P.MA0 P.MA' GB t

/-- One round, as a map on the global operators of `MA t × MB t`: Alice's isometry, the forward
link on `FA t`, Bob's isometry, the backward link on `GB t`; the backward register joins Alice's
memory. -/
noncomputable def round (P : Proto XA XB YA YB SA SB FA FB GB)
    (fwd : ∀ t, Matrix (FA t) (FA t) ℂ → Matrix (FB t) (FB t) ℂ)
    (bwd : ∀ t, Matrix (GB t) (GB t) ℂ → Matrix (GB t) (GB t) ℂ) (t : ℕ)
    (X : Matrix (P.MA t × P.MB t) (P.MA t × P.MB t) ℂ) :
    Matrix (P.MA (t + 1) × P.MB (t + 1)) (P.MA (t + 1) × P.MB (t + 1)) ℂ :=
  let X1 := conjBy (P.UA t ⊗ₖ (1 : Matrix (P.MB t) (P.MB t) ℂ)) X
  let X2 := idTensor (P.MA' t × P.MB t) (fwd t) (reidx (swap23 _ _ _) X1)
  let X3 := conjBy ((1 : Matrix (P.MA' t) (P.MA' t) ℂ) ⊗ₖ P.UB t)
    (reidx (Equiv.prodAssoc _ _ _) X2)
  let X4 := idTensor (P.MA' t × P.MB (t + 1)) (bwd t) (reidx (Equiv.prodAssoc _ _ _).symm X3)
  reidx (swap23 _ _ _) X4

/-- The global state after `t` rounds, as a function of the state after the initial isometries. -/
noncomputable def run (P : Proto XA XB YA YB SA SB FA FB GB)
    (fwd : ∀ t, Matrix (FA t) (FA t) ℂ → Matrix (FB t) (FB t) ℂ)
    (bwd : ∀ t, Matrix (GB t) (GB t) ℂ → Matrix (GB t) (GB t) ℂ) :
    (t : ℕ) → Matrix (P.MA 0 × P.MB 0) (P.MA 0 × P.MB 0) ℂ →
      Matrix (P.MA t × P.MB t) (P.MA t × P.MB t) ℂ
  | 0 => fun X => X
  | t + 1 => fun X => P.round fwd bwd t (P.run fwd bwd t X)

/-- **The map implemented by the protocol**, from the inputs `XA × XB` to the outputs with junk
`(YA × JA) × (YB × JB)`, given the links and the static shared state `ω` on `SA × SB`. -/
noncomputable def map (P : Proto XA XB YA YB SA SB FA FB GB)
    (fwd : ∀ t, Matrix (FA t) (FA t) ℂ → Matrix (FB t) (FB t) ℂ)
    (bwd : ∀ t, Matrix (GB t) (GB t) ℂ → Matrix (GB t) (GB t) ℂ)
    (ω : Matrix (SA × SB) (SA × SB) ℂ) (X : Matrix (XA × XB) (XA × XB) ℂ) :
    Matrix ((YA × P.JA) × (YB × P.JB)) ((YA × P.JA) × (YB × P.JB)) ℂ :=
  let X0 : Matrix (P.MA 0 × P.MB 0) (P.MA 0 × P.MB 0) ℂ :=
    conjBy (P.encA ⊗ₖ P.encB) (reidx (Equiv.prodProdProdComm _ _ _ _) (X ⊗ₖ ω))
  conjBy (P.decA ⊗ₖ P.decB) (P.run fwd bwd P.r X0)

end Proto

/-! ## Targets and the error of a protocol -/

/-- Discard the junk registers: `Tr_{J_A J_B}`. -/
def discardJ {YA YB JA JB : Type} [Fintype JA] [Fintype JB]
    (X : Matrix ((YA × JA) × (YB × JB)) ((YA × JA) × (YB × JB)) ℂ) : Matrix (YA × YB) (YA × YB) ℂ :=
  Matrix.of fun y y' => ∑ ja, ∑ jb, X ((y.1, ja), (y.2, jb)) ((y'.1, ja), (y'.2, jb))

/-- `M ⊗ |j_A⟩⟨j_A| ⊗ |j_B⟩⟨j_B|`, the ideal output of a clean protocol. -/
def withJunk {YA YB JA JB : Type} [DecidableEq JA] [DecidableEq JB] (jA : JA) (jB : JB)
    (M : Matrix (YA × YB) (YA × YB) ℂ) : Matrix ((YA × JA) × (YB × JB)) ((YA × JA) × (YB × JB)) ℂ :=
  Matrix.of fun y y' =>
    if y.1.2 = jA ∧ y'.1.2 = jA ∧ y.2.2 = jB ∧ y'.2.2 = jB then
      M (y.1.1, y.2.1) (y'.1.1, y'.2.1) else 0

/-- A **target**: one block of a resource to be produced. Alice's input is `XF × XA`, where on
`XF` only the fixed input state `σ` is required (the relative part `⟨N : ρ⟩`, with `σ = ρ^{⊗n}`;
`XF` is trivial otherwise) and on `XA`, `XB` every input is required (worst case, diamond norm).
`T` is the ideal map to Alice's output `YA` and Bob's output `YB`. -/
structure QTarget where
  XF : Type
  XA : Type
  XB : Type
  YA : Type
  YB : Type
  [fXF : Fintype XF]
  [dXF : DecidableEq XF]
  [fXA : Fintype XA]
  [dXA : DecidableEq XA]
  [fXB : Fintype XB]
  [dXB : DecidableEq XB]
  [fYA : Fintype YA]
  [dYA : DecidableEq YA]
  [fYB : Fintype YB]
  [dYB : DecidableEq YB]
  /-- the fixed input on `XF` -/
  σ : Matrix XF XF ℂ
  /-- the ideal map -/
  T : Matrix ((XF × XA) × XB) ((XF × XA) × XB) ℂ → Matrix (YA × YB) (YA × YB) ℂ

attribute [instance] QTarget.fXF QTarget.dXF QTarget.fXA QTarget.dXA QTarget.fXB QTarget.dXB
  QTarget.fYA QTarget.dYA QTarget.fYB QTarget.dYB

/-- `Φ` is within `ε` of `Ψ` on the inputs the target requires: for every state `τ` on the free
inputs `XA × XB`, on the purified input `Φ_σ ⊗ Φ_τ` (references for both),
`‖(id_R ⊗ (Φ − Ψ))(Φ_σ ⊗ Φ_τ)‖₁ ≤ ε`. -/
def ErrLE (β : QTarget) {Y : Type} [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix ((β.XF × β.XA) × β.XB) ((β.XF × β.XA) × β.XB) ℂ → Matrix Y Y ℂ) (ε : ℝ) : Prop :=
  ∀ τ : Matrix (β.XA × β.XB) (β.XA × β.XB) ℂ, IsDensityOperator τ →
    traceNorm
      (idTensor (β.XF × (β.XA × β.XB)) Φ
          (ketbra (fun p : (β.XF × (β.XA × β.XB)) × ((β.XF × β.XA) × β.XB) =>
            purif β.σ (p.1.1, p.2.1.1) * purif τ (p.1.2, (p.2.1.2, p.2.2)))) -
        idTensor (β.XF × (β.XA × β.XB)) Ψ
          (ketbra (fun p : (β.XF × (β.XA × β.XB)) × ((β.XF × β.XA) × β.XB) =>
            purif β.σ (p.1.1, p.2.1.1) * purif τ (p.1.2, (p.2.1.2, p.2.2))))) ≤ ε

/-- The protocol's map achieves the target within `ε`: after discarding the junk (non-clean), or
against `T ⊗ |j_A j_B⟩⟨j_A j_B|` with the junk kept (clean, `≤_CL`). -/
def Achieves (β : QTarget) {JA JB : Type} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (jA : JA) (jB : JB)
    (Φ : Matrix ((β.XF × β.XA) × β.XB) ((β.XF × β.XA) × β.XB) ℂ →
      Matrix ((β.YA × JA) × (β.YB × JB)) ((β.YA × JA) × (β.YB × JB)) ℂ)
    (clean : Bool) (ε : ℝ) : Prop :=
  if clean then ErrLE β Φ (fun X => withJunk jA jB (β.T X)) ε
  else ErrLE β (fun X => discardJ (Φ X)) β.T ε

/-! ## Standard resources -/

/-- The message register of a round: `q` qubits and `c` classical bits. -/
abbrev QMsg (q c : ℕ) : Type := (Fin q → Fin 2) × (Fin c → Fin 2)

/-- The link of a round: identity on the qubits, complete dephasing of the classical bits (a cbit
channel `|x⟩ ↦ |x⟩|x⟩_{Env}` with the environment traced out). -/
def msgLink {q c : ℕ} (X : Matrix (QMsg q c) (QMsg q c) ℂ) : Matrix (QMsg q c) (QMsg q c) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then X x y else 0

/-- Static share of a standard protocol: `e` ebit halves and half of an embezzling state of
Schmidt rank `N`. -/
abbrev StdShare (e N : ℕ) : Type := (Fin e → Fin 2) × Fin N

/-- `|Φ₂⟩^{⊗e}` on `(Fin e → Fin 2) × (Fin e → Fin 2)`: `2^{-e/2} ∑_a |a⟩|a⟩`. -/
noncomputable def ebitsVec (e : ℕ) : (Fin e → Fin 2) × (Fin e → Fin 2) → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2)⁻¹ : ℂ) ^ e else 0

/-- **Embezzling state** (Eq. (5), p. 4): `|ϕ_N⟩ = (∑_{j=1}^N 1/j)^{-1/2} ∑_{j=1}^N j^{-1/2}|j⟩|j⟩`,
with `j ∈ Fin N` standing for `j + 1`. -/
noncomputable def embezVec (N : ℕ) : Fin N × Fin N → ℂ :=
  fun p => if p.1 = p.2 then
      ((Real.sqrt (∑ j : Fin N, (1 : ℝ) / ((j : ℝ) + 1)))⁻¹ * (Real.sqrt ((p.1 : ℝ) + 1))⁻¹ : ℝ)
    else 0

/-- The static state `|Φ₂⟩^{⊗e} ⊗ |ϕ_N⟩` on `StdShare e N × StdShare e N` (Alice's half first). -/
noncomputable def stdShareVec (e N : ℕ) : StdShare e N × StdShare e N → ℂ :=
  fun p => ebitsVec e (p.1.1, p.2.1) * embezVec N (p.1.2, p.2.2)

/-- A **standard resource** `Q₁[q→q] + Q₂[q←q] + C₁[c→c] + C₂[c←c] + E[qq] (+ [¤¤])` as a source:
nonnegative rates (read through `⌈·⌉₊`), `E` unlimited when `Eunl`, and access to embezzling states
of every size when `emb`. -/
structure QSource where
  Q1 : ℝ
  Q2 : ℝ
  C1 : ℝ
  C2 : ℝ
  E : ℝ
  Eunl : Bool
  emb : Bool

/-- A standard protocol on `n(1+δ)` copies of `α`: at most `⌈(1+δ) n Q₁⌉` forward qubits in total,
and likewise for backward qubits, forward and backward cbits and ebits (no bound when `E` is
unlimited); an embezzling state of rank `N ≥ 1` only if `[¤¤]` is available (`N = 1` is the
trivial product state). -/
def QSource.Allows (α : QSource) (δ : ℝ) (n r : ℕ) (qf cf qb cb : ℕ → ℕ) (e N : ℕ) : Prop :=
  (∑ t ∈ Finset.range r, qf t) ≤ ⌈(1 + δ) * n * α.Q1⌉₊ ∧
  (∑ t ∈ Finset.range r, qb t) ≤ ⌈(1 + δ) * n * α.Q2⌉₊ ∧
  (∑ t ∈ Finset.range r, cf t) ≤ ⌈(1 + δ) * n * α.C1⌉₊ ∧
  (∑ t ∈ Finset.range r, cb t) ≤ ⌈(1 + δ) * n * α.C2⌉₊ ∧
  (α.Eunl = true ∨ e ≤ ⌈(1 + δ) * n * α.E⌉₊) ∧
  1 ≤ N ∧ (α.emb = true ∨ N = 1)

/-- **Asymptotic reducibility** `β ≤ α` (`clean = false`) and `β ≤_CL α` (`clean = true`) of a
target family `β` (`β n T`: `T` is an admissible `n`-block of β) to a standard source `α`
(Sec. I-B, p. 3; Sec. II-C, p. 12): for every `ε, δ > 0` and all sufficiently large `n` there is a
standard protocol on `n(1+δ)` copies of `α`, with isometric local operations, achieving an
admissible block of `β` within `ε`. -/
def QReduces (α : QSource) (β : ℕ → QTarget → Prop) (clean : Bool) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ T : QTarget, β n T ∧
    ∃ (qf cf qb cb : ℕ → ℕ) (e N : ℕ)
      (P : Proto (T.XF × T.XA) T.XB T.YA T.YB (StdShare e N) (StdShare e N)
        (fun t => QMsg (qf t) (cf t)) (fun t => QMsg (qf t) (cf t)) (fun t => QMsg (qb t) (cb t))),
      α.Allows δ n P.r qf cf qb cb e N ∧ P.IsIsometric ∧
      Achieves T P.jA P.jB (P.map (fun _ => msgLink) (fun _ => msgLink) (ketbra (stdShareVec e N)))
        clean ε

/-! ## Target families -/

/-- The target of `m` parallel uses of an isometry `W : X₀ → Y_A ⊗ Y_B` (Alice keeps `Y_A`, Bob
receives `Y_B`), required on every input (`⟨W⟩`, diamond norm). -/
noncomputable def isoTgt {X0 Ya Yb : Type} [Fintype X0] [DecidableEq X0] [Fintype Ya]
    [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (W : Matrix (Ya × Yb) X0 ℂ) (m : ℕ) : QTarget where
  XF := Unit
  XA := Fin m → X0
  XB := Unit
  YA := Fin m → Ya
  YB := Fin m → Yb
  σ := 1
  T := fun X => reidx (Equiv.arrowProdEquivProdArrow _ _ _)
    (conjBy (matPow W m) (Matrix.of fun x x' => X (((), x), ()) (((), x'), ())))

/-- The target of `m` uses of an isometry `W : X₀ → Y_A ⊗ Y_B` required only on the purified
input `σ₀^{⊗m}` (the relative resource `⟨W : σ₀⟩`). -/
noncomputable def isoTgtRel {X0 Ya Yb : Type} [Fintype X0] [DecidableEq X0] [Fintype Ya]
    [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (W : Matrix (Ya × Yb) X0 ℂ) (σ0 : Matrix X0 X0 ℂ)
    (m : ℕ) : QTarget where
  XF := Fin m → X0
  XA := Unit
  XB := Unit
  YA := Fin m → Ya
  YB := Fin m → Yb
  σ := matPow σ0 m
  T := fun X => reidx (Equiv.arrowProdEquivProdArrow _ _ _)
    (conjBy (matPow W m) (Matrix.of fun x x' => X ((x, ()), ()) ((x', ()), ())))

/-- Drop Alice's output of a target (trace it out): a non-feedback target from a feedback one. -/
def QTarget.dropA (T : QTarget) : QTarget where
  XF := T.XF
  XA := T.XA
  XB := T.XB
  YA := Unit
  YB := T.YB
  σ := T.σ
  T := fun X => Matrix.of fun y y' => ∑ a, T.T X (a, y.2) (a, y'.2)

/-- The Stinespring isometry regrouped with Alice's part `E` first: `N_F : A → E ⊗ B`. -/
def isoFB {A B E : Type} (U : Matrix (B × E) A ℂ) : Matrix (E × B) A ℂ :=
  Matrix.of fun eb a => U (eb.2, eb.1) a

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

/-- `⟨N_F⟩`: `n` uses of the coherent feedback channel, `E^n` to Alice, `B^n` to Bob, worst case. -/
noncomputable def chanFTgt (U : Matrix (B × E) A ℂ) : ℕ → QTarget → Prop :=
  fun n T => T = isoTgt (isoFB U) n

/-- `⟨N⟩`: `n` uses of the channel, `B^n` to Bob, worst case (diamond norm). -/
noncomputable def chanTgt (U : Matrix (B × E) A ℂ) : ℕ → QTarget → Prop :=
  fun n T => T = (isoTgt (isoFB U) n).dropA

/-- `⟨N_F : ρ⟩`: `n` uses of the feedback channel, required only on `Φ_ρ^{⊗n}`. -/
noncomputable def relFTgt (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℕ → QTarget → Prop :=
  fun n T => T = isoTgtRel (isoFB U) ρ n

/-- `⟨N : ρ⟩`: `n` uses of the channel, required only on `Φ_ρ^{⊗n}`. -/
noncomputable def relTgt (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℕ → QTarget → Prop :=
  fun n T => T = (isoTgtRel (isoFB U) ρ n).dropA

/-- `c⟨W⟩` for a rate `c > 0`: `⌈c n⌉` uses of the isometry `W` (worst case). Used with `c = 1/n`
for the resource `(1/n)⟨V_n ∘ N_F^{⊗n}⟩` of Theorem 3(e). -/
noncomputable def scaledIsoTgt {X0 Ya Yb : Type} [Fintype X0] [DecidableEq X0] [Fintype Ya]
    [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (c : ℝ) (W : Matrix (Ya × Yb) X0 ℂ) :
    ℕ → QTarget → Prop :=
  fun n T => T = isoTgt W ⌈c * n⌉₊

/-- A **standard resource as a target**, `Q₁[q→q] + Q₂[q←q] + C₁[c→c] + C₂[c←c] + E[qq] (+ [¤¤])`
with finite rates. -/
structure QStd where
  Q1 : ℝ
  Q2 : ℝ
  C1 : ℝ
  C2 : ℝ
  E : ℝ
  emb : Bool

/-- The `n`-block of a standard target with embezzling rank `M`: Alice's inputs are the
`⌈nQ₁⌉` forward qubits and `⌈nC₁⌉` forward cbits, Bob's the backward ones; they arrive at the other
party (cbits dephased), and `⌈nE⌉` ebits and `|ϕ_M⟩` are output. -/
noncomputable def stdBlock (β : QStd) (n M : ℕ) : QTarget where
  XF := Unit
  XA := QMsg ⌈n * β.Q1⌉₊ ⌈n * β.C1⌉₊
  XB := QMsg ⌈n * β.Q2⌉₊ ⌈n * β.C2⌉₊
  YA := QMsg ⌈n * β.Q2⌉₊ ⌈n * β.C2⌉₊ × StdShare ⌈n * β.E⌉₊ M
  YB := QMsg ⌈n * β.Q1⌉₊ ⌈n * β.C1⌉₊ × StdShare ⌈n * β.E⌉₊ M
  σ := 1
  T := fun X => Matrix.of fun y y' =>
    (if y.2.1.2 = y'.2.1.2 ∧ y.1.1.2 = y'.1.1.2 then
        X (((), y.2.1), y.1.1) (((), y'.2.1), y'.1.1) else 0) *
      ketbra (stdShareVec ⌈n * β.E⌉₊ M) (y.1.2, y.2.2) (y'.1.2, y'.2.2)

/-- The family of a standard target: embezzling rank `M = 1` without `[¤¤]`, any `M ≥ 1` with it
(`[¤¤] = ⋃_M ⟨ϕ_M⟩`, p. 13). -/
def stdTgt (β : QStd) : ℕ → QTarget → Prop :=
  fun n T => ∃ M : ℕ, 1 ≤ M ∧ (β.emb = true ∨ M = 1) ∧ T = stdBlock β n M

/-- Tensor product of two targets (the sum `β₁ + β₂` of resources), inputs and outputs grouped by
party. -/
noncomputable def QTarget.tensor (T1 T2 : QTarget) : QTarget where
  XF := T1.XF × T2.XF
  XA := T1.XA × T2.XA
  XB := T1.XB × T2.XB
  YA := T1.YA × T2.YA
  YB := T1.YB × T2.YB
  σ := T1.σ ⊗ₖ T2.σ
  T := fun X =>
    reidx (Equiv.prodProdProdComm _ _ _ _)
      (QFairEx.kronMap T1.T T2.T
        (Matrix.of fun x x' =>
          X (((x.1.1.1, x.2.1.1), (x.1.1.2, x.2.1.2)), (x.1.2, x.2.2))
            (((x'.1.1.1, x'.2.1.1), (x'.1.1.2, x'.2.1.2)), (x'.1.2, x'.2.2))))

/-- The sum `β₁ + β₂` of two target families. -/
def tgtAdd (β1 β2 : ℕ → QTarget → Prop) : ℕ → QTarget → Prop :=
  fun n T => ∃ T1 T2, β1 n T1 ∧ β2 n T2 ∧ T = T1.tensor T2

/-! ## The relative feedback channel as a source -/

/-- A protocol using `m` parallel uses of a feedback channel `A → E ⊗ B` (`E` returned to Alice,
`B` to Bob) and nothing else: Alice's isometric encoding into the channel inputs, then the
decoding isometries of both parties. -/
structure FBProto (XA XB YA YB A B E : Type) (m : ℕ) where
  MA : Type
  JA : Type
  JB : Type
  [fMA : Fintype MA]
  [dMA : DecidableEq MA]
  [fJA : Fintype JA]
  [dJA : DecidableEq JA]
  [fJB : Fintype JB]
  [dJB : DecidableEq JB]
  encA : Matrix (MA × (Fin m → A)) XA ℂ
  decA : Matrix (YA × JA) (MA × (Fin m → E)) ℂ
  decB : Matrix (YB × JB) (XB × (Fin m → B)) ℂ

attribute [instance] FBProto.fMA FBProto.dMA FBProto.fJA FBProto.dJA FBProto.fJB FBProto.dJB

/-- All three operations of an `FBProto` are isometries. -/
def FBProto.IsIsometric {XA XB YA YB : Type} [DecidableEq XA] [DecidableEq XB] [Fintype YA]
    [Fintype YB] {m : ℕ} (P : FBProto XA XB YA YB A B E m) : Prop :=
  IsIsometry P.encA ∧ IsIsometry P.decA ∧ IsIsometry P.decB

/-- The map of an `FBProto` when the `m` channel uses are implemented by the map `W`. -/
noncomputable def FBProto.map {XA XB YA YB : Type} [Fintype XA] [DecidableEq XA] [Fintype XB]
    [DecidableEq XB] [Fintype YA] [Fintype YB] {m : ℕ} (P : FBProto XA XB YA YB A B E m)
    (W : Matrix (Fin m → A) (Fin m → A) ℂ → Matrix ((Fin m → E) × (Fin m → B)) ((Fin m → E) × (Fin m → B)) ℂ)
    (X : Matrix (XA × XB) (XA × XB) ℂ) :
    Matrix ((YA × P.JA) × (YB × P.JB)) ((YA × P.JA) × (YB × P.JB)) ℂ :=
  let X1 := conjBy (P.encA ⊗ₖ (1 : Matrix XB XB ℂ)) X
  let X2 := idTensor (P.MA × XB) W (reidx (swap23 _ _ _) X1)
  conjBy (P.decA ⊗ₖ P.decB) (reidx (Equiv.prodProdProdComm _ _ _ _) X2)

/-- `m` uses of the coherent feedback channel `N_F^{⊗m}` as a map, outputs `E^m × B^m`. -/
noncomputable def feedbackPow (U : Matrix (B × E) A ℂ) (m : ℕ)
    (X : Matrix (Fin m → A) (Fin m → A) ℂ) :
    Matrix ((Fin m → E) × (Fin m → B)) ((Fin m → E) × (Fin m → B)) ℂ :=
  Matrix.of fun eb eb' =>
    conjBy (isoPow U m) X (eb.2, eb.1) (eb'.2, eb'.1)

/-- **`β ≤ ⟨N_F : ρ⟩`**: the relative feedback channel as a source. Its accuracy is guaranteed only
on `ρ^{⊗m}` (p. 3): for every `ε, δ > 0` and all large `n` there are a protocol on
`m = ⌈(1+δ) n⌉` uses and a tolerance `η > 0` (which may depend on `n`) such that the protocol
produces an admissible block of `β` within `ε` (junk discarded) whenever the uses are implemented
by **any** channel `W` that is `η`-close to `N_F^{⊗m}` on `Φ_ρ^{⊗m}`. Since `η` may depend on `n`,
this is the use of `m` exact copies of `N_F` (p. 3: "n(1 + δ) copies of α"), guaranteed only on
the support of `ρ^{⊗m}`; a tolerance fixed before `n` would let an implementation that is wrong
only on a set of `ρ^{⊗m}`-weight `→ 0` corrupt any fixed codeword. -/
def RelFReduces (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) (β : ℕ → QTarget → Prop) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ η > (0 : ℝ), ∃ T : QTarget, β n T ∧
    ∃ P : FBProto (T.XF × T.XA) T.XB T.YA T.YB A B E ⌈(1 + δ) * n⌉₊, P.IsIsometric ∧
      ∀ W, IsChannelMap W → RelLE W (feedbackPow U ⌈(1 + δ) * n⌉₊) (matPow ρ ⌈(1 + δ) * n⌉₊) η →
        ErrLE T (fun X => discardJ (P.map W X)) T.T ε

end QReverseShannon


