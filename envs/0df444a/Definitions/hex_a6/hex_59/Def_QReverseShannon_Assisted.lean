-- Prove2me | Definitions.hex_a6.hex_59.Def_QReverseShannon_Assisted
-- name    : QReverseShannon_Assisted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:44.942317+00:00
-- url     : https://prove2.me/theorems/a659e654-5944-5566-9a75-380335c2997a
-- title:
--   Assisted coding protocols and their average success probability; the one-bit classical channel
-- statement:
--   An assisted coding protocol is a protocol (as in the resource calculus) whose input is Alice's classical message $x$ (the basis state $|x\rangle$), whose output is Bob's message register measured in the computational basis (every POVM of Bob is such a measurement after an isometry), whose static state is an arbitrary shared pure state, whose forward link in each round is one use of the channel (or one classical bit), and whose backward link is noiseless quantum communication of any dimension. The success probability is $\frac1{|\mathrm{Msg}|}\sum_x\Pr[\text{Bob outputs }x\mid x]$.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. IV-E1 and footnote 12, pp. 27-28

import Definitions.hex_c0.hex_ec.Def_QReverseShannon_Resources

/-!
# Assisted coding protocols and their success probability (strong converse, guessing bound)

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Sec. IV-E1, pp. 27-28:

"The general principle behind these strong converses is based on the fact that m forward cbits,
assisted by arbitrary back communication and entanglement, can transmit m + k bits only with
success probability `≤ 2^{−k}`." Footnote 12: "Suppose a protocol exists that achieves success
probability q on a randomly chosen m + k-bit input." "… attempting to code at a rate `C_E + δ`
results in the probability of successful decoding being `≤ exp(−nδ′)` … even if arbitrary
entangled states and back communication are for free."

An assisted coding protocol is a `Proto` (the round engine of the resource calculus) whose input is
Alice's classical message `x ∈ Msg` (the basis state `|x⟩`), whose output is Bob's register
`Msg`, measured in the computational basis (any POVM of Bob is such a measurement after an
isometry, by Naimark), whose static state is an arbitrary shared pure state, whose forward link
in each round is one use of the given channel (or one classical bit), and whose backward link is
noiseless quantum communication of any dimension.
-/

open Matrix

namespace QReverseShannon

/-- The **average success probability** `(1/|Msg|) ∑_x Pr[Bob outputs x | Alice's input x]` of a
protocol with message set `Msg`, given its links and static state. -/
noncomputable def successProb {Msg SA SB : Type} [Fintype Msg] [DecidableEq Msg] [Fintype SA]
    [DecidableEq SA] [Fintype SB] [DecidableEq SB] {FA FB GB : ℕ → Type} [∀ t, Fintype (FA t)]
    [∀ t, DecidableEq (FA t)] [∀ t, Fintype (FB t)] [∀ t, DecidableEq (FB t)] [∀ t, Fintype (GB t)]
    [∀ t, DecidableEq (GB t)] (P : Proto Msg Unit Unit Msg SA SB FA FB GB)
    (fwd : ∀ t, Matrix (FA t) (FA t) ℂ → Matrix (FB t) (FB t) ℂ)
    (bwd : ∀ t, Matrix (GB t) (GB t) ℂ → Matrix (GB t) (GB t) ℂ) (ω : Matrix (SA × SB) (SA × SB) ℂ) :
    ℝ :=
  (1 / (Fintype.card Msg : ℝ)) * ∑ x : Msg,
    (discardJ (P.map fwd bwd ω (Matrix.single (x, ()) (x, ()) 1)) ((), x) ((), x)).re

/-- A one-bit classical channel: complete dephasing of a qubit. -/
def dephaseBit (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then X i j else 0

end QReverseShannon


