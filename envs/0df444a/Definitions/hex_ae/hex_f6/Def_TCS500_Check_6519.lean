-- Prove2me | Definitions.hex_ae.hex_f6.Def_TCS500_Check_6519
-- name    : TCS500_Check_6519
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:48:54.263049+00:00
-- url     : https://prove2.me/theorems/aef6aa5e-4475-5419-a9d7-b11a27a96530
-- title:
--   TCS-6519 · Quantum capacity of the qubit depolarizing channel
-- statement:
--   Determine the unassisted quantum-capacity function $Q(q)=Q(\mathcal D_q)$ for every real $q\in[0,1]$, where the qubit depolarizing channel is
--
--   $$
--   \mathcal D_q(\rho)=(1-q)\rho+\frac q3(X\rho X+Y\rho Y+Z\rho Z).
--   $$
--
--    The parameter $q$ is the total probability of a nonidentity Pauli error. Capacity uses the operational definition below and is measured in qubits per independent channel use. The quantitative benchmark accepts a function with absolute error at most $1/100$ throughout the whole domain.
--
--   ### Definitions and conventions
--
--   For the standard basis $|0\rangle,|1\rangle$ of $\mathbb C^2$, define $X|0\rangle=|1\rangle$, $X|1\rangle=|0\rangle$, $Z|0\rangle=|0\rangle$, $Z|1\rangle=-|1\rangle$, and $Y=iXZ$, where $i^2=-1$. Each of the three nonidentity errors has probability $q/3$, and identity has probability $1-q$. The formula therefore defines a channel for every real $q\in[0,1]$. On general matrices it extends complex-linearly. In the coding definition, take $A=B=\mathbb C^2$ and $\Phi=\mathcal D_q$. The parameter is fixed across a code block and across the sequence of block lengths; a different parameter may have a different code sequence.
--
--   A density matrix on $\mathbb C^d$ is a Hermitian matrix $\rho=\rho^\dagger$ satisfying $v^\dagger\rho v\ge0$ for every vector $v$ and $\operatorname{Tr}\rho=1$. Dagger denotes conjugate transpose and trace is the sum of diagonal entries. A quantum channel from $\mathbb C^a$ to $\mathbb C^b$ is a complex-linear map on matrices of the form $\Psi(X)=\sum_j K_jXK_j^\dagger$, with finitely many $b$-by-$a$ matrices obeying $\sum_j K_j^\dagger K_j=I_a$. These are precisely the completely positive trace-preserving maps, abbreviated CPTP. Matrices in coding operations may have arbitrary complex entries. Memorylessness means that $n$ uses of a fixed channel $\Phi:A\to B$ act as the tensor power $\Phi^{\otimes n}$, with independent noise and the same channel on every use.
--
--   For each integer $n\ge1$, a code consists of a nonnegative integer $k_n$, a CPTP encoder $E_n$ from $k_n$ qubits to $A^{\otimes n}$, and a CPTP decoder $D_n$ from $B^{\otimes n}$ to $k_n$ qubits. A qubit is a copy of $\mathbb C^2$, so the message space has dimension $2^{k_n}$. Let
--
--   $$
--   |\Omega_k\rangle=2^{-k/2}\sum_{x\in\{0,1\}^k}|x\rangle_R\otimes|x\rangle_M
--   $$
--
--    be a maximally entangled unit vector between an untouched reference register $R$ and a message register $M$, each of dimension $2^k$. For $k=0$, both spaces are one-dimensional and the sum has one term. The entanglement fidelity of a code is
--
--   $$
--   F_n=\langle\Omega_{k_n}|\bigl[\operatorname{id}_R\otimes(D_n\circ\Phi^{\otimes n}\circ E_n)\bigr](|\Omega_{k_n}\rangle\langle\Omega_{k_n}|)|\Omega_{k_n}\rangle.
--   $$
--
--    The identity map leaves the reference unchanged, and $\circ$ denotes composition, with the rightmost operation applied first. This tests preservation of quantum information and its correlations, rather than only classical basis labels.
--
--   A real rate $r\ge0$ is achievable if there is a sequence of these codes, one for every $n\ge1$, such that $F_n\to1$ and $\liminf_{n\to\infty}k_n/n\ge r$. Define $Q(\Phi)$ as the supremum of achievable rates, in qubits per channel use. Rate zero is always achievable. The encoder and decoder may jointly process their entire blocks, use local ancillary systems and discard local systems. There is no bound on their computation or circuit sizes and no uniformity requirement on the sequence of codes. They depend on the channel but not on the unknown input message state. No preshared entanglement, additional classical communication, feedback or auxiliary quantum channel is supplied. The reference in the fidelity test is a mathematical test system, not a communication resource. The whole coding map is trace preserving: postselecting a successful event for free is not allowed. This is asymptotic, vanishing-error, unassisted quantum transmission capacity.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Give an unambiguous real-valued function $g:[0,1]\to\mathbb R$, together with a complete Lean-checked proof that
--
--   $$
--   |g(q)-Q(q)|\le\frac1{100}\qquad\text{for every real }q\in[0,1].
--   $$
--
--    The proof must establish both the lower and upper sides of this absolute error bound in qubits per channel use. Exact equality with $Q$ also qualifies. A finite table, uncertified numerical plot, or restatement of the defining optimization or supremum does not determine the requested curve. There is no prescribed formula grammar, finite representation for the argument $q$, or polynomial evaluation-time requirement. The inherited numerical acceptance is weaker than the source's exact-capacity question; a solution at this tolerance need not settle the exact positive-capacity threshold.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : ℝ → ℝ`. Import `Definitions.Def_TCS500_Check_6519` and use `TCS500_Check_6519 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6519, Quantum capacity of the qubit depolarizing channel. https://vaclavrozhon.github.io/atlas/index.html#TCS-6519
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Channels.lean
--   Reference: The private classical capacity and quantum capacity of a quantum channel IEEE Transactions on Information Theory 51, 44–55; arXiv v6, Section 5 and Proposition 7: operational quantum transmission and regularized coherent information. Full selected section checked on 16 September 2026. https://arxiv.org/abs/quant-ph/0304127

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

def TCS500_Check_6519 (guess : ℝ → ℝ) : Prop :=
  Atlas500.B.tcs6519 guess


