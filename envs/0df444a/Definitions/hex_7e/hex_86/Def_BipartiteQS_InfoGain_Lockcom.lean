-- Prove2me | Definitions.hex_7e.hex_86.Def_BipartiteQS_InfoGain_Lockcom
-- name    : BipartiteQS_InfoGain_Lockcom
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:31.557845+00:00
-- url     : https://prove2.me/theorems/7e86b579-4f49-5fc5-8c8a-0516d0b2b328
-- title:
--   Protocol CS-Bob-LOCKCOM(log d, {𝟙, U}) with a cheating Bob: commit state, V_cheat, V_prepare, detection probability and the ensemble E^C (4.11)
-- statement:
--   Let $G$ label the computational basis of $\mathbb C^G$, $d=|G|$, $U_0=\mathbb 1$, $U_1=U$.
--
--   * **Commit** (p. 156): honest Alice prepares $|\psi\rangle=\tfrac1{\sqrt{2d}}\sum_{x,r}|x\rangle_X|r\rangle_R|r\rangle_{R'}U_r|x\rangle_Y$ and sends $Y$ to Bob; $R'$ is the reveal information.
--   * **Cheating Bob**: an isometry $V_{cheat}:Y\to CQ$ (a unitary with Bob's ancilla in $|0\rangle$); after receiving $R'$, an isometry $V_{prepare}:R'Q\to R'ST$; he sends $S\cong\mathbb C^G$ to Alice and keeps $T$.
--   * **Detection probability** (p. 157): Alice measures $S$ in the computational basis; $P_{det}=\tfrac1d\sum_x(1-\operatorname{Tr}|x\rangle\langle x|\rho^S_x)$ with $\rho^S_x$ the state of $S$ conditioned on $X=x$ (normalised).
--   * $\rho^C_{xr}=\tfrac1{p_xp_r}\operatorname{Tr}_{XRR'Q}|xr\rangle\langle xr|\,|\psi\rangle\langle\psi|^{XRR'CQ}$ ($p_x=\tfrac1d$, $p_r=\tfrac12$), $\rho^C_x=\tfrac12(\rho^C_{x0}+\rho^C_{x1})$ and $E^C=\{p_x,\rho^C_x\}$ (4.11); $\chi(E^C)$ is Bob's classical information gain.
--
--   **Formalization Note** States are amplitude vectors on product index types; $\rho^S_x$ is normalised by $1/p_x=d$, as the $\rho^Z_{xr}$ on the same page are by $1/(p_xp_r)$ (with the printed unnormalised $\rho^S_x$, of trace $1/d$, the printed formula would be at least $1-1/d$ for every strategy, honest Bob included). The partial trace defining $\rho^S_x$ also removes $C$, which the printed $|\psi\rangle^{XRR'ST}$ leaves implicit.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Protocol 1 and the cheating model, pp. 156–157

import Mathlib
import Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic

/-!
# CS-Bob-LOCKCOM(log d, {𝟙, U}) against a cheating Bob (Christandl 2006, §4.3.3, pp. 156–157)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Protocol 1 and the sequence of events for honest Alice and cheating Bob,
PDF pages 183–184.

Systems: `X ≅ ℂ^G` (Alice's string `x`), `R, R′ ≅ ℂ^2` (the basis choice `r` and its copy, the
reveal information), `Y ≅ ℂ^G` (the system sent to Bob), Bob's registers `C` (classical part),
`Q` (quantum part), `S ≅ ℂ^G` (sent back to Alice) and `T` (kept). States are written as
amplitude vectors on product index types.

* Commit (p. 156): `|ψ⟩ = (2d)^{-1/2} Σ_{x,r} |x⟩_X |r⟩_R |r⟩_{R′} U_r|x⟩_Y`.
* `V_cheat : Y → CQ` (p. 156), here an isometry `V : ℂ^G → ℂ^C ⊗ ℂ^Q` (`V†V = 𝟙`; a unitary on
  `Y` and Bob's ancilla in `|0⟩`, the communication model of p. 154).
* `V_prepare : R′Q → R′ST` (p. 157), an isometry `W` (`W†W = 𝟙`) acting on `R′Q` only.
* Detection probability (p. 157): `(1/d) Σ_x (1 − Tr |x⟩⟨x| ρ^S_x)`, with `ρ^S_x` the state of `S`
  conditioned on `X = x` (normalised, as the `1/(p_x p_r)` of the `ρ^Z_{xr}` on the same page).
* `ρ^C_{xr} = (1/(p_x p_r)) Tr_{XRR′Q} |xr⟩⟨xr| |ψ⟩⟨ψ|^{XRR′CQ}` and
  `E^C = {p_x, ρ^C_x}`, `ρ^C_x = ½(ρ^C_{x0} + ρ^C_{x1})` (4.11), `p_x = 1/d`, `p_r = 1/2`.
-/

noncomputable section

open scoped Matrix ComplexConjugate

namespace BipartiteQS.InfoGain

open QAlgorithms

variable {G C Q T : Type*} [Fintype G] [DecidableEq G] [Fintype C] [Fintype Q] [Fintype T]

/-- The commit state on `X R R′ Y` (p. 156):
`|ψ⟩ = (2d)^{-1/2} Σ_{x,r} |x⟩_X |r⟩_R |r⟩_{R′} U_r|x⟩_Y`, `U_0 = 𝟙`, `U_1 = U`; amplitude at
`(x, r, r′, y)` is `[r = r′] (U_r)_{y x} / √(2d)`. -/
def commitState (U : Matrix G G ℂ) : G × Fin 2 × Fin 2 × G → ℂ :=
  fun ⟨x, r, r', y⟩ =>
    if r = r' then unitaryJ U r y x / ((Real.sqrt (2 * Fintype.card G) : ℝ) : ℂ) else 0

/-- The state on `X R R′ C Q` after Bob's `V_cheat : Y → CQ` (p. 156). -/
def afterCheat (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ) : G × Fin 2 × Fin 2 × (C × Q) → ℂ :=
  fun ⟨x, r, r', cq⟩ => ∑ y, V cq y * commitState U (x, r, r', y)

/-- The state on `X R C (R′ S T)` after Bob's `V_prepare : R′Q → R′ST` (p. 157). -/
def afterPrepare (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ)
    (W : Matrix (Fin 2 × (G × T)) (Fin 2 × Q) ℂ) : G × Fin 2 × C × (Fin 2 × (G × T)) → ℂ :=
  fun ⟨x, r, c, o⟩ => ∑ r', ∑ q, W o (r', q) * afterCheat U V (x, r, r', (c, q))

/-- `ρ^S_x` (p. 157): the state of `S` conditioned on Alice's `X = x`, i.e.
`(1/p_x) Tr_{XRR′CT} |x⟩⟨x| |ψ⟩⟨ψ|` with `p_x = 1/d`. -/
def condStateS (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ)
    (W : Matrix (Fin 2 × (G × T)) (Fin 2 × Q) ℂ) (x : G) : Matrix G G ℂ :=
  Matrix.of fun s s' => (Fintype.card G : ℂ) *
    ∑ r, ∑ c, ∑ r'', ∑ t, afterPrepare U V W (x, r, c, (r'', (s, t))) *
      conj (afterPrepare U V W (x, r, c, (r'', (s', t))))

/-- The probability that Alice detects Bob cheating (p. 157):
`(1/d) Σ_x (1 − Tr |x⟩⟨x| ρ^S_x)`. -/
def detectionProb (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ)
    (W : Matrix (Fin 2 × (G × T)) (Fin 2 × Q) ℂ) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ x, (1 - (ketBra x * condStateS U V W x).trace.re)

/-- `ρ^C_{xr} = (1/(p_x p_r)) Tr_{XRR′Q} |xr⟩⟨xr| |ψ⟩⟨ψ|^{XRR′CQ}` (p. 157), `p_x p_r = 1/(2d)`. -/
def condStateC (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ) (x : G) (r : Fin 2) :
    Matrix C C ℂ :=
  Matrix.of fun c c' => (2 * (Fintype.card G : ℂ)) *
    ∑ r', ∑ q, afterCheat U V (x, r, r', (c, q)) * conj (afterCheat U V (x, r, r', (c', q)))

/-- `ρ^C_x = ½(ρ^C_{x0} + ρ^C_{x1})` (4.11). -/
def stateC (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ) (x : G) : Matrix C C ℂ :=
  (1 / 2 : ℂ) • (condStateC U V x 0 + condStateC U V x 1)

/-- Bob's classical information gain `χ(E^C)`, `E^C = {p_x = 1/d, ρ^C_x}` (4.11). -/
def chiEC [DecidableEq C] (U : Matrix G G ℂ) (V : Matrix (C × Q) G ℂ) : ℝ :=
  holevoChi (fun _ : G => 1 / (Fintype.card G : ℝ)) (stateC U V)

end BipartiteQS.InfoGain


