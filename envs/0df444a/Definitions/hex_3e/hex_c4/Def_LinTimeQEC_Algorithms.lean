-- Prove2me | Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms
-- name    : LinTimeQEC_Algorithms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:51.018486+00:00
-- url     : https://prove2.me/theorems/3ec4fad7-fcaa-5769-b6aa-1a74bcd54904
-- title:
--   Error-reduction Algorithms 1-4 on the code of a Z-graph
-- statement:
--   A vertex **qualifies** for a vector $w$ on the other side if it is adjacent to strictly more 1's than 0's of $w$.
--
--   - **Algorithm 1** (sequential, X errors). State $(\tilde X_x,\tilde X_q)$ on $(R_2,R_1)$, initially $0$; residual syndrome $\hat\sigma_z=\sigma_z+D\tilde X_x+B\tilde X_q$ on $L_2$. One step flips **one** qualifying bit of $\tilde X_x$ or $\tilde X_q$ (any choice). The run **stops** when $\hat\sigma_z=0$ or no bit qualifies; an output is $\tilde X_{Res}=A^T\tilde X_x+\tilde X_q$ of a stopped state reachable from $0$.
--   - **Algorithm 2** (sequential, Z errors). State $(\tilde Z_z,\tilde Z_{Res})$ on $(L_2,L_1)$; residual $\hat\sigma_x=\sigma_x+A\tilde Z_{Res}+D^T\tilde Z_z$ on $R_2$; same flipping and stopping rule; output $\tilde Z_{Res}$.
--   - **Algorithm 3** (parallel, X errors). Every bit of $\tilde X_x$, $\tilde X_q$ that qualifies for $\sigma_z$ flips simultaneously; output $(\tilde X_x,\tilde X_q,\tilde X_{Res}=A^T\tilde X_x+\tilde X_q)$.
--   - **Algorithm 4** (parallel, Z errors). $\tilde Z_z$: every $L_2$ bit qualifying for $\sigma_x$; $\tilde Z_{Res}\leftarrow B^T\tilde Z_z$; $\hat\sigma_x\leftarrow\sigma_x+C\tilde Z_z$; every $L_1$ bit of $\tilde Z_{Res}$ qualifying for $\hat\sigma_x$ flips; output $\tilde Z_{Res}$.
--
--   **Formalization Note** The printed loops of Algorithms 1-2 run `while σ̃ ≠ σ`, which never ends when no bit qualifies but the residual syndrome is nonzero (e.g. a single check-bit error with $\Delta_1,\Delta_2\ge2$); the proof of Lemma 5.1 itself stops "when there is no message bit for the algorithm to flip". The stopping rule here is the corrected one. Algorithms 1-2 choose the flipped bit arbitrarily, so they are relations and every run is considered.
-- source:
--   arXiv:2603.04543v2, Algorithm 1, p. 25; Algorithm 2, p. 27; Algorithm 3, p. 28; Algorithm 4, p. 31

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph

set_option autoImplicit false

/-!
The error-reduction algorithms of Section 5 (Wills, Lin, Zhang, Hsieh, arXiv:2603.04543v2,
Algorithm 1, p. 25; Algorithm 2, p. 27; Algorithm 3, p. 28; Algorithm 4, p. 31).

Algorithms 1 and 2 flip one qualifying bit at a time, chosen arbitrarily; they are modelled as
step relations and every run is considered. They stop when the residual syndrome is zero or
no bit qualifies (the printed loop `while σ̃ ≠ σ` does not stop when no bit qualifies but the
residual syndrome is nonzero). Algorithms 3 and 4 are deterministic functions.
-/

namespace LinTimeQEC

namespace ZGraph

variable {n m : ℕ} (G : ZGraph n m)

/-! ### Algorithm 1 (sequential, X errors) -/

/-- State of Algorithm 1: the approximations `X̃x` (on `R2`) and `X̃q` (on `R1`). -/
abbrev Alg1State (n m : ℕ) := (Fin m → ZMod 2) × (Fin n → ZMod 2)

/-- The residual syndrome `σ̂z = σz + D·X̃x + B·X̃q` on `L2` (lines 5, 7). -/
def alg1Resid (σz : Fin m → ZMod 2) (s : Alg1State n m) : Fin m → ZMod 2 :=
  σz + G.D.mulVec s.1 + G.B.mulVec s.2

/-- An `R2` bit `r` qualifies: it is adjacent to strictly more 1's than 0's of `w` on `L2`. -/
def qualR2 (w : Fin m → ZMod 2) (r : Fin m) : Prop :=
  (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 0).card <
    (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 1).card

/-- An `R1` bit `j` qualifies: it is adjacent to strictly more 1's than 0's of `w` on `L2`. -/
def qualR1 (w : Fin m → ZMod 2) (j : Fin n) : Prop :=
  (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 0).card <
    (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 1).card

/-- One iteration of Algorithm 1 (line 6): flip one qualifying bit of `X̃x` or `X̃q`. -/
def alg1Step (σz : Fin m → ZMod 2) (s t : Alg1State n m) : Prop :=
  (∃ r, G.qualR2 (G.alg1Resid σz s) r ∧ t = (Function.update s.1 r (s.1 r + 1), s.2)) ∨
  (∃ j, G.qualR1 (G.alg1Resid σz s) j ∧ t = (s.1, Function.update s.2 j (s.2 j + 1)))

/-- Algorithm 1 has stopped: the residual syndrome is zero or no bit qualifies. -/
def alg1Stopped (σz : Fin m → ZMod 2) (s : Alg1State n m) : Prop :=
  G.alg1Resid σz s = 0 ∨
    ((∀ r, ¬ G.qualR2 (G.alg1Resid σz s) r) ∧ ∀ j, ¬ G.qualR1 (G.alg1Resid σz s) j)

/-- `out` is the output `X̃Res = Aᵀ·X̃x + X̃q` (line 9) of some complete run of Algorithm 1
on input `σz`. -/
def Alg1Output (σz : Fin m → ZMod 2) (out : Fin n → ZMod 2) : Prop :=
  ∃ s, Relation.ReflTransGen (G.alg1Step σz) (0, 0) s ∧ G.alg1Stopped σz s ∧
    out = G.A.transpose.mulVec s.1 + s.2

/-! ### Algorithm 2 (sequential, Z errors) -/

/-- State of Algorithm 2: `Z̃z` (on `L2`) and `Z̃Res` (on `L1`). -/
abbrev Alg2State (n m : ℕ) := (Fin m → ZMod 2) × (Fin n → ZMod 2)

/-- The residual syndrome `σ̂x = σx + A·Z̃Res + Dᵀ·Z̃z` on `R2` (lines 5, 7). -/
def alg2Resid (σx : Fin m → ZMod 2) (s : Alg2State n m) : Fin m → ZMod 2 :=
  σx + G.A.mulVec s.2 + G.D.transpose.mulVec s.1

/-- An `L2` bit `ℓ` qualifies: adjacent to strictly more 1's than 0's of `w` on `R2`. -/
def qualL2 (w : Fin m → ZMod 2) (ℓ : Fin m) : Prop :=
  (Finset.univ.filter fun r => G.d ℓ r = true ∧ w r = 0).card <
    (Finset.univ.filter fun r => G.d ℓ r = true ∧ w r = 1).card

/-- An `L1` bit `i` qualifies: adjacent to strictly more 1's than 0's of `w` on `R2`. -/
def qualL1 (w : Fin m → ZMod 2) (i : Fin n) : Prop :=
  (Finset.univ.filter fun r => G.a i r = true ∧ w r = 0).card <
    (Finset.univ.filter fun r => G.a i r = true ∧ w r = 1).card

/-- One iteration of Algorithm 2 (line 6). -/
def alg2Step (σx : Fin m → ZMod 2) (s t : Alg2State n m) : Prop :=
  (∃ ℓ, G.qualL2 (G.alg2Resid σx s) ℓ ∧ t = (Function.update s.1 ℓ (s.1 ℓ + 1), s.2)) ∨
  (∃ i, G.qualL1 (G.alg2Resid σx s) i ∧ t = (s.1, Function.update s.2 i (s.2 i + 1)))

/-- Algorithm 2 has stopped. -/
def alg2Stopped (σx : Fin m → ZMod 2) (s : Alg2State n m) : Prop :=
  G.alg2Resid σx s = 0 ∨
    ((∀ ℓ, ¬ G.qualL2 (G.alg2Resid σx s) ℓ) ∧ ∀ i, ¬ G.qualL1 (G.alg2Resid σx s) i)

/-- `out` is the output `Z̃Res` of some complete run of Algorithm 2 on input `σx`. -/
def Alg2Output (σx : Fin m → ZMod 2) (out : Fin n → ZMod 2) : Prop :=
  ∃ s, Relation.ReflTransGen (G.alg2Step σx) (0, 0) s ∧ G.alg2Stopped σx s ∧ out = s.2

/-! ### Algorithms 3 and 4 (parallel) -/

/-- Algorithm 3: every bit of `X̃x` (on `R2`) and `X̃q` (on `R1`) adjacent to strictly more 1's
than 0's of `σz` flips simultaneously; the output is `X̃Res = Aᵀ·X̃x + X̃q`. Returns
`(X̃x, X̃q, X̃Res)`. -/
noncomputable def alg3 (σz : Fin m → ZMod 2) :
    (Fin m → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  open Classical in
  let xx : Fin m → ZMod 2 := fun r => if G.qualR2 σz r then 1 else 0
  let xq : Fin n → ZMod 2 := fun j => if G.qualR1 σz j then 1 else 0
  (xx, xq, G.A.transpose.mulVec xx + xq)

/-- Algorithm 4: round 1 flips every bit of `Z̃z` (on `L2`) with majority 1 in `σx`;
`Z̃Res ← Bᵀ·Z̃z`; `σ̂x ← σx + C·Z̃z`; round 2 flips every bit of `Z̃Res` (on `L1`) with
majority 1 in `σ̂x`. Returns the output `Z̃Res`. -/
noncomputable def alg4 (σx : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  open Classical in
  let zz : Fin m → ZMod 2 := fun ℓ => if G.qualL2 σx ℓ then 1 else 0
  let zres : Fin n → ZMod 2 := G.B.transpose.mulVec zz
  let σhat : Fin m → ZMod 2 := σx + G.C.mulVec zz
  fun i => zres i + if G.qualL1 σhat i then 1 else 0

end ZGraph

end LinTimeQEC


