-- Prove2me | Definitions.hex_5a.hex_c6.Def_OneGateComplexity_Selector
-- name    : OneGateComplexity_Selector
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:20.429633+00:00
-- url     : https://prove2.me/theorems/5ac64572-9ed8-5552-9ea5-a21caefe8794
-- title:
--   Mixing bound (4.10), block decomposition, $C_j$, $\Phi$ and the two-test selector
-- statement:
--   **Mixing bound** `MixingBound C_mix` (Lemma 4's conclusion, p. 14): for every $n$, with $m=C_{\mathrm{mix}}n^2$ and $U_m$ the all-to-all 2-local random circuit of $m$ gates, $\mathbb E[\mathrm{Ad}_{U_m}A\,\mathrm{Ad}_{U_m}^{-1}]\preceq\frac{2\operatorname{Tr}A}{D}I_{\mathfrak g_n}$ for every positive semidefinite $A$ on $\mathfrak g_n$.
--
--   **Blocks** (p. 10): $m=C_{\mathrm{mix}}n^2$, $d=\binom n2$, $R$ blocks, $T=(m+d)R$; block $r$ (0-based) consists of a mixing segment of $m$ gates followed by active segment $r$ of exactly $d$ gates; $T_{\mathrm{act}}=dR$.
--
--   **Covariances and potential** (p. 13): $C_0=\frac1d\sum_e|P_e\rangle\langle P_e|$, $C_j=\mathrm{Ad}_{G_{<j}^\dagger}C_0\,\mathrm{Ad}_{G_{<j}}$, $\Phi(H)=\frac1\lambda\log\frac{\operatorname{Tr}e^{\lambda H}}{D}$ with $\lambda=\alpha n$, and $H^{\mathrm{raw}}_r=\sum_{j\in\text{segment }r}C_j$.
--
--   **Two-test selector** (Section 4.2, p. 13): initialize $H=S=0$. At the beginning of each active segment $r$ store $H^{\mathrm{start}}_r:=H$. For each gate $j$ of segment $r$: first test $b_j=\mathbf 1\{\Phi(H+C_j)\le\Phi(H^{\mathrm{start}}_r)+128/R\}$ (4.8), $H\leftarrow H+b_jC_j$ (4.9); if $b_j=0$ then $a_j=0$; otherwise $q_j=\langle X_j|(16(I+H)-S)^{-1}|X_j\rangle$ with the updated $H$, $a_j=\mathbf 1\{q_j\le1/2\}$ and $S\leftarrow S+a_j|X_j\rangle\langle X_j|$. Mixing gates have $b_j=a_j=0$. $N_b=\sum_jb_j$, $K=\sum_ja_j$, $S_T=\sum_ja_j|X_j\rangle\langle X_j|$.
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Section 4, p. 10; Section 4.2, p. 13; Lemma 4, p. 14

import Mathlib
import Definitions.hex_5b.hex_f1.Def_OneGateComplexity_Flow

open Matrix MeasureTheory

namespace OneGateComplexity

/-!
# Mixing property, block decomposition, covariances `C_j`, `Φ` and the two-test selector

arXiv:2609.17457v1, Section 4 (p. 10), Section 4.2 (p. 13), Lemma 4 (p. 14).

* `MixingBound C_mix`: the conclusion (4.10) of Lemma 4 for `m = C_mix n²` and every `n`: for every
  positive semidefinite `A` on `g_n`, `E[Ad_{U_m} A Ad_{U_m}^{−1}] ⪯ (2 Tr A / D) I_{g_n}`.
* Blocks: `m = C_mix n²`, `d = C(n,2)`, `R` blocks of `m + d` gates, `T = (m + d) R`; block `r`
  (0-based) is gates `r(m+d), …, r(m+d) + m − 1` (mixing segment) followed by the `d` gates
  `r(m+d) + m, …, (r+1)(m+d) − 1` (active segment `r`). `T_act = dR`.
* `C_0 = (1/d) Σ_e |P_e⟩⟨P_e|`, `C_j = Ad_{G_{<j}†} C_0 Ad_{G_{<j}}`, `Φ(H) = (1/λ) log(Tr e^{λH}/D)`,
  `λ = αn`; `H^raw_r = Σ_{j ∈ segment r} C_j`.
* Selector (Section 4.2): `H = S = 0`; at the beginning of each active segment `r` store
  `H^start_r := H`; for each active gate `j`: `b_j = 1` iff `Φ(H + C_j) ≤ Φ(H^start_r) + 128/R`
  (4.8), `H ← H + b_j C_j` (4.9); if `b_j = 0` then `a_j = 0`; otherwise
  `q_j = ⟨X_j|(16(I + H) − S)^{−1}|X_j⟩` (with the updated `H`), `a_j = 1` iff `q_j ≤ 1/2`, and
  `S ← S + a_j|X_j⟩⟨X_j|`. Mixing gates have `b_j = a_j = 0`.
-/

/-- Length `m = C_mix n²` of a mixing segment. -/
def mixLen (Cmix n : ℕ) : ℕ := Cmix * n ^ 2

/-- Length `d = C(n,2)` of an active segment (the number of pairs). -/
def actLen (n : ℕ) : ℕ := n.choose 2

/-- Length `m + d` of a block. -/
def blockLen (Cmix n : ℕ) : ℕ := mixLen Cmix n + actLen n

/-- Total number of gates `T = (m + d) R` of the block model with `R` blocks. -/
def blockT (Cmix n R : ℕ) : ℕ := blockLen Cmix n * R

/-- Number of active gates `T_act = d R`. -/
def Tact (n R : ℕ) : ℕ := actLen n * R

/-- Gate `j` (0-based) lies in an active segment. -/
def IsActive (Cmix n j : ℕ) : Prop := mixLen Cmix n ≤ j % blockLen Cmix n

/-- Gate `j` lies in active segment `r` (0-based). -/
def InSegment (Cmix n r j : ℕ) : Prop := IsActive Cmix n j ∧ j / blockLen Cmix n = r

/-- The conclusion (4.10) of Lemma 4 for the constant `C_mix`, for every `n`: with
`m = C_mix n²` and `U_m` the all-to-all 2-local random circuit of `m` gates, for every positive
semidefinite operator `A` on `g_n`, `E[Ad_{U_m} A Ad_{U_m}^{−1}] ⪯ (2 Tr A / D) I_{g_n}`. -/
def MixingBound (Cmix : ℕ) : Prop :=
  ∀ (n : ℕ) (A : GOp n), A.PosSemidef →
    loewnerLE
      (expectOp (circuitLaw n (mixLen Cmix n))
        (fun ω => adOp (circuitU ω) * A * adOp ((circuitU ω)ᴴ)))
      (((2 * A.trace) / (Ddim n : ℝ)) • (1 : GOp n))

/-- `C_0 = (1/d) Σ_e |P_e⟩⟨P_e|`. -/
noncomputable def C0 {n : ℕ} (pe : PairPauliChoice n) : GOp n :=
  (1 / (actLen n : ℝ)) • ∑ e : Pair n, rankOne (pairPauli pe e)

/-- `C_j = Ad_{G_{<j}†} C_0 Ad_{G_{<j}} = E[|X_j⟩⟨X_j| | F_{j−1}]`. -/
noncomputable def Cj {n T : ℕ} (pe : PairPauliChoice n) (ω : Fin T → Gate n) (j : ℕ) : GOp n :=
  adOp ((gPrefix ω j)ᴴ) * C0 pe * adOp (gPrefix ω j)

/-- `Φ(H) = (1/λ) log(Tr e^{λH} / D)`. -/
noncomputable def Phi {n : ℕ} (lam : ℝ) (H : GOp n) : ℝ :=
  (1 / lam) * Real.log ((NormedSpace.exp (lam • H)).trace / (Ddim n : ℝ))

/-- `H^raw_r = Σ_{j ∈ active segment r} C_j`. -/
noncomputable def Hraw {n : ℕ} (Cmix R : ℕ) (pe : PairPauliChoice n) (r : ℕ)
    (ω : Fin (blockT Cmix n R) → Gate n) : GOp n := by
  classical
  exact ∑ j : Fin (blockT Cmix n R), if InSegment Cmix n r j then Cj pe ω j else 0

/-- State of the selector: the running sums `H`, `S` and the stored `H^start` of the current
active segment. -/
structure SelState (n : ℕ) where
  H : GOp n
  S : GOp n
  Hstart : GOp n

/-- One step of the two-test selector at gate `j` (0-based), with `λ = αn`; returns
`(b_j, a_j, new state)`. -/
noncomputable def selStep {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) (j : Fin (blockT Cmix n R)) (st : SelState n) :
    Bool × Bool × SelState n := by
  classical
  exact
    if IsActive Cmix n j then
      let Hs := if j.val % blockLen Cmix n = mixLen Cmix n then st.H else st.Hstart
      let C := Cj pe ω j
      if Phi (α * n) (st.H + C) ≤ Phi (α * n) Hs + 128 / (R : ℝ) then
        let H' := st.H + C
        let x := coord (Xgate pe ω j)
        let q := x ⬝ᵥ (((16 : ℝ) • (1 + H') - st.S)⁻¹ *ᵥ x)
        if q ≤ 1 / 2 then (true, true, ⟨H', st.S + Matrix.vecMulVec x x, Hs⟩)
        else (true, false, ⟨H', st.S, Hs⟩)
      else (false, false, ⟨st.H, st.S, Hs⟩)
    else (false, false, st)

/-- The selector state after processing the first `k` gates (`H = S = 0` initially). -/
noncomputable def selRun {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) : ℕ → SelState n
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
    if h : k < blockT Cmix n R then (selStep Cmix R α pe ω ⟨k, h⟩ (selRun Cmix R α pe ω k)).2.2
    else selRun Cmix R α pe ω k

/-- `b_j`: gate `j` passes the first test (4.8). -/
noncomputable def bSel {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) (j : Fin (blockT Cmix n R)) : Bool :=
  (selStep Cmix R α pe ω j (selRun Cmix R α pe ω j)).1

/-- `a_j`: gate `j` passes both tests (is selected). -/
noncomputable def aSel {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) (j : Fin (blockT Cmix n R)) : Bool :=
  (selStep Cmix R α pe ω j (selRun Cmix R α pe ω j)).2.1

/-- `N_b = Σ_j b_j`, the number of gates passing the first test. -/
noncomputable def Nb {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) : ℕ :=
  selCount (bSel Cmix R α pe ω)

/-- `K = Tr S_T = Σ_j a_j`, the number of gates passing both tests. -/
noncomputable def Ksel {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) : ℕ :=
  selCount (aSel Cmix R α pe ω)

/-- The final frame operator `S_T = Σ_j a_j |X_j⟩⟨X_j|` of the selector. -/
noncomputable def ST {n : ℕ} (Cmix R : ℕ) (α : ℝ) (pe : PairPauliChoice n)
    (ω : Fin (blockT Cmix n R) → Gate n) : GOp n :=
  frameOp (aSel Cmix R α pe ω) (Xgate pe ω)

end OneGateComplexity


