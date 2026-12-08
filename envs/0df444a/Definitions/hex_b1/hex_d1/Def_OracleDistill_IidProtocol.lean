-- Prove2me | Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
-- name    : OracleDistill_IidProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:40.146759+00:00
-- url     : https://prove2.me/theorems/b1d16f9c-40ce-5306-83eb-53a1d4d32784
-- title:
--   The two-stage protocol of Lemma 19: L = ⌈L₀⌉, threshold ηL/2, sequential recovery, condition (C35)
-- statement:
--   L₀ = (16(3 − 2p_t)/(1 − 2p_t)²)(1/η) ln(12m/ϵ), L = ⌈L₀⌉; the distilled oracle of the protocol of Lemma 19 (stage 1 on all n + m qubits, stage 2 with w* = ηL/2 and the sequential recovery); condition (C35) in the extended reals.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 19, Eqs. (C34)-(C35), p. 55

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

/-!
# Oracle Distillation — the two-stage protocol for i.i.d. depolarizing noise (Lemma 19, Eq. (C34))

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1, Lemma 19, Eqs. (C34)-(C35)
(PDF 55). The number of query blocks is `L = ⌈L₀⌉`,
`L₀ = (16(3 - 2p_t)/(1 - 2p_t)²)(1/η) ln(12m/ϵ)`, `p_t = 2p/3`; the aggregator threshold is
`w* = ηL/2`; the recovery is the sequential recovery; stage 1 encodes all `n + m` qubits.
-/

noncomputable section

namespace OracleDistill

/-- `L₀ = (16(3 - 2p_t)/(1 - 2p_t)²)(1/η) ln(12m/ϵ)` with `p_t = 2p/3` (Eq. (C34), PDF 55). -/
def L0iid (p η : ℝ) (m : ℕ) (ϵ : ℝ) : ℝ :=
  16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 * (1 / η) * Real.log (12 * m / ϵ)

/-- The number of query blocks `L = ⌈L₀⌉` (Eq. (C34)). -/
def Liid (p η : ℝ) (m : ℕ) (ϵ : ℝ) : ℕ := Nat.ceil (L0iid p η m ϵ)

/-- The distilled oracle of the two-stage protocol of Lemma 19 (PDF 55) with seed `Θ_s`, sequential
recovery in the admissible order `ord`, `L = ⌈L₀⌉` query blocks set from `p`, `η`, `m`, `ϵ`, and
aggregator threshold `w* = ηL/2`, applied to the raw oracle `Λ`; it makes `T_OD = 2L` queries. -/
def iidDistilled {n m : ℕ} (Θs : Bits n → ℂ) (ord : List (Bits n)) (p ϵ : ℝ)
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  twoStageIid Θs (Liid p (matchedPower Θs) m ϵ)
    (matchedPower Θs * (Liid p (matchedPower Θs) m ϵ : ℝ) / 2)
    (seqRec Θs ord (Liid p (matchedPower Θs) m ϵ)) Λ

/-- Condition (C35) (PDF 55):
`min{2b(n) + E₀, D(α_seq‖p_eff)} > (1/n) log₂(48 n (L₀ + 1)/ϵ)`, in `(-∞, +∞]`. -/
def Cond35 {n : ℕ} (Θs : Bits n → ℂ) (r rseq m : ℕ) (α αseq p ϵ : ℝ) : Prop :=
  ((Real.logb 2 (48 * n * (L0iid p (matchedPower Θs) m ϵ + 1) / ϵ) / n : ℝ) : EReal) <
    min (2 * bDecay Θs r rseq + E0 (peffOf p) α αseq) (klB αseq (peffOf p))

end OracleDistill


