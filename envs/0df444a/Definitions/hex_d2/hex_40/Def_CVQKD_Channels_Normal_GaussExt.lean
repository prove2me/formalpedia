-- Prove2me | Definitions.hex_d2.hex_40.Def_CVQKD_Channels_Normal_GaussExt
-- name    : CVQKD_Channels_Normal_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:58.021485+00:00
-- url     : https://prove2.me/theorems/d240eb07-2ceb-50fb-b60c-b57b520b163e
-- title:
--   CVQKD Gaussian definitions for Channels / Normal (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.Normal` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Channels_Normal` with the additional declarations required specifically by the Gaussian-modulation proof. Schrödinger channels on the actual complex trace class. Complete positivity means positivity of the explicitly assembled entrywise action at every finite ancillary size. No isometry, dilation, infinite amplification or source identity is a field. Trace-norm continuity on Hermitian inputs is derived from positivity and trace preservation. This is the Schrödinger convention: the corresponding Heisenberg adjoint is normal; normality is not continuity in operator norm on Schrödinger trace-class inputs. Specifically, it provides `rankOne_operator_norm_le` (1 declaration in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.Normal` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/Normal.lean#L102-L107

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Schrödinger channels on the actual complex trace class. Complete positivity
means positivity of the explicitly assembled entrywise action at every finite
ancillary size. No isometry, dilation, infinite amplification or source identity
is a field. Trace-norm continuity on Hermitian inputs is derived from positivity
and trace preservation. This is the Schrödinger convention: the corresponding
Heisenberg adjoint is normal; normality is not continuity in operator norm on
Schrödinger trace-class inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

namespace SchrodingerCPTP
variable (N : SchrodingerCPTP H G)

/-- An auxiliary ambient-operator bound, used only to construct the infinite
source action. The security distance remains the Hermitian trace norm. -/
theorem rankOne_operator_norm_le (x : H) : ‖(N.map (rankOneTC x x)).val‖ ≤ ‖x‖ ^ 2 := by
  have h := (N.hermitian_positive (rankOneHermitian_positive x)).operator_norm_le
  rw [N.hermitian_trace, rankOneHermitian_trace] at h
  exact h

end SchrodingerCPTP
end CVQKD.Channels


