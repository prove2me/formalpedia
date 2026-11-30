-- Prove2me | Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:20.729054+00:00
-- url     : https://prove2.me/theorems/bb762139-0901-4e34-abde-f8f2e016442c
-- title:
--   Parabolic Residue Sum Zero
-- statement:
--   Definitions and structural lemmas for Parabolic Residue Sum Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZero.lean

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_T_exists_root_involution_parabolic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
namespace GlobalTheory.Chamber.ResM
variable {k : ℕ}
def flipOf (W : Finset (SV k)) : SV k → SV k :=
  if h : IsPar W then Classical.choose (GlobalTheory.T.exists_root_involution_parabolic W h) else id
def term (Q : Finset (SV k)) (c : Finset (SV k) → A0 k → ℂ) (b x : A0 k) (P : Finset (SV k)) (u : SV k) : ℂ :=
  ((√(Matrix.gram ℝ fun v : ↥(P \ Q) => rt P v).det : ℝ) : ℂ) * (∏ _v ∈ P \ Q, Complex.I)⁻¹ * c P x *
      ((⟪rt P u, b⟫_ℝ : ℂ)⁻¹ * ∏ v ∈ (P \ Q).erase u, (⟪x, rt P v⟫_ℝ : ℂ)⁻¹)
def wallFac (Q W : Finset (SV k)) (x : A0 k) : ℝ :=
  √(Matrix.gram ℝ fun v : ↥(W \ Q) => rt W v).det * ∏ v ∈ W \ Q, (⟪x, rt W v⟫_ℝ)⁻¹
end GlobalTheory.Chamber.ResM


