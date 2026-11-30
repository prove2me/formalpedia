-- Prove2me | Definitions.hex_73.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviHaarMeasureExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviHaarMeasureExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:57:34.042152+00:00
-- url     : https://prove2.me/theorems/739b7377-47c4-502b-bd7d-344ece5fa6f4
-- title:
--   Levi Haar Measure Exists
-- statement:
--   Definitions and structural lemmas for Levi Haar Measure Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviHaarMeasureExists.lean

import Definitions.hex_d2.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulInvLevAMem
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.LP
open MeasureTheory Topology Set
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {X : CData} {n₀ : ℕ} {A : ℝ} {J : ℕ}
structure UnipotentMeasureProperties {J : ℕ} (D : BaseDatum X.I J) (c : Composition J) (μN : Measure X.I.GA) : Prop where
  sfin : SigmaFinite μN
  ne : μN ≠ 0
  supp : μN (D.toWittFrame.uniA c : Set X.I.GA)ᶜ = 0
  cpt : ∀ s : Set X.I.GA, IsCompact s → μN s ≠ ⊤
  inv : ∀ n ∈ D.toWittFrame.uniA c, μN.map (fun x => n * x) = μN
def ModL : Prop :=
  ∀ (X : CData) (n₀ : ℕ) (A : ℝ) (J : ℕ), PI.IwaMeasEx.Sk.Hyp X n₀ A J → ∀ (c : Composition J) (D : BaseDatum X.I J),
    ∀ μN : Measure X.I.GA, UnipotentMeasureProperties D c μN → ∀ m ∈ D.toWittFrame.leviA c,
      μN.map (fun x => m * x * m⁻¹) = PI.IwaMeasEx.Sk.wgt D c m • μN
end PI.IwaMeasEx.LP
end


