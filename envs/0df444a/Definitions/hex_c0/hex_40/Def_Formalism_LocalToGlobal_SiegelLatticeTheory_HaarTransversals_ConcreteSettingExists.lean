-- Prove2me | Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:52:15.29573+00:00
-- url     : https://prove2.me/theorems/c0406ce5-34f3-4acc-8822-4377058e9a26
-- title:
--   Concrete Setting Exists
-- statement:
--   Definitions and structural lemmas for Concrete Setting Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ConcreteSettingExists.lean

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.dupNamespace false
namespace Formalism.L2.SG.ConcreteSettingExists
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting
def GapHyp (D : D7) : Prop :=
  1801 ≤ D.R.r ∧ ∀ (τ : D.what₂.Tau) (j : Fin D.R.m) (h : j.1 + 1 < D.R.m),
    16 * (D.R.r : ℚ) ^ 19 ≤ (D.hc τ).b ⟨j.1 + 1, h⟩ - (D.hc τ).b j
def ConcreteSettingExists (D : D7) : Prop :=
  GapHyp D → ∃ X : HidaSetting D, ∃ hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I,
    X.MeasTie hb ∧ Formalism.L2.SG.WuDecay.WuDecay X ∧ Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I)
end Formalism.L2.SG.ConcreteSettingExists


