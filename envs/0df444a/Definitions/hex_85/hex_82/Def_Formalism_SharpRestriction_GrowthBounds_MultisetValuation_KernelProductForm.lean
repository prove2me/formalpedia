-- Prove2me | Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:16:45.587915+00:00
-- url     : https://prove2.me/theorems/858262fd-18a1-5d5a-91e5-e5a82a33d9c4
-- title:
--   Kernel Product Form
-- statement:
--   Definitions and structural lemmas for Kernel Product Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelProductForm.lean

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section IntRL
variable {ι K : Type} [Field K] {R : Subring K}
end IntRL
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
def KernelProductForm (D : Formalism.BasicNotions.D7) : Prop :=
  admitted D X Y → ∀ j < X.mm, ∀ (La : X.Lt j) (La' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 →
    ∀ (φ : Y.Frm j La La'), ∃ U1 : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc, IntR Y.Oc (inParamK p Y.Kc U1) ∧
      Y.ThA j La La' φ = (∏ v, en_F X Y j v) * U1
variable {X Y}
end Formalism.MainNotions.FormalGroupSystem.Pf


