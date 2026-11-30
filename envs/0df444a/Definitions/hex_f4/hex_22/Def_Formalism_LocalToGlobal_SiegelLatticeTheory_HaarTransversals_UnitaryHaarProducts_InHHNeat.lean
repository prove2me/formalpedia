-- Prove2me | Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:21:20.108992+00:00
-- url     : https://prove2.me/theorems/f422761b-b84b-427e-9801-d31cde3aa9f1
-- title:
--   In HHNeat
-- statement:
--   Definitions and structural lemmas for In HHNeat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHNeat.lean

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def NeatKu (hK : X.LevelSubgroupCharacter) : Prop := Formalism.L2.SG.ColsDim.StabTriv (iotaF X u) (Ku X u hK)
def GamFinKu (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ (h : Hfin X u) (γ : Gam X u), h⁻¹ * iotaF X u γ * h ∈ Ku X u hK → IsOfFinOrder γ
def GamUnipKu (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ (h : Hfin X u) (γ : Gam X u), h⁻¹ * iotaF X u γ * h ∈ Ku X u hK → IsOfFinOrder γ → γ = 1
end Formalism.L2.SG.PoincareInHH.Cut


