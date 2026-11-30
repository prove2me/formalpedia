-- Prove2me | Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:01:31.721986+00:00
-- url     : https://prove2.me/theorems/0c8a3744-ab91-588f-8272-95019a3c0e5a
-- title:
--   Cols Dim Step Of
-- statement:
--   Definitions and structural lemmas for Cols Dim Step Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ColsDimStepOf.lean

import Definitions.hex_87.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
def NeatKuStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter),
    Formalism.L2.SG.ColsDim.StabTriv (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)
def ClassFinStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter),
    Finite (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK))
def ClassCountStep' : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    AdBridgeGF X.B.I → X.MeasTie hb → X.LevelSubgroupNormalized →
    Formalism.L2.SG.ColsDim.StabTriv (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK) →
    Finite (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)) →
    (Nat.card (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)) : ℝ) =
      covol (X.measW u).μH /
        ((X.muH u Set.univ).toReal * ((X.measW u).μHf (Subtype.val ⁻¹' K2u X hb u)).toReal)
end PIW.MassDataColumns


