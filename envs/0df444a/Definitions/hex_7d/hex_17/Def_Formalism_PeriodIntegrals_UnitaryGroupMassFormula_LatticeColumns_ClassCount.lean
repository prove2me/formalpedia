-- Prove2me | Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:13:53.961229+00:00
-- url     : https://prove2.me/theorems/7d1775f1-adff-54cc-b145-ae4b555a9fdc
-- title:
--   Class Count
-- statement:
--   Definitions and structural lemmas for Class Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/ClassCount.lean

import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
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
open MeasureTheory
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
abbrev GamHA {D : D7} (X : HidaSetting D) (u : D.what₂.Word) :
    Subgroup ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) :=
  (HFinIn (Af X.B.I.F) X.B.I.cm.sig X.B.I.J : Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)).subgroupOf
    (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))
abbrev ClsHA {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) : Type :=
  DoubleCoset.Quotient (G := ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))
    (GamHA X u : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))
    (unitaryLevelClosureSubgroup X hb u : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))
def ClassBijStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    AdBridgeGF X.B.I → X.LevelSubgroupNormalized →
    Nat.card (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)) = Nat.card (ClsHA X hb u)
def HAStabTrivStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    AdBridgeGF X.B.I → X.LevelSubgroupNormalized →
    Formalism.L2.SG.ColsDim.StabTriv (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK) →
    ∀ x : ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)),
      GamHA X u ⊓ (unitaryLevelClosureSubgroup X hb u).map (MulAut.conj x).toMonoidHom = ⊥
def UnfoldGenStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word),
    X.MeasTie hb →
    ∀ U : Subgroup ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)),
      IsOpen (U : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) →
      IsCompact (U : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) →
      MassFinite (GamHA X u) U →
      covol (X.measW u).μH = (X.muH u Set.univ).toReal * ((X.measW u).μHf (U : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))).toReal * massCl (GamHA X u) U ∧
        (X.muH u Set.univ).toReal * ((X.measW u).μHf (U : Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))).toReal ≠ 0
end PIW.MassDataColumns


