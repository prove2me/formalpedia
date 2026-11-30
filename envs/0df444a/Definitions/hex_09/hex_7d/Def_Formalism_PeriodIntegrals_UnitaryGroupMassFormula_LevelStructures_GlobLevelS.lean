-- Prove2me | Definitions.hex_09.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobLevelS
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobLevelS
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:32.808049+00:00
-- url     : https://prove2.me/theorems/097d21b2-f6b1-5963-9045-e20609646e68
-- title:
--   Glob Level S
-- statement:
--   Definitions and structural lemmas for Glob Level S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/GlobLevelS.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
def muSv {D : D7} (X : HidaSetting D) (w : D.what₂.Word) (p : TypX X) : ℝ :=
  ((X.measW w).μSv p.1 (Subtype.val ⁻¹' Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) p.1)).toReal
def muSvpp {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (w : D.what₂.Word) (p : TypX X) : ℝ :=
  ((X.measW w).μSv p.1 (Subtype.val ⁻¹' compSet X.B.I.cm.sig X.B.I.J (K2u X hb w) p.1)).toReal
def muSf {D : D7} (X : HidaSetting D) (w : D.what₂.Word) : ℝ :=
  ((X.measW w).μSf (Subtype.val ⁻¹' (Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :
    Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))).toReal
def muNf {D : D7} (X : HidaSetting D) (w : D.what₂.Word) : ℝ :=
  ((X.measW w).μNf (Subtype.val ⁻¹' (Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :
    Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))).toReal
def muHf {D : D7} (X : HidaSetting D) (w : D.what₂.Word) : ℝ :=
  ((X.measW w).μHf (Subtype.val ⁻¹' (Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :
    Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))).toReal
def muHfpp {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (w : D.what₂.Word) : ℝ :=
  ((X.measW w).μHf (Subtype.val ⁻¹' K2u X hb w)).toReal
def TypedNe : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.MeasTie hb → X.LevelSubgroupNormalized →
    ∀ (w : D.what₂.Word) (p : TypX X), muSv X w p ≠ 0
def GlobLevelS : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.MeasTie hb → X.LevelSubgroupNormalized →
    ∀ w : D.what₂.Word, muSf X w = muNf X w * muHf X w
def RatioH : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.MeasTie hb → X.LevelSubgroupNormalized →
    ∀ w : D.what₂.Word,
      muHfpp X hb w * ∏ p : TypX X, muSv X w p = muHf X w * ∏ p : TypX X, muSvpp X hb w p
end MassDataLevelSSteps


