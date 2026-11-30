-- Prove2me | Definitions.hex_5f.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelCongruenceOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelCongruenceOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:08:54.382145+00:00
-- url     : https://prove2.me/theorems/5f182221-c3e9-550f-816f-6b0abbceff10
-- title:
--   Conjugate Level Congruence Of
-- statement:
--   Definitions and structural lemmas for Conjugate Level Congruence Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/ConjugateLevelCongruenceOf.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_aa.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uLeKfHolds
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
open scoped TensorProduct
def GlueHA : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (t : ∀ p : TypX X, HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J),
    ∃ h : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J,
      (∀ p : TypX X, haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) h = t p) ∧
      ∀ v, v ∉ typSet X.B.I.F (D.host.g 0) (D.host.g 1) →
        haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F v) h = 1
def TensInj : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (x y : Af X.B.I.F ⊗[X.B.I.F] X.B.I.E),
    (∀ v : HeightOneSpectrum (𝓞 X.B.I.F), tensMap (E := X.B.I.E) (evalV X.B.I.F v) x =
      tensMap (E := X.B.I.E) (evalV X.B.I.F v) y) → x = y
def LevelCongruenceLocal : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.LevelSubgroupNormalized → ∀ κ : X.B.I.Gf,
    κ ∈ X.B.I.Kset → (∀ p : TypX X, ∃ κ' ∈ X.K2,
      haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) (finHA X hb κ) =
        haMap X.B.I.cm.sig X.B.I.J (evalV X.B.I.F p.1) (finHA X hb κ')) → κ ∈ X.K2
end MassDataLevelSSteps


