-- Prove2me | Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:56:14.539048+00:00
-- url     : https://prove2.me/theorems/9beb7194-81f4-4cc7-b87a-b5472583fe61
-- title:
--   Mass Data Kpp Vol Of
-- statement:
--   Definitions and structural lemmas for Mass Data Kpp Vol Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/MassDataKppVolOf.lean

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
namespace PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
abbrev lamS : Set (Fin X.B.I.n → X.B.I.E) := (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))
abbrev KfS : Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := Kf X.B.I.cm.sig X.B.I.J (lamS X)
def KppS : Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := Subgroup.closure (levelUnitary X hb)
def gIdx : ℕ := (KppS X hb).relIndex (KfS X)
def KvS (p : TypX X) : Subgroup (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) :=
  Subgroup.closure (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1)
def KppvS (p : TypX X) : Subgroup (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) :=
  Subgroup.closure (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)
def lIdx (p : TypX X) : ℕ := (KppvS X hb p).relIndex (KvS X p)
def GlobIdx : Prop :=
  gIdx X hb ≠ 0 → X.measG.μGf (KfS X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) =
    (gIdx X hb : ℝ≥0∞) * X.measG.μGf (levelUnitary X hb)
def LocIdx : Prop :=
  ∀ p : TypX X, lIdx X hb p ≠ 0 → X.measG.μGv p.1 (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1) =
    (lIdx X hb p : ℝ≥0∞) * X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)
def LocPos : Prop :=
  ∀ p : TypX X, 0 < X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1) ∧
    X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1) < ⊤ ∧ lIdx X hb p ≠ 0
def IdxProd : Prop := gIdx X hb = ∏ p : TypX X, lIdx X hb p
def GlobIdxAll : Prop := ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.MeasTie hb →
  X.LevelSubgroupNormalized → GlobIdx X hb
def LocIdxAll : Prop := ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.MeasTie hb →
  X.LevelSubgroupNormalized → LocIdx X hb
def LocPosAll : Prop := ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.MeasTie hb →
  X.LevelSubgroupNormalized → LocPos X hb
def IdxProdAll : Prop := ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I), X.LevelSubgroupCharacter → X.MeasTie hb →
  X.LevelSubgroupNormalized → IdxProd X hb
end PI.MassDataKppVolLemmas


