-- Prove2me | Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:57:36.178666+00:00
-- url     : https://prove2.me/theorems/4c9abd5f-e295-575b-bbe6-2c30d2e68cd1
-- title:
--   Unitary Level Closure Subgroup
-- statement:
--   Definitions and structural lemmas for Unitary Level Closure Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/UnitaryLevelClosureSubgroup.lean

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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH MeasureTheory
def KHg {D : D7} (X : HidaSetting D) (u : D.what₂.Word) :
    Subgroup (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) :=
  (Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))).subgroupOf _
def unitaryLevelClosureSubgroup {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) :
    Subgroup (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) :=
  Subgroup.closure (Subtype.val ⁻¹' K2u X hb u)
def HaarRatio : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K K' : Subgroup G), K' ≤ K → IsOpen (K' : Set G) →
    IsCompact (K : Set G) → (μ K).toReal / (μ K').toReal = (K'.relIndex K : ℝ)
def IdxGroupStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    X.MeasTie hb → X.LevelSubgroupNormalized →
    ((unitaryLevelClosureSubgroup X hb u : Set (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) =
      Subtype.val ⁻¹' K2u X hb u) ∧ unitaryLevelClosureSubgroup X hb u ≤ KHg X u
def IdxTopStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    X.MeasTie hb → X.LevelSubgroupNormalized →
    IsTopologicalGroup (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) ∧
      BorelSpace (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) ∧
      IsOpen (unitaryLevelClosureSubgroup X hb u : Set (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) ∧
      IsCompact (KHg X u : Set (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)))
def IdxCountStep : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
    X.MeasTie hb → X.LevelSubgroupNormalized →
    ((unitaryLevelClosureSubgroup X hb u).relIndex (KHg X u) : ℝ) = ∏ p : TypX X, ((glkC D.R.k (gOf p) : ℝ) / (ukC D.R.k (gOf p) : ℝ))
end PIW.MassDataColumns


