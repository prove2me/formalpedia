-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Glob_globIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:41:04.967732+00:00
-- url     : https://prove2.me/submissions/c668bc10-5357-4449-af70-99f4421e54f1

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Theorems.hex_aa.hex_65.Thm_PI_MassDataKppVolLemmas_Glob_measure_eq_relIndex_mul
import Theorems.hex_d0.hex_0b.Thm_PI_MassDataKppVolLemmas_Glob_topGroup
import Theorems.hex_25.hex_28.Thm_PI_MassDataKppVolLemmas_Glob_coe_KppH
import Theorems.hex_16.hex_49.Thm_PI_MassDataKppVolLemmas_Glob_KppS_eq
import Theorems.hex_81.hex_0e.Thm_PI_MassDataKppVolLemmas_Glob_KppH_le
import Theorems.hex_eb.hex_b4.Thm_PI_MassDataKppVolLemmas_Glob_isOpen_KppH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) : GlobIdx X hb := by
  intro hi
  have : FiniteDimensional X.B.I.F X.B.I.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have := Glob_topGroup (F := X.B.I.F) (E := X.B.I.E) X.B.I.cm.sig X.B.I.J
  have : BorelSpace (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩
  have : X.measG.μGf.IsHaarMeasure := X.measG_norm.2.2.1
  have hK2 : levelUnitary X hb = (KppS X hb : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) := by
    rw [Glob_KppS_eq X hb hK, Glob_coe_KppH]
  rw [hK2]
  have hle : KppS X hb ≤ KfS X := by rw [Glob_KppS_eq X hb hK]; exact Glob_KppH_le X hb hK hL
  have ho : IsOpen (KppS X hb : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) := by
    rw [Glob_KppS_eq X hb hK]; exact Glob_isOpen_KppH X hb hK hL
  exact Glob_measure_eq_relIndex_mul X.measG.μGf (KfS X) (KppS X hb) hle ho hi
end PI.MassDataKppVolLemmas
