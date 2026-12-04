-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolUT.val_dV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:02.450581+00:00
-- url     : https://prove2.me/submissions/d48c2c0b-ade7-45d0-9e6c-946a09b841e2

import Mathlib
import Definitions.hex_95.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Theorems.hex_b1.hex_40.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_val_int
import Theorems.hex_9b.hex_86.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_val_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolUT
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolUT
theorem _root_.solution (h : ¬ (differentIdeal ℤ (𝓞 F) ≤ v.asIdeal)) : Valued.v (dV v) = 1 := by
  obtain ⟨y, hy, hyv⟩ := Set.not_subset.1 h
  unfold dV
  split_ifs with hd
  · obtain ⟨-, hle, x, hx, hxe⟩ := hd.choose_spec
    have h1 := hle y hy
    rw [val_unit v y hyv] at h1
    rw [← hxe] at h1 ⊢
    exact le_antisymm (val_int v x) h1
  · exact map_one _
end Formalism.L2.SG.Pf.NcVal.VolUT
