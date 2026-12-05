-- Prove2me | solution 1 for GlobalTheory.SplitLinear.norm_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:22.339101+00:00
-- url     : https://prove2.me/submissions/63f4abec-901f-4f56-8ef3-88040a7a85cf

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_SplitDetCharacter_algebraMap_norm
import Theorems.hex_bc.hex_ae.Thm_GlobalTheory_SplitLinear_conj_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
theorem solution (h2 : e * cA D e = 0) (hπ : GlobalTheory.SplitHecke.Chart e v π) {x : AE D} (hx : (1 - e) * x = 1 - e) :
    evalV D.host.F v (sndA D.host.F (Algebra.norm (AF D.host.F) x)) = π x := by
  obtain ⟨-, hz, halg, -⟩ := hπ
  have hc : π (cA D e) = 0 := (hz _).2 h2
  have hcx : π (cA D x) = 1 := by
    have h' := congrArg π (conj_off hx)
    simpa [map_mul, map_sub, map_one, hc] using h'
  rw [← halg, GlobalTheory.SplitDetCharacter.algebraMap_norm, map_mul, hcx, mul_one]
