-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_coordEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:39.826147+00:00
-- url     : https://prove2.me/submissions/5b03a1d3-f4ea-4e9d-bd86-154b9578db09

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Theorems.hex_7e.hex_74.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_coordOf
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution : Continuous (coordEquiv (K := K) (ι := ι)).symm :=
  continuous_pi fun p => (continuous_apply p.2).comp (continuous_coordOf.comp (continuous_apply p.1))
end GroundTheory.Automorphic.FourierWhittaker
