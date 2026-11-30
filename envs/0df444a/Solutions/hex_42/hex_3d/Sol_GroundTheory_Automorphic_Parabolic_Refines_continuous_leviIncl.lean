-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.Refines.continuous_leviIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:24:01.383401+00:00
-- url     : https://prove2.me/submissions/cfec8e4a-65d9-4c9e-8f11-9dea2763648d

import Mathlib
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures GLnLocal
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
namespace Refines
theorem _root_.solution (h : Refines β γ) : Continuous (h.leviIncl F) :=
  continuous_subtype_val.subtype_mk _
end Refines
end GroundTheory.Automorphic.Parabolic
