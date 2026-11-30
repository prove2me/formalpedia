-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.jacquetStagesInv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:06.937105+00:00
-- url     : https://prove2.me/submissions/e9fa9547-70f8-4afe-8e69-70de43fcd254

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
variable {β γ : Fin n → ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin n) F) V)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (v : V) :
    jacquetStagesInv π h (Representation.Coinvariants.mk _ v) =
      Representation.Coinvariants.mk _ (Representation.Coinvariants.mk _ v) := rfl
end GroundTheory.Automorphic.Parabolic
