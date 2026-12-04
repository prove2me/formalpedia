-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.resInjVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:51.219099+00:00
-- url     : https://prove2.me/submissions/c88ed465-294d-4f8e-9bab-3bb2edc77b93

import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_d3.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfVec
import Theorems.hex_6e.hex_4e.Thm_Formalism_IndefR_AutomorphicEvaluation_eqCont_of_mem
import Theorems.hex_c3.hex_86.Thm_Formalism_IndefR_AutomorphicEvaluation_eq_zero_of_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.SchurOrthogonalityAlt
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ}
variable (θ)
open Classical
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) (hS : SobOrbitDense M) :
    ResInjVec M (Mult θ M J χ) := by
  intro T hT v hv h0
  exact eq_zero_of_vec hS (eqCont_of_mem hT) v hv h0
end Formalism.IndefR.AutomorphicEvaluation
