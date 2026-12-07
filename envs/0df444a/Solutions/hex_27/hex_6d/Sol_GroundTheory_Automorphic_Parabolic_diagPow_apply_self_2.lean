-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.diagPow_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:29.843994+00:00
-- url     : https://prove2.me/submissions/1b60146d-5d48-451b-b083-fec76f1d89df

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
theorem solution (μ : Fin n → ℤ) (i : Fin n) :
    ((Cartan.diagPow F n μ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i =
      (GLnLocal.uniformizer F : F) ^ μ i := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
