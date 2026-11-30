-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.mapIso_mem_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:27:09.364226+00:00
-- url     : https://prove2.me/submissions/c3c81569-a4d8-4398-811d-f10fc3aa33ac

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable {n : ℕ}
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (c : F ≃+* F') {g : GL (Fin n) F} (hg : g ∈ unipotent F n) :
    mapIso c n g ∈ unipotent F' n := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change c ((g : Matrix (Fin n) (Fin n) F) i j) = 0
    rw [hg.1 hij, map_zero]
  · change c (g i i) = 1
    rw [hg.2 i, map_one]
end UpperTheory.ConvolutionTheory.L1
