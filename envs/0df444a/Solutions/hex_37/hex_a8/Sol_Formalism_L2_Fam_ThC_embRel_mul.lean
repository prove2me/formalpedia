-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.embRel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:28.625181+00:00
-- url     : https://prove2.me/submissions/2acc147a-6eaf-4407-a730-9fd6be7691f4

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} {g g' : GA D A} {h h' : GA D B} (a : EmbRel A B ι g h)
    (b : EmbRel A B ι g' h') : EmbRel A B ι (g * g') (h * h') := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc]
  · rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, b.2 x hx, a.2 x hx]
end Formalism.L2.Fam.ThC
