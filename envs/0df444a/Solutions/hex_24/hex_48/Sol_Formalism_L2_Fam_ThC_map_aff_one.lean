-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.map_aff_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:07:00.384495+00:00
-- url     : https://prove2.me/submissions/454eda97-3b8f-43e2-aef7-eb10e43e25aa

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Theorems.hex_7c.hex_34.Thm_Formalism_L2_Fam_ThC_map_aff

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
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {E R S : Type} [CommRing E] [CommRing R] [CommRing S] (i : E →+* R) (f : R →+* S) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) E) (P : Matrix (Fin n) (Fin m) E) (Q : Matrix (Fin m) (Fin m) E) (h : M * P + Q = 1)
    (x : Matrix (Fin n) (Fin n) R) (hx : x.map f = 1) : (M.map i * x * P.map i + Q.map i).map f = 1 := by
  rw [map_aff, hx, Matrix.mul_one]
  have e : (M * P + Q).map (f.comp i) = 1 := by
    rw [h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← e, Matrix.map_add _ (map_add _), Matrix.map_mul]
end Formalism.L2.Fam.ThC
