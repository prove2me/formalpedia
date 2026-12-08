-- Prove2me | solution 3 for Formalism.L2.Fam.NPC.BaseC.baseC_Oc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:02:34.706609+00:00
-- url     : https://prove2.me/submissions/526229b5-acc5-4765-9b24-541d5a315034

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
import Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N Formalism.L2
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
variable {H what₂}
variable (M : MtFam0 H what₂) (Qw : what₂.places.Pl → Finset (HeightOneSpectrum (𝓞 H.E))) (hR : HeckeLift0 M Qw)
variable (X : CoefIn what₂)
theorem solution (hS : SplitK M Qw hR X) : (baseC M Qw hR X hS).Oc = OcC X := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold baseC; try unfold OcC; first | rfl | ring | abel | norm_num | simp_all | grind)
