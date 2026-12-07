-- Prove2me | solution 2 for Formalism.L2.Fam.NPC.BaseC.baseC_Oc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:00.731102+00:00
-- url     : https://prove2.me/submissions/bc208aa3-3ade-4b2c-88f7-a52697d21f96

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
