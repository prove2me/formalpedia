-- Prove2me | solution 2 for Formalism.L2.G.Cmp.prV_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:08:20.115917+00:00
-- url     : https://prove2.me/submissions/86138e10-6148-4751-8272-cabc4a821677

import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (w : HeightOneSpectrum (𝓞 F)) :
    (prV (E := E) w).comp (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) = inclE (F := F) (w.adicCompletion F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
