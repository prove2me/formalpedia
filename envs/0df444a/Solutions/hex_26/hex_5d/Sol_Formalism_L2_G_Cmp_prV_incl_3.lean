-- Prove2me | solution 3 for Formalism.L2.G.Cmp.prV_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:02.073434+00:00
-- url     : https://prove2.me/submissions/5bf84f7f-20cf-4298-a869-d4b4c223a17e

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
  | (try unfold w.adicCompletion; first | rfl | ring | abel | norm_num | simp_all | grind)
