-- Prove2me | solution 3 for Formalism.MainNotions.Pf14.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:36:20.487144+00:00
-- url     : https://prove2.me/submissions/94ecb108-5f88-415d-8439-c1d6f2735679

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_6b.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ColSpanMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable (W Qq : Type) [CommRing W] [IsDomain W] [Field Qq] [Algebra W Qq]
variable {W Qq}
theorem solution {k : ℕ} (y : Fin k → W) (i : Fin k) : incl W Qq k y i = algebraMap W Qq (y i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold incl; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
