-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso___restrict_8dd721a53c6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:50.519443+00:00
-- url     : https://prove2.me/submissions/87e74c56-d57c-4c4f-8799-3be1b07b5d3e

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph
import Theorems.hex_6a.hex_bc.Thm_GroundTheory_Arith_SchemeCoh_ChowGraph_isIso_g_restrict_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution : IsIso (π s n U c hc ∣_ W U) := by
  have h1 := isIso_g_restrict_comp s n U c hc
  rw [π, morphismRestrict_comp, ← SchemeImage.imageRestrictLift_fac, Category.assoc]
  exact IsIso.comp_isIso' (SchemeImage.isIso_imageRestrictLift _ _) h1
end GroundTheory.Arith.SchemeCoh.ChowGraph
