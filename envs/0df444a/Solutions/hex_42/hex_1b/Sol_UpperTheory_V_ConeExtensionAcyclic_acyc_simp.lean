-- Prove2me | solution 1 for UpperTheory.V.ConeExtensionAcyclic.acyc_simp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:30:55.19539+00:00
-- url     : https://prove2.me/submissions/52c911bc-1843-4067-8ac7-e422e53fd174

import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_e6.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveConvex
import Definitions.hex_33.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ExistsVert
import Definitions.hex_f1.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_ConeFinite
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_DualConvex
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Theorems.hex_59.hex_e4.Thm_UpperTheory_V_ConeExtensionAcyclic_cone_finite
import Theorems.hex_10.hex_be.Thm_UpperTheory_V_ConeExtensionAcyclic_dual_convex
import Theorems.hex_9c.hex_84.Thm_UpperTheory_V_ConeExtensionAcyclic_exists_vert
import Theorems.hex_6d.hex_79.Thm_UpperTheory_V_ConeExtensionAcyclic_nerve_convex
import Theorems.hex_9a.hex_0d.Thm_UpperTheory_V_ConeExtensionAcyclic_nerve_faceClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set UpperTheory.V.ConeExtensionAcyclic
namespace UpperTheory.V.ConeExtensionAcyclic
theorem _root_.solution : ∀ {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : Y → E →L[ℝ] ℝ} {T : Set E}, Good q T → FaceClosed (simp q T) ∧ simp q T 0 = univ ∧ Acyc (simp q T) := by
  intro E Y _ _ _ q T hG
  refine ⟨UpperTheory.V.ConeExtensionAcyclic.nerve_faceClosed _ _, ?_, ?_⟩
  · ext t
    simp only [UpperTheory.V.ConeExtensionAcyclic.simp, UpperTheory.V.ConeExtensionAcyclic.nerve, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := hG.pos
    exact ⟨x, hx, fun j => j.elim0⟩
  · exact UpperTheory.V.ConeExtensionAcyclic.nerve_convex _ _ (UpperTheory.V.ConeExtensionAcyclic.dual_convex q T).1 hG.pos
      (fun v => ((UpperTheory.V.ConeExtensionAcyclic.dual_convex q T).2 _).1)
      (fun v => ((UpperTheory.V.ConeExtensionAcyclic.dual_convex q T).2 _).2)
      (UpperTheory.V.ConeExtensionAcyclic.cone_finite hG) (UpperTheory.V.ConeExtensionAcyclic.exists_vert hG)
end UpperTheory.V.ConeExtensionAcyclic
