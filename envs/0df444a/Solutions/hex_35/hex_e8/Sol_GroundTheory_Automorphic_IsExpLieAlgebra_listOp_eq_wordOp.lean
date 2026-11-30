-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_eq_wordOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:45.574834+00:00
-- url     : https://prove2.me/submissions/b9b57438-ad2f-4660-b231-1997dd56e37c

import Mathlib
import Definitions.hex_18.hex_fd.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_Parametrix
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Theorems.hex_8d.hex_41.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_cons
import Theorems.hex_3d.hex_fe.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordOp_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (L : List 𝔤) (v : E) :
    h.listOp π L v = h.wordOp π (fun i : Fin L.length => L[i]) v := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    rw [listOp_cons, ih]
    show _ = h.wordOp π (k := L.length + 1) (fun i : Fin (L.length + 1) => (X :: L)[i]) v
    rw [wordOp_succ]
    rfl
end GroundTheory.Automorphic.IsExpLieAlgebra
