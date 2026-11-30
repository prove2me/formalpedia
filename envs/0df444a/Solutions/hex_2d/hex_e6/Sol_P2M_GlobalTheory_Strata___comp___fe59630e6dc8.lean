-- Prove2me | solution 1 for P2M_GlobalTheory_Strata___comp___fe59630e6dc8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:14.251465+00:00
-- url     : https://prove2.me/submissions/8f7fbca5-5057-4a27-80bc-51acf17a8403

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Theorems.hex_dc.hex_3a.Thm_GlobalTheory_Strata_incl_inj_congr
import Theorems.hex_93.hex_74.Thm_GlobalTheory_Strata_face_face

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
variable [LinearOrder ι]
namespace GlobalTheory.Strata
theorem _root_.solution {s : ℕ} {i j : Fin (s + 2)} (hij : i ≤ j) :
    δ I (s + 1) j.succ ≫ δ I s i = δ I (s + 1) i.castSucc ≫ δ I s j :=
  Ystr_hom_ext I fun S => by
    simp only [inj_δ_assoc, Category.assoc, inj_δ, incl_comp_assoc]
    exact incl_inj_congr I (face_face S hij) _ _
end GlobalTheory.Strata
