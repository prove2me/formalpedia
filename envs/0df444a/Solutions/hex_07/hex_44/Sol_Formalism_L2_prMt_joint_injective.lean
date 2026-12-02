-- Prove2me | solution 1 for Formalism.L2.prMt_joint_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:32.219662+00:00
-- url     : https://prove2.me/submissions/83341b5e-9190-4f9c-879a-11a9b8cefb05

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
import Theorems.hex_cf.hex_76.Thm_Formalism_L2_iV_injective
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_c9.hex_81.Thm_Formalism_L2_NCov_eq_zero_of_forall_mem_off
import Theorems.hex_20.hex_ae.Thm_Formalism_L2_castMt_castMtInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) {j : ℕ} {w : D.what₂.places.Pl}
    (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) (y : D.what₂.MtL (D.what₂.muTw w) j)
    (hy : ∀ i (h : i ∈ D.nd.locs j w), D.nd.prMt i (castMtInv D h y) = 0) : y = 0 := by
  classical
  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  obtain ⟨hS, hsplit, hint⟩ := gens_hypsTw T.B hstd h1 h2 (Or.inl hw)
  have hinj := IsFractionRing.injective (T.B.Oc j w) (FractionRing (T.B.Oc j w))
  refine iV_injective T.B j w ?_
  rw [map_zero]
  refine NCov.eq_zero_of_forall_mem_off hinj hS hsplit hint ((D.nd.locs j w).image (T.mx j w))
    (fun I hI => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := T.mx_all j w h1 h2 hw I hI
    exact Finset.mem_image_of_mem _ hi
  · intro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hI
    have e := T.Psi_pr j w i hi (castMtInv D hi y)
    rw [hy i hi, map_zero, zero_sub, castMt_castMtInv] at e
    exact neg_mem_iff.1 e
end Formalism.L2
