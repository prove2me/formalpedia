-- Prove2me | solution 1 for GlobalTheory.ConjTwist.stable_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:12:47.495936+00:00
-- url     : https://prove2.me/submissions/8815db14-8551-41c3-8b3d-a38be6d35378

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
import Theorems.hex_2a.hex_cb.Thm_GlobalTheory_ConjTwist_mem_K_iff
import Theorems.hex_bd.hex_2d.Thm_GlobalTheory_ConjTwist_map_star_star
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_ConjTwist_map_star_mem
import Theorems.hex_e1.hex_30.Thm_GlobalTheory_ConjTwist_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.ConjTwist
theorem _root_.solution (x : ℤ) (S : Submodule ℂ H) :
    IsKStableOn (allPos k) (fun g => g.det ^ x • σ (g.map star)) S ↔ IsKStableOn (allPos k) σ S := by
  constructor
  · intro h g hg v hv
    have hg' := map_star_mem ((mem_K_iff g).1 hg)
    have h1 : (g.map star).det ^ x • σ ((g.map star).map star) v ∈ S :=
      h _ ((mem_K_iff _).2 hg') v hv
    rw [map_star_star] at h1
    exact (S.smul_mem_iff (zpow_ne_zero x (det_ne_zero hg'))).1 h1
  · intro h g hg v hv
    exact S.smul_mem _ (h _ ((mem_K_iff _).2 (map_star_mem ((mem_K_iff g).1 hg))) v hv)
end GlobalTheory.ConjTwist
