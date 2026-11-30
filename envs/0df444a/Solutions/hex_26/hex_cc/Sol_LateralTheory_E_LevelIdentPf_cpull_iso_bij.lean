-- Prove2me | solution 1 for LateralTheory.E.LevelIdentPf.cpull_iso_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:59.612137+00:00
-- url     : https://prove2.me/submissions/0e8f99ab-5d94-466f-9943-962b6bdd1bf1

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_df.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
import Theorems.hex_90.hex_26.Thm_LateralTheory_E_LevelIdentPf_cpull_comp
import Theorems.hex_64.hex_b4.Thm_LateralTheory_E_LevelIdentPf_cpull_id
import Theorems.hex_8b.hex_f9.Thm_LateralTheory_E_LevelIdentPf_cpull_homotopy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelIdentPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LevelIdentPf
theorem _root_.solution {K L : Cx R} (e : HomotopyEquiv K L) (I : Cx R) (n : ℤ) :
    Function.Bijective (cpull e.hom I n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨cpull e.inv I n, fun x => ?_, fun x => ?_⟩
  · rw [← cpull_comp, cpull_homotopy e.homotopyInvHomId, cpull_id]
  · rw [← cpull_comp, cpull_homotopy e.homotopyHomInvId, cpull_id]
end LateralTheory.E.LevelIdentPf
