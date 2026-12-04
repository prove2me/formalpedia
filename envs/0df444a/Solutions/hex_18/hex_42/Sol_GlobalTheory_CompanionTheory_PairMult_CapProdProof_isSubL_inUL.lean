-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.CapProdProof.isSubL_inUL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:36.704987+00:00
-- url     : https://prove2.me/submissions/72989ab0-d19f-42eb-b182-5777a64b9ec8

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CapProdProof
open Formalism.REAL (GlRel qdet)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PairMult.CapProdProof
theorem _root_.solution (lev : Fin n → ℕ) : IsSubL lev (inUL lev) := by
  refine ⟨fun l h => h, fun s t i j k h1 h2 h3 hi hj => ?_⟩
  show lev k.1.1 < lev k.1.2
  have a : lev i.1.1 < lev i.1.2 := hi
  have b : lev j.1.1 < lev j.1.2 := hj
  rw [h2, h3]
  rw [h1] at a
  exact a.trans b
end GlobalTheory.CompanionTheory.PairMult.CapProdProof
