-- Prove2me | solution 1 for GlobalTheory.TorLoc.phi_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:31.604313+00:00
-- url     : https://prove2.me/submissions/562b932e-d2ab-4f7b-a0e9-c5a5487c2564

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
import Theorems.hex_89.hex_7f.Thm_GlobalTheory_TorLoc_blkU_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorLoc
variable (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
variable {D}
namespace GlobalTheory.TorLoc
theorem _root_.solution (R : Type) [CommRing R] [Algebra ℚ R]
    (g : HeckeCharacterZeroLocus.locusSubgroup (locusSet D σ β y) (isGroupLocus σ β y) R) :
    (((phi σ β y R g).1 : (R ⊗[ℚ] D)ˣ) : R ⊗[ℚ] D) =
      coordA D R ((g : GL (Fin (Module.finrank ℚ D + 1)) R) : Matrix (Fin (Module.finrank ℚ D + 1)) (Fin (Module.finrank ℚ D + 1)) R) := by
  rw [← blkU_phi σ β y R g, blkU_val, coordA_blk]
end GlobalTheory.TorLoc
