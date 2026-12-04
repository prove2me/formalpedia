-- Prove2me | solution 1 for GlobalTheory.HeisCoord.dot_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:17:22.475879+00:00
-- url     : https://prove2.me/submissions/6ba05100-6719-4249-a106-bec91adb712c

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_BesselChar_mulVec_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
namespace GlobalTheory.HeisCoord
theorem _root_.solution {R : Type} [CommRing R] (σ : R →+* R) {n m : ℕ} (P : Matrix (Fin n) (Fin m) R) (y : Fin m → R)
    (v : Fin n → R) : (fun i => σ ((P *ᵥ y) i)) ⬝ᵥ v = (fun i => σ (y i)) ⬝ᵥ (Formalism.UG.cT σ P *ᵥ v) := by
  rw [← BesselChar.mulVec_map, Formalism.UG.cT, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
end GlobalTheory.HeisCoord
