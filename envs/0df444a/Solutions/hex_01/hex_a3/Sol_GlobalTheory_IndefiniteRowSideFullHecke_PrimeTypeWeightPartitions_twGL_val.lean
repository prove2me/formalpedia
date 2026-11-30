-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions.twGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:27.558559+00:00
-- url     : https://prove2.me/submissions/1217a309-6b44-4356-abd8-3a4cc069ed92

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {Γ O : Type} [Group Γ] [CommRing O] {n : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions
theorem _root_.solution (r : Γ →* GL (Fin n) O) (χ : Γ →* Oˣ) (g : Γ) :
    ((twGL r χ g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) =
      ((χ g : Oˣ) : O) • (r g : Matrix (Fin n) (Fin n) O) := by
  change Matrix.scalar (Fin n) ((χ g : Oˣ) : O) * (r g : Matrix (Fin n) (Fin n) O) = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
end GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions
