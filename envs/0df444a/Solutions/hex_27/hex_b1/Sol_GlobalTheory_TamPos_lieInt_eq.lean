-- Prove2me | solution 1 for GlobalTheory.TamPos.lieInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:34:37.593701+00:00
-- url     : https://prove2.me/submissions/cb5f1f9e-7d68-4f5f-af92-4c6bc23c6e6c

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Theorems.hex_dd.hex_c1.Thm_GlobalTheory_TamPos_skew_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.TamPos
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) :
    lieInt (IsCMField.complexConj E).toAlgHom Gᵀ Λ = lieLat G Λ := by
  ext X
  change (X.trace = 0 ∧ _ ∧ _) ↔ (X.trace = 0 ∧ _ ∧ _)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [skew_iff, ← transpose_eq_zero (M := Xᵀ * G + G * X.map cc)]
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, add_comm]
  rfl
end GlobalTheory.TamPos
