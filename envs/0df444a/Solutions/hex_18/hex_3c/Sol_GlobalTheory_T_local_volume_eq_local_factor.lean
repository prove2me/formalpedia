-- Prove2me | solution 1 for GlobalTheory.T.local_volume_eq_local_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:16:30.77069+00:00
-- url     : https://prove2.me/submissions/e9e8e63b-a56c-46e7-a1e0-6b0ce0807193

import Mathlib
import Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactor
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactorStatement
import Theorems.hex_97.hex_07.Thm_GlobalTheory_TamSU_locVol_selfDual_eq_locFactor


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), locVol (IsCMField.complexConj E).toAlgHom Gᵀ Λ v = locFactor E r v := by
  first | exact @GlobalTheory.TamSU.locVol_selfDual_eq_locFactor | exact GlobalTheory.TamSU.locVol_selfDual_eq_locFactor | (intros; apply GlobalTheory.TamSU.locVol_selfDual_eq_locFactor <;> assumption)
end _root_.GlobalTheory.T
