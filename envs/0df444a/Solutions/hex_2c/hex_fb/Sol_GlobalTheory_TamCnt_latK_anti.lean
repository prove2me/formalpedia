-- Prove2me | solution 1 for GlobalTheory.TamCnt.latK_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:27:16.494804+00:00
-- url     : https://prove2.me/submissions/a0a097bf-5c62-4fe2-aacb-233eda19c920

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_TamCnt_genLat_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.TamCnt
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin M → E)) (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    latK Λ v (k + 1) ≤ latK Λ v k := by
  refine genLat_mono (Af F) (intAf F) ?_
  refine Submodule.smul_mono_left (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ k)))
end GlobalTheory.TamCnt
