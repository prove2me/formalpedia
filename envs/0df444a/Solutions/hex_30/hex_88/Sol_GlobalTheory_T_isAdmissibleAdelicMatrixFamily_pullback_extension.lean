-- Prove2me | solution 1 for GlobalTheory.T.isAdmissibleAdelicMatrixFamily_pullback_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:26.330252+00:00
-- url     : https://prove2.me/submissions/9408d0dc-bf1c-4066-bdee-44a1daf23582

import Mathlib
import Definitions.hex_4e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtension
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
import Theorems.hex_df.hex_be.Thm_GlobalTheory_Nef_PullAd_adm_pullAd_and_deg_mul_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E], IsFF k F →
  ∀ ρ : Place k E → Place k F, IsRes ρ → ∀ (n : ℕ) (g : Place k F → Matrix (Fin n) (Fin n) F), admitted g → admitted (pullAd ρ g) ∧ deg (pullAd ρ g) = Module.finrank F E * deg g ∧ (∀ w : Fin n → F, w ≠ 0 → degLine (pullAd ρ g) (fun i => algebraMap F E (w i)) = Module.finrank F E * degLine g w) ∧ ∀ b : ℝ, LinesLE g b → LinesLE (pullAd ρ g) (b * Module.finrank F E) := by
  first | exact @GlobalTheory.Nef.PullAd.adm_pullAd_and_deg_mul_finrank | exact GlobalTheory.Nef.PullAd.adm_pullAd_and_deg_mul_finrank | (intros; apply GlobalTheory.Nef.PullAd.adm_pullAd_and_deg_mul_finrank <;> assumption)
end _root_.GlobalTheory.T
