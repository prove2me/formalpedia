-- Prove2me | solution 1 for GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:36.641591+00:00
-- url     : https://prove2.me/submissions/9d11b841-6e48-454f-8cca-2d9fb942b353

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
import Theorems.hex_b9.hex_7a.Thm_GlobalTheory_MirAvg_Kill_zOf_mul_avg_eq_zero
import Theorems.hex_66.hex_df.Thm_GlobalTheory_MirAvg_mirSet_one
import Theorems.hex_8a.hex_64.Thm_GlobalTheory_MirAvg_mirSet_mul
import Theorems.hex_3d.hex_64.Thm_GlobalTheory_MirAvg_mirSet_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg
open Classical
namespace GlobalTheory.MirAvg
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (r : ℕ) (ψ : Gn g r → ℂ), IsIrr ψ →
    ∀ (θ : (ZMod g)ˣ →* ℂˣ) (a : Fin r → ZMod g)
    (b : Bool), tr (mirEl θ a b) ψ = 0 → zOf ψ * mirEl θ a b = 0 := by
  intro g _ r ψ hψ θ a b htr
  let χ : Gn g r →* ℂ := (Units.coeHom ℂ).comp (θ.comp Matrix.GeneralLinearGroup.det)
  have hm : mirEl θ a b = Kill.avg (mirSet a b) χ := rfl
  rw [hm] at htr ⊢
  exact Kill.zOf_mul_avg_eq_zero ψ hψ (mirSet a b) χ (mirSet_one a b) (mirSet_mul a b) (mirSet_inv a b) htr
end GlobalTheory.MirAvg
