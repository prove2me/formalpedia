-- Prove2me | solution 1 for PositivityTheory.ThKCT.weil_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:58.626168+00:00
-- url     : https://prove2.me/submissions/bb29e126-8a46-412e-9d08-a365bae16654

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKCT
theorem _root_.solution (hW : WeilConv) {M : Model σ X W} {χX χW om r s r' s'} (hp : IsPair B M χX χW om r s r' s')
    (hr : d + 2 * min r s < 2 * n ∨ min r s = 0) {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin d)) :
    ∃ (C : ℝ) (k : ℕ), ∀ h, ∫⁻ g in M.dom, ‖theta om Φ g h‖ₑ ∂M.μ ≤ ENNReal.ofReal (C * (ht h : ℝ) ^ k) := by
  obtain ⟨h1, C, k, h2⟩ := (hW F E σ B n d X W M χX χW om r s r' s' hp hr).1 Φ hΦ
  refine ⟨C, k, fun h => ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm (h1 h)]
  exact ENNReal.ofReal_le_ofReal (h2 h)
end PositivityTheory.ThKCT
