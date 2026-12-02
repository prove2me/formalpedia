-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.commute_tiePhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:32:24.301139+00:00
-- url     : https://prove2.me/submissions/24a23289-afe5-44e0-b0be-59cd80a0e602

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
import Theorems.hex_06.hex_a5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commute_E_F
import Theorems.hex_0f.hex_a1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commute_E_E
import Theorems.hex_7b.hex_77.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commute_F_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (w e w' e' : Fin r → σ) (h1 : ∀ c c', w c ≠ w' c') (h2 : ∀ c c', e c ≠ w' c')
    (h3 : ∀ c c', w c ≠ e' c') (h4 : ∀ c c', e c ≠ e' c') (o n z o' n' z' : ℕ) (x : MvPolynomial σ ℚ_[p]) :
    Formalism.GM.tiePhi w e o n z (Formalism.GM.tiePhi w' e' o' n' z' x) = Formalism.GM.tiePhi w' e' o' n' z' (Formalism.GM.tiePhi w e o n z x) := by
  have cEE := commute_E_E (p := p) w e w' e'
  have cFF := commute_F_F (p := p) w e w' e'
  have cEF := commute_E_F (p := p) w e w' e' h1 h2 h3 h4
  have cFE := (commute_E_F (p := p) w' e' w e (fun c c' => (h1 c' c).symm) (fun c c' => (h3 c' c).symm)
    (fun c c' => (h2 c' c).symm) (fun c c' => (h4 c' c).symm)).symm
  have cP : Commute (Formalism.GM.tiePhi (k := ℚ_[p]) w e o n z) (Formalism.GM.tiePhi (k := ℚ_[p]) w' e' o' n' z') := by
    unfold Formalism.GM.tiePhi
    refine Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun j' _ => ?_
    refine (Commute.smul_left ?_ _).smul_right _
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    exact ((cEE.pow_pow j j').mul_right (cEF.pow_pow j j')).mul_left ((cFE.pow_pow j j').mul_right (cFF.pow_pow j j'))
  exact LinearMap.congr_fun cP.eq x
end Formalism.MainNotions.G.SymmetricFormBlocks
