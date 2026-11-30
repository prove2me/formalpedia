-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.hW_sim_hW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:47.900137+00:00
-- url     : https://prove2.me/submissions/a1e21be6-264d-46c2-a768-fbed25484e11

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_d2.hex_8f.Thm_Formalism_L2_Th1_E_TransW_Sim_mul_left
import Theorems.hex_25.hex_38.Thm_Formalism_L2_Th1_E_TransW_hW_sim
import Theorems.hex_9b.hex_86.Thm_Formalism_L2_Th1_E_TransW_eW_sim
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (t₀ a b : ℂ) (M : ℕ) (hM : 0 < M) (ha : (M : ℂ) * a ∈ L.lattice)
    (hb : (M : ℂ) * b ∈ L.lattice) (h0 : (M : ℂ) * t₀ ∈ L.lattice) (h0' : t₀ ∉ L.lattice)
    (hab : a - b ∈ L.lattice) : Sim (hW l L ι W t₀ a) (hW l L ι W t₀ b) := by
  have h1 := hW_sim l L ι W t₀ a M hM ha h0 h0'
  have h2 := hW_sim l L ι W t₀ b M hM hb h0 h0'
  have h3 := eW_sim l L ι W (a + t₀) (b + t₀) M hM
    (by rw [mul_add]; exact add_mem hb h0)
    (by rw [show a + t₀ - (b + t₀) = a - b by ring]; exact hab)
  exact h1.trans ((Sim.mul_left _ h3).trans h2.symm)
end Formalism.L2.Th1.E.TransW
