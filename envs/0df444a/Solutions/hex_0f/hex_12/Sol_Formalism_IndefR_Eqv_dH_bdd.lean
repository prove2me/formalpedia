-- Prove2me | solution 1 for Formalism.IndefR.Eqv.dH_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:12:27.105093+00:00
-- url     : https://prove2.me/submissions/9733549f-a60a-4884-97cb-a47f9e54aa5b

import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
import Mathlib
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSym
import Definitions.hex_55.hex_44.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SobLeafP
import Definitions.hex_80.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SumMLSqLeSq
import Theorems.hex_9b.hex_65.Thm_Formalism_IndefR_Eqv_norm_dH_rat
import Theorems.hex_6a.hex_7b.Thm_Formalism_IndefR_PHeisFC_FD_sub_compact
import Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_PHeisFC_exU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψu : ∀ a, ‖ψ a‖ = 1) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    {L : (Fin k → ℝ) →+ WO S T} (hs : ∀ x, ContDiff ℝ ∞ (Gf ψ L f x)) {n : ℕ} (l : Fin n → Fin k)
    (hc : Continuous (dH ψ L l f)) : ∃ M, ∀ x, ‖dH ψ L l f x‖ ≤ M := by
  obtain ⟨K, hK, hFK⟩ := PHeisFC.FD_sub_compact T S
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨g, hg, -⟩ := PHeisFC.exU T S x
  obtain ⟨γ, hγ⟩ := g.2
  have hgx : (g : WO S T) + x = ratW T S γ + x := by rw [← hγ]; rfl
  rw [← norm_dH_rat hψu hf hs l γ x, ← hgx]
  exact hM _ (hFK hg)
end Formalism.IndefR.Eqv
