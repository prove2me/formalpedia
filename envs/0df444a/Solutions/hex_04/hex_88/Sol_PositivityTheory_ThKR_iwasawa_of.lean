-- Prove2me | solution 1 for PositivityTheory.ThKR.iwasawa_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:07.689737+00:00
-- url     : https://prove2.me/submissions/e0d13bab-9534-4524-83a6-2b470889f1a5

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Theorems.hex_cf.hex_c4.Thm_PositivityTheory_ThKR_exists_isTorus
import Theorems.hex_d7.hex_32.Thm_PositivityTheory_ThKR_exists_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {K : Subgroup (GAd σ J)}
    (hPK : ∀ g, ∃ p ∈ minPar σ J X, ∃ k ∈ K, g = p * k) :
    ∀ g, ∃ p ∈ minParOne σ J X, ∃ t a, (∀ i, 0 < t i) ∧ IsTorusElt σ J X Y t a ∧ ∃ k ∈ K, g = p * a * k := by
  obtain ⟨a, ha⟩ := exists_isTorus h hJ hW
  obtain ⟨τ, -, -, -, -, hτP⟩ := exists_tau h hJ hW ha
  intro g
  obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
  let P : minParSub X h hJ hW := ⟨p, hp⟩
  exact ⟨p * (a (τ P))⁻¹, hτP P, fun i => Real.exp (τ P i), a (τ P), fun i => Real.exp_pos _, ha.tor _, k, hk,
    by rw [inv_mul_cancel_right]⟩
end PositivityTheory.ThKR
