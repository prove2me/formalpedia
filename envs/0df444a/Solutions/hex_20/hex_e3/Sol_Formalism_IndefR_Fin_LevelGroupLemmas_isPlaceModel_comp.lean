-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.isPlaceModel_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:40.006482+00:00
-- url     : https://prove2.me/submissions/0c5fcdf4-658d-4e43-b52a-3077879b06e7

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) {e : AE D}
    {Λ : AddSubgroup (WO S T)} {c : ℂ} {f₀ : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Tm)
    (hth : ∀ Φ, IsSBHalf e Λ Φ → IsThetaFunO ψ S T (Tm Φ)) (p : GA D S × GA D T)
    (hfx : ∀ x : WO S T, (IsHalf e x ∨ IsHalf (cA D e) x) → actO S T p.1 p.2 x = x) (h0 : om p f₀ = f₀) :
    IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ c f₀ ((om p).comp Tm) where
  trans Φ hΦ x hx := by
    rw [LinearMap.comp_apply, hTm.trans Φ hΦ x hx, LinearMap.comp_apply]
    have := hW.om_heis p.1 p.2 x (Tm Φ) (hth Φ hΦ)
    rw [hfx x (Or.inl hx)] at this
    exact this
  modul Φ hΦ y hy := by
    rw [LinearMap.comp_apply, hTm.modul Φ hΦ y hy, LinearMap.comp_apply]
    have := hW.om_heis p.1 p.2 y (Tm Φ) (hth Φ hΦ)
    rw [hfx y (Or.inr hy)] at this
    exact this
  vac := by rw [LinearMap.comp_apply, hTm.vac, h0]
end Formalism.IndefR.Fin.LevelGroupLemmas
