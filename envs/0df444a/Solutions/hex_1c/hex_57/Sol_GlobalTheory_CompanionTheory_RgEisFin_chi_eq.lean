-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:03.112039+00:00
-- url     : https://prove2.me/submissions/77fd5afe-caf3-4493-92fb-bedff09996f1

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_sub
import Theorems.hex_c1.hex_f5.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_dvd
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_CompanionTheory_RgEisFin_val_eq_of_inM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M)
    {a : FiniteAdeleRing (𝓞 k) k} {u : (FiniteAdeleRing (𝓞 k) k)ˣ}
    (hu : u ∈ finiteIntegralUnits k) (h : InM M (a - (u : FiniteAdeleRing (𝓞 k) k))) :
    chi ω M a = val ω u := by
  have hex : ∃ u ∈ finiteIntegralUnits k, InM M (a - (u : FiniteAdeleRing (𝓞 k) k)) := ⟨u, hu, h⟩
  rw [chi, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine val_eq_of_inM hL.cond h1 hu (inM_dvd hL.dvd ?_)
  have := inM_sub h h2
  rwa [sub_sub_sub_cancel_left] at this
end GlobalTheory.CompanionTheory.RgEisFin
