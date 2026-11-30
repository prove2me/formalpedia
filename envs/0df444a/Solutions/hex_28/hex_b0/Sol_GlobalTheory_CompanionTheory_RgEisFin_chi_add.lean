-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.chi_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:05.681145+00:00
-- url     : https://prove2.me/submissions/eb4b3467-b10d-449f-b7cd-128904ce21b1

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_add
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_sub
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_eq
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_eq_zero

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
    (a : FiniteAdeleRing (𝓞 k) k) {h : FiniteAdeleRing (𝓞 k) k} (hh : InM M h) :
    chi ω M (a + h) = chi ω M a := by
  by_cases hex : ∃ u ∈ finiteIntegralUnits k, InM M (a - (u : FiniteAdeleRing (𝓞 k) k))
  · obtain ⟨u, hu, hM⟩ := hex
    rw [chi_eq hL hu hM, chi_eq hL hu (a := a + h)]
    have := inM_add hM hh
    rwa [sub_add_eq_add_sub] at this
  · rw [chi_eq_zero hex, chi_eq_zero]
    rintro ⟨u, hu, hM⟩
    refine hex ⟨u, hu, ?_⟩
    have := inM_sub hM hh
    have e : a + h - (u : FiniteAdeleRing (𝓞 k) k) - h = a - u := by ring
    rwa [e] at this
end GlobalTheory.CompanionTheory.RgEisFin
