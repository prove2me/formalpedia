-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.kronecker_apply_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:42:17.320024+00:00
-- url     : https://prove2.me/submissions/543da3c1-5989-4c5c-aa5e-2b9f5b4e54b4

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_03.hex_7c.Thm_GroundTheory_Global_Quadratic_eq_one_of_mem_inertia
import Theorems.hex_29.hex_d7.Thm_GroundTheory_Global_Quadratic_heckeCharacterOfChar_galChar
import Theorems.hex_ce.hex_4e.Thm_GroundTheory_Global_Quadratic_not_dvd_level_of_not_dvd_discr
import Theorems.hex_0e.hex_36.Thm_GroundTheory_Global_Quadratic_galChar_frob_eq_legendreSym
import Theorems.hex_54.hex_ef.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_uniformizer
import Theorems.hex_e4.hex_bc.Thm_GroundTheory_Global_DirichletHecke_valued_uniformizer
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply
import Theorems.hex_c5.hex_16.Thm_GroundTheory_Global_localComponent_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K) :
    kronecker K (prime v) = ((legendreSym (prime v) (discr K) : ℤ) : ℂ) := by
  have hN := not_dvd_level_of_not_dvd_discr K v hp h
  set w := placeAbove (L := K) v
  have hall : ∀ σ ∈ w.asIdeal.inertia Gal(K/ℚ), galChar K σ = 1 :=
    fun σ hσ ↦ by rw [eq_one_of_mem_inertia K v w hp h hσ, map_one]
  have hφ := IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(K/ℚ) w.asIdeal
  rw [← DirichletHecke.coe_heckeCharacter_uniformizer (kronecker K) hN,
    ← heckeCharacterOfChar_galChar, ← galChar_frob_eq_legendreSym K v w hp h hφ,
    ← localComponent_uniformizer (galChar K) v w hall (DirichletHecke.valued_uniformizer v) hφ,
    HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply]
end GroundTheory.Global.Quadratic
