-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chart_overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:36.39639+00:00
-- url     : https://prove2.me/submissions/e2c3cddc-385e-45e4-8d06-5bd567325bae

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_mk
import Theorems.hex_c9.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {c d : κ} (hc : x c ≠ 0) (hd : x d ≠ 0)
    (p : Spec (.of (Away (grading o x) (coord (o := o) (x := x) d))))
    (s : Away (grading o x) (coord (o := o) (x := x) d))
    (hs : chartVal (coord d) (unit_coord hd) s = x c / x d) (hp : s ∉ p.asIdeal) :
    ∃ p', Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos p' =
      Proj.awayι (grading o x) (coord d) (coord_mem d) one_pos p := by
  have h1 := Proj.awayι_preimage_basicOpen (grading o x) (coord_mem (o := o) (x := x) d) one_pos
    (coord_mem c) one_pos
  have h2 : s = Away.isLocalizationElem (coord_mem (o := o) (x := x) d) (coord_mem c) := by
    refine chartVal_injective (unit_coord hd) (coord_mem d) ?_
    have h3 := chartVal_mk (unit_coord (o := o) hd) (coord_mem d) 1 (coord c ^ 1)
      (by simpa using coord_mem c)
    have e1 : ev (coord (o := o) (x := x) d) ^ 1 = x d := by rw [ev_coord, pow_one]
    have e2 : ev (coord (o := o) (x := x) c ^ 1) = x c := by rw [pow_one, ev_coord]
    rw [e1, e2] at h3
    rw [hs, div_eq_iff hd]
    exact h3.symm
  have h4 : p ∈ PrimeSpectrum.basicOpen
      (Away.isLocalizationElem (coord_mem (o := o) (x := x) d) (coord_mem c)) := by
    rw [← h2]
    exact hp
  rw [← h1] at h4
  have h5 : Proj.awayι (grading o x) (coord d) (coord_mem d) one_pos p ∈
      Proj.basicOpen (grading o x) (coord c) := h4
  rw [← Proj.opensRange_awayι (grading o x) _ (coord_mem c) one_pos] at h5
  exact h5
end GlobalTheory.CompanionTheory.Ar.ClSch
