-- Prove2me | Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:19:47.672696+00:00
-- url     : https://prove2.me/theorems/fab36f55-ad38-5978-83c8-bfcec65fe851
-- title:
--   Tri Dens
-- statement:
--   Definitions and structural lemmas for Tri Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriDens.lean

import Definitions.hex_2a.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_VolUFactProdMulLe
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
abbrev UNgrp (N : ℕ) : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ := UJ (fun _ : Fin N => true)
abbrev TriCo (N : ℕ) : Type := (Fin N → ℝ) × ({ab : Fin N × Fin N // ab.1 < ab.2} → ℂ)
def upMat (t : TriCo N) : Matrix (Fin N) (Fin N) ℂ := fun a b =>
  if a = b then ((t.1 a : ℝ) : ℂ) else if h : a < b then t.2 ⟨(a, b), h⟩ else 0
def triCoOf (M : Matrix (Fin N) (Fin N) ℂ) : TriCo N :=
  (fun j => (M j j).re, fun ab => M ab.1.1 ab.1.2)
def triPos (N : ℕ) : Set (TriCo N) := {t | ∀ j, 0 < t.1 j}
abbrev UCo (N : ℕ) : Type := (Fin N → ℝ) × ({ab : Fin N × Fin N // ab.2 < ab.1} → ℂ)
def skMat (x : UCo N) : Matrix (Fin N) (Fin N) ℂ := fun a b =>
  if a = b then Complex.I * ((x.1 a : ℝ) : ℂ)
  else if h : b < a then x.2 ⟨(a, b), h⟩
  else if h' : a < b then -star (x.2 ⟨(b, a), h'⟩) else 0
def gmDens (N : ℕ) (Z : Fin N → Fin N → ℂ) : ENNReal :=
  ENNReal.ofReal (‖(Matrix.of Z).det‖ ^ (-(2 * (N : ℤ))))
def gmMeas (N : ℕ) : Measure (Fin N → Fin N → ℂ) := volume.withDensity (gmDens N)
def triDens (t : TriCo N) : ENNReal :=
  ENNReal.ofReal (∏ j : Fin N, t.1 j ^ (-(2 * ((j : ℕ) : ℤ) + 1)))
def triMeas (N : ℕ) : Measure (TriCo N) := (volume.restrict (triPos N)).withDensity triDens
def qrMap (kt : UNgrp N × TriCo N) : Fin N → Fin N → ℂ :=
  Matrix.of.symm (toM kt.1 * upMat kt.2)
def qrWt (t : TriCo N) : ℝ := ∏ j : Fin N, t.1 j ^ (2 * (N - (j : ℕ)) - 1)
def chartWR (p : UCo N × TriCo N) : Fin N → Fin N → ℂ :=
  Matrix.of.symm (NormedSpace.exp (skMat p.1) * (1 + upMat p.2))
end ReciprocityTheory.ChartRestriction.DS


