-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.export_bound_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:24:40.528457+00:00
-- url     : https://prove2.me/submissions/8bfc02a6-dcc1-44dd-9935-265d7556c8d9

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_47.hex_b5.Thm_Formalism_MainNotions_TwistedPlaces_point_bound
import Theorems.hex_59.hex_16.Thm_Formalism_MainNotions_TwistedPlaces_Nc_nonneg
import Theorems.hex_9f.hex_a2.Thm_Formalism_MainNotions_TwistedPlaces_gset_ne_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) {C : ℝ} (hL : Large L.sc.x L.sc.eps C) (hAdm : admitted L P C) :
    aux₃ L (2000 * (|C| + 1) ^ 3) := by
  classical
  intro hSha hsumm j hj
  obtain ⟨tb, hA⟩ := hAdm hSha
  have hC : 0 < C := lt_of_lt_of_le P.CLw_pos hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPar : ParametersPolynomiallyBounded L C P := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have habs : |C| = C := abs_of_pos hC
  rw [habs]
  have h1 := etaSum_le L tb C P hA (gset_ne_two L P) hsumm hj
  set S := (L.supp.filter (fun w => D.what₂.muAt w ≠ D.what₂.mu0)).image (fun w => D.what₂.places.resChar w) with hSdef
  have hSp : ∀ l ∈ S, l.Prime := by
    intro l hl
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hl
    exact D.what₂.places.resChar_prime w
  have h2 := point_bound L hC P hPar hL tb hA S hSp
  have hd0 : (0 : ℝ) ≤ L.dZ0 j := by positivity
  have hNc := Nc_nonneg L
  have hlx : 0 ≤ Real.log L.sc.x ^ 2 * L.Nc := by positivity
  have hK0 : 0 ≤ 2000 * (C + 1) ^ 3 := by positivity
  have h3 : 2000 * (C + 1) ^ 3 * (D.R.f * D.R.m * L.sc.b * large₂ L ^ 2) ≤
      2000 * (C + 1) ^ 3 * ((D.R.f : ℝ) * D.R.m * L.sc.b * (large₂ L) ^ 2 + (Real.log L.sc.x) ^ 2 * L.Nc) := by
    apply mul_le_mul_of_nonneg_left _ hK0; linarith
  calc etaSum L j ≤ (L.dZ0 j : ℝ) * (6 + UpperTheory.KStar.nuBudget D + Real.log (Formalism.MainNotions.N.hE D.host : ℝ) + Real.log (D.what₂.restRowsFiniteGroupCard : ℝ) +
        ∑ l ∈ S, Real.log l * lamG L tb C l) + (L.dZ0 j : ℝ) * ∑' l, vvTerm D l := h1
    _ ≤ (L.dZ0 j : ℝ) * (2000 * (C + 1) ^ 3 * ((D.R.f : ℝ) * D.R.m * L.sc.b * (large₂ L) ^ 2 +
        (Real.log L.sc.x) ^ 2 * L.Nc)) + (L.dZ0 j : ℝ) * ∑' l, vvTerm D l := by
        gcongr
        exact h2.trans h3
    _ = (L.dZ0 j : ℝ) * (2000 * (C + 1) ^ 3 * ((D.R.f : ℝ) * D.R.m * L.sc.b * (large₂ L) ^ 2 +
        (Real.log L.sc.x) ^ 2 * L.Nc) + ∑' l, vvTerm D l) := by ring
end Formalism.MainNotions.TwistedPlaces
