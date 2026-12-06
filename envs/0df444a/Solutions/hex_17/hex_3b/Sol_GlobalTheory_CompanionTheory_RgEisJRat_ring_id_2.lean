-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisJRat.ring_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:20.557119+00:00
-- url     : https://prove2.me/submissions/4b1d32f2-bdb7-4d0e-af8f-9e0052a507f4

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {E R : Type} [Field E] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisJRat
theorem _root_.solution (p q r s P Q R' S' e t T : R) (he : e * e = 1)
    (h1 : r * e * P + p * R' = 0) (h2 : r * e * Q + p * S' = 1)
    (h3 : s * e * P + q * R' = e) (h4 : s * e * Q + q * S' = 0) :
    (p * s - q * r) * P = p ∧ (p * s - q * r) * (Q * (-(e * T))) = q * T ∧
      (p * s - q * r) * (-(e * t) * R') = t * r ∧
      (p * s - q * r) * (-(e * t) * S' * (-(e * T))) = t * s * T := by
  have c1 : (p * s - q * r) * P = p := by
    linear_combination p * (e * h3 - (s * P - 1) * he) - q * (e * h1 - r * P * he)
  have c2 : (p * s - q * r) * Q = -(e * q) := by
    linear_combination p * (e * h4 - s * Q * he) - q * (e * h2 - r * Q * he)
  have c3 : (p * s - q * r) * R' = -(e * r) := by
    linear_combination s * h1 - r * h3
  have c4 : (p * s - q * r) * S' = s := by
    linear_combination s * h2 - r * h4
  refine ⟨c1, ?_, ?_, ?_⟩
  · linear_combination (-(e * T)) * c2 + (q * T) * he
  · linear_combination (-(e * t)) * c3 + (t * r) * he
  · linear_combination (e * e * t * T) * c4 + (t * s * T) * he
end GlobalTheory.CompanionTheory.RgEisJRat
