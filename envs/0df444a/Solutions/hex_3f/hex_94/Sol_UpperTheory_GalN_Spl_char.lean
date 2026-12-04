-- Prove2me | solution 1 for UpperTheory.GalN.Spl.char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:32:02.539686+00:00
-- url     : https://prove2.me/submissions/293bb624-1e1f-439e-9942-524ef3eec151

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_15.hex_e0.Thm_UpperTheory_Lit_Car_inePol_char_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace Spl
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} {c : G H.E N.Om → ℂ} {t : ℕ} {y : A.LP w} (h : Spl N A c t y)
    (k : A.LP w) (hk : A.lpDim k = 1) (hu : A.unr k) : Spl N A c t (A.lpChar y k) := by
  obtain ⟨a, b, e, d, m, p⟩ := h
  exact ⟨A.lpChar a k, A.lpChar b k, by rw [e, (hLP w a b k k 0 hk hk).1], by rw [A.lpDim_char _ _ hk, d],
    (A.monomial_char_iff _ _ hk).2 m, fun σ hσ => by rw [inePol_char_unr hLP _ _ hk hu σ hσ, p σ hσ]⟩
end Spl
end UpperTheory.GalN
