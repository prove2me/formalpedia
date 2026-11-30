-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_CountingStatementReduction_fock_nondeg__91990b11a513
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:16.239794+00:00
-- url     : https://prove2.me/submissions/597e6491-7372-4b73-8afd-0d043e404e8f

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_9c.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_exponent_factorial_ne_zero_of
import Theorems.hex_59.hex_78.Thm_Formalism_MainNotions_G_GLWeightTheory_fockBilinear_apply
import Theorems.hex_dd.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_form_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {σ : Type} (F : MvPolynomial σ K) (h : ∀ G, fockBilinear K σ F G = 0) : F = 0 := by
  ext m
  have h1 := h (monomial m 1)
  rw [fockBilinear_apply, fock_form_symm, fock_form_monomial, one_mul] at h1
  have h2 : ((expFact m : ℕ) : K) ≠ 0 := by exact_mod_cast exponent_factorial_ne_zero_of m
  rw [coeff_zero]
  exact (mul_eq_zero.1 h1).resolve_right h2
end Formalism.MainNotions.G.CountingStatementReduction
