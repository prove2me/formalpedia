-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:57:31.705725+00:00
-- url     : https://prove2.me/submissions/d123e355-3ca2-4f30-bdfe-0648fb194477

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_ca.hex_16.Thm_Formalism_MainNotions_G_CountingStatementReduction_isoProjSet_exists_abs
import Theorems.hex_a3.hex_5b.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_top
import Theorems.hex_27.hex_b7.Thm_Formalism_MainNotions_G_CountingStatementReduction_iso_indep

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r)
    (hRep : IsGLRep (subOps K Lt S φ)) (T : Set (Fin n → ℤ)) : ∃ e, IsIsoProjSet (subOps K Lt S φ) T e :=
  isoProjSet_exists_abs _ (subOps_top D Lt S φ hRep) (iso_indep D Lt S φ hRep) T
end Formalism.MainNotions.G.CountingStatementReduction
