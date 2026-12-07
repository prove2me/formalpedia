-- Prove2me | solution 2 for GlobalTheory.RunIn.Check.l1At_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:38.68028+00:00
-- url     : https://prove2.me/submissions/e54789af-63e4-4b26-b3d6-0921825bc846

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {K : Type} [Field K] {ι : Type} (σ : K →+* ℂ)
theorem solution (P : MvPolynomial ι K) : 0 ≤ l1At σ P := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
