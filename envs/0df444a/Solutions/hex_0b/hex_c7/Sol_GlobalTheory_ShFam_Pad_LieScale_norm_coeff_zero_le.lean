-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.LieScale.norm_coeff_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:09:43.276318+00:00
-- url     : https://prove2.me/submissions/354cec79-fb2e-4bd1-a04d-d812561f7887

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Theorems.hex_de.hex_7d.Thm_GlobalTheory_ShFam_Pad_LieScale_norm_aeval_le_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieScale
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
namespace GlobalTheory.ShFam.Pad.LieScale
theorem _root_.solution {z : C} (R : Polynomial ℤ) (hR : Polynomial.aeval z R = 0) (hz : ‖z‖ ≤ 1) :
    ‖((R.coeff 0 : ℤ) : C)‖ ≤ ‖z‖ := by
  have e := congrArg (Polynomial.aeval z) (Polynomial.divX_mul_X_add R)
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hR, algebraMap_int_eq, eq_intCast] at e
  have e2 : ((R.coeff 0 : ℤ) : C) = -(Polynomial.aeval z R.divX * z) := by linear_combination e
  rw [e2, norm_neg, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_aeval_le_one _ hz)
end GlobalTheory.ShFam.Pad.LieScale
