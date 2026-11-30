-- Prove2me | solution 1 for GlobalTheory.AbLaw.grSum_eq_zero_of_X_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:45.304513+00:00
-- url     : https://prove2.me/submissions/7208ba2e-00b9-40c4-94ca-afde96d23fce

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Theorems.hex_72.hex_69.Thm_GlobalTheory_AbLaw_restrict_eq_zero_of_X_pow_smul
import Theorems.hex_1a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_ext_of_cover
import Theorems.hex_e2.hex_4e.Thm_GlobalTheory_AbLaw_SecOn_ext_of_cover
import Theorems.hex_79.hex_92.Thm_GlobalTheory_GrSum_proj_grading
import Theorems.hex_0e.hex_70.Thm_GlobalTheory_proj_smul_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory
open GlobalTheory.AbLaw
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R)) {H : LB Y}
  {m : ℕ} (s : Fin (m + 1) → LB.Sec H) (M : LB Y)
namespace GlobalTheory.AbLaw
theorem _root_.solution (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
    (y : GrSum (operatorsCommute_mulSec f s M ⊤))
    (h : ∀ i, ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ^ k • y = 0) : y = 0 := by
  obtain ⟨T, hT⟩ := exists_sum_grProj (GrSum.grading _) y
  rw [← hT]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [GrSum.proj_grading, map_eq_zero_iff _ (GrSum.of_injective _ n)]
  refine SecOnR.ext_of_cover f (fun i => nonzeroLocus (s i)) (fun _ => le_top) hs.ge fun i => ?_
  obtain ⟨k, hk⟩ := h i
  rw [map_zero]
  refine restrict_eq_zero_of_X_pow_smul f s M i k n _ ?_
  have hX : (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ^ k ∈ polyGrading _ R (k : ℕ) :=
    mem_polyGrading_natCast.2 (MvPolynomial.isHomogeneous_X_pow i _)
  rw [← GrSum.proj_grading, ← proj_smul_of_mem (GrSum.grading _) hX, hk, map_zero]
end GlobalTheory.AbLaw
