-- Prove2me | solution 1 for GlobalTheory.CompHt.FormalChar.exists_tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:45.747535+00:00
-- url     : https://prove2.me/submissions/02fcb719-1892-42a5-a42a-9035228d8ecf

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_GmPoints_unitOf_bijective
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_KernelNoTorsion_torsion_hom_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_58.hex_85.Thm_GlobalTheory_torsionCharacter_ext_and_exists_of_integral_points
import Theorems.hex_27.hex_cc.Thm_P2M_GlobalTheory_KernelNoTorsion_torsionLift___104fe53c2c33
import Theorems.hex_87.hex_67.Thm_P2M_GlobalTheory_KernelNoTorsion_torsion__pow_0f791edbd64c
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.FormalChar
open GlobalTheory.KernelNoTorsion GlobalTheory.TorsionCharacter GlobalTheory.TangentPow GlobalTheory.GmPoints
variable {p : ℕ} {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.CompHt.FormalChar
theorem _root_.solution [IsAlgClosed C] [CharZero C] (hv : v.Integers O) (hp : p ≠ 0)
    (G : Over (Sp O)) [GrpObj G] [IsCommMonObj G]
    (hG : ∀ N, 1 ≤ N → IsFinite (torsion G N).hom ∧ Flat (torsion G N).hom) (κ : (specO O O ⟶ G) →* Cˣ) :
    ∃ χ : Tv G p, ∀ (n : ℕ) (w : specO O O ⟶ torsion G (p ^ n)),
      algebraMap O C (unitOf (w ≫ χ.χ n) : O) = (κ (w ≫ torsion.ι G (p ^ n)) : C) := by
  have h1 : ∀ n, 1 ≤ p ^ n := fun n => Nat.pos_of_ne_zero (pow_ne_zero n hp)
  have H := fun n : ℕ => torsionCharacter_ext_and_exists_of_integral_points C v O hv G
    (p ^ n) (h1 n) (hG _ (h1 n)).1 (hG _ (h1 n)).2
  choose g hg hgκ using fun n => (H n).2 κ fun x y _ _ => map_mul κ x y
  refine ⟨⟨g, hg, fun m T x y hxy => ?_⟩, hgκ⟩
  have hι : torsion.ι G (p ^ m) ^ (p ^ (m + 1)) = 1 := by
    rw [pow_succ, pow_mul, torsionι_pow, one_pow]
  have hy : y = x ≫ torsionLift _ hι :=
    torsion_hom_ext (by rw [Category.assoc, torsionLift_ι, hxy])
  have : g m = torsionLift _ hι ≫ g (m + 1) := (H m).1 _ _ fun w =>
    unitOf_bijective.1 (Units.ext (hv.hom_inj (by
      rw [← Category.assoc, hgκ, hgκ, Category.assoc, torsionLift_ι])))
  rw [hy, this, Category.assoc]
end GlobalTheory.CompHt.FormalChar
