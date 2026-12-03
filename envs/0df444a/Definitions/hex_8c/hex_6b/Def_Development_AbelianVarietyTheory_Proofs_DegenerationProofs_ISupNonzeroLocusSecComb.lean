-- Prove2me | Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:45:21.010602+00:00
-- url     : https://prove2.me/theorems/8c6bd692-adcf-5d5a-a20d-cd9c0bde0602
-- title:
--   ISup Nonzero Locus Sec Comb
-- statement:
--   Definitions and structural lemmas for ISup Nonzero Locus Sec Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ISupNonzeroLocusSecComb.lean

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
def chartPullOne {X Y Y' : Scheme.{0}} (L : LB X) (a : Y ⟶ X) (k : Y' ⟶ Y) (a' : Y' ⟶ X) (e : a' = k ≫ a) :
    ChartPull (L.pull a') (LB.LinComb L (fun _ : Fin 1 => a) (fun _ => 1)) k :=
  have le : ∀ j : PUnit → L.ι, LB.wchart L (fun _ : PUnit => a') j ≤
      k ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => a) (fun _ => j PUnit.unit) := fun j y hy => Set.mem_iInter.2 fun _ => by
    have : a' y ∈ L.U (j PUnit.unit) := Set.mem_iInter.1 hy PUnit.unit
    rw [e] at this; exact this
  { idx := fun j _ => j PUnit.unit
    le := le
    g := fun y j j' hj hj' => by
      refine (gm_linComb L _ _ (𝟙 Y') y j j' hj hj').trans (Eq.trans ?_
        (gm_linComb L (fun _ : Fin 1 => a) (fun _ => 1) k y _ _ (le j hj) (le j' hj')).symm)
      rw [Fintype.prod_unique, Fintype.prod_unique, Category.id_comp, e] }
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
  [Algebra.FiniteType o S.R] [IsFractionRing S.R Ω]
end GlobalTheory.ZH.PreSec
end


