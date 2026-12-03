-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.exists_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:51:20.124515+00:00
-- url     : https://prove2.me/submissions/73299ebc-85c2-4cb5-8266-87591738562e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_a2.hex_56.Thm_GlobalTheory_Algebraise_gs_scal
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.FormalGeneric
theorem _root_.solution (U : Unif I D A G) {k : ℕ} (hk : 1 ≤ k) (s : U.SecK k) :
    ∃ (c : R) (σ : H0 U.LG.L k), c ≠ 0 ∧ ∀ (Z : Scheme.{0}) (q : Z ⟶ pullback G.hom (jK R)) (z : Z) (j : U.LG.L.ι),
      pullback.fst G.hom (jK R) (q z) ∈ U.LG.L.U j → vl σ (q ≫ pullback.fst G.hom (jK R)) z (fun _ => j) =
        cst ((q ≫ pullback.snd G.hom (jK R)) ≫ jK R) z c * vK s q z j := by
  obtain ⟨F, ⟨c, hc, σ, f, h₁, -, -⟩, -⟩ := (U.expand k hk).1 s
  refine ⟨c, σ, hc, fun Z q z j hj => ?_⟩
  obtain ⟨J, hJ, eJ⟩ := exists_good U.LG.L U.LG.isLB z (K := Fin 1) (fun _ => q ≫ pullback.fst G.hom (jK R))
    (fun _ => j) (fun _ _ _ => rfl) (fun _ => hj)
  have e := ExpInt.secScal_sval h₁ q z hJ
  rw [sval_of σ _ z J (fun _ => j) (fun _ => by rw [Category.comp_id]; exact eJ 0),
    sval_of s q z J (fun _ => j) (fun _ => eJ 0), ExpInt.gs_scal, ← Category.assoc] at e
  exact e
end GlobalTheory.FormalGeneric
