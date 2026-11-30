-- Prove2me | solution 1 for GlobalTheory.ValPts.points_generic_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:43.909709+00:00
-- url     : https://prove2.me/submissions/7235d491-aee4-4054-889a-754bff48bdc9

import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_08.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperGroupSchemePointsValuationRingMulEquiv
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ValPts
namespace GlobalTheory.ValPts
theorem _root_.solution : ∀ (U Ω : Type) [CommRing U] [IsDomain U] [ValuationRing U] [Field Ω] [Algebra U Ω] [IsFractionRing U Ω] (S : Scheme.{0}) (G : Over S) [GrpObj G], IsProper G.hom → ∀ u : Sp U ⟶ S, ∃ e : (Over.mk u ⟶ G) ≃* (Over.mk (spMap (algebraMap U Ω) ≫ u) ⟶ G), ∀ P, (e P).left = spMap (algebraMap U Ω) ≫ P.left := by
  intro U Ω _ _ _ _ _ _ S G _ hp u
  let V : Over.mk (spMap (algebraMap U Ω) ≫ u) ⟶ Over.mk u := Over.homMk (spMap (algebraMap U Ω)) rfl
  let φ : (Over.mk u ⟶ G) →* (Over.mk (spMap (algebraMap U Ω) ≫ u) ⟶ G) :=
    MonoidHom.mk' (V ≫ ·) fun x y => MonObj.comp_mul V x y
  have hv : ValuativeCriterion G.hom := by
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  have hb : Function.Bijective φ := by
    constructor
    · intro a b e
      have e' : spMap (algebraMap U Ω) ≫ a.left = spMap (algebraMap U Ω) ≫ b.left :=
        congrArg (fun q => q.left) e
      let Q : ValuativeCommSq G.hom :=
        { R := U, K := Ω, i₁ := spMap (algebraMap U Ω) ≫ a.left, i₂ := u,
          commSq := ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w a))⟩ }
      obtain ⟨W⟩ := hv Q
      have h1 := W.uniq ⟨a.left, rfl, Over.w a⟩
      have h2 := W.uniq ⟨b.left, e'.symm, Over.w b⟩
      exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l (h1.trans h2.symm))
    · intro y
      let Q : ValuativeCommSq G.hom :=
        { R := U, K := Ω, i₁ := y.left, i₂ := u, commSq := ⟨Over.w y⟩ }
      obtain ⟨W⟩ := hv Q
      exact ⟨Over.homMk W.default.l W.default.fac_right, Over.OverMorphism.ext W.default.fac_left⟩
  exact ⟨MulEquiv.ofBijective φ hb, fun P => rfl⟩
end GlobalTheory.ValPts
