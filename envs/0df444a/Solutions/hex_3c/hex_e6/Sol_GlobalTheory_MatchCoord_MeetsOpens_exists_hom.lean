-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:08.494355+00:00
-- url     : https://prove2.me/submissions/3427a1b4-9072-4b2f-ad1b-ab19367712c4

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_MatchCoord_valF_add
import Theorems.hex_11.hex_77.Thm_P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
import Theorems.hex_19.hex_d6.Thm_P2M_GlobalTheory_MatchCoord_valF_zero__aeeddfd42bf7
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_8d.hex_b2.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext_of_open
import Theorems.hex_de.hex_ec.Thm_GlobalTheory_MatchCoord_comp_fromSpec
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] [X'.IsSeparated] (hx : MeetsOpens x) {K : Type} (U : K → X.Opens)
    (D : K → X'.Opens) (hU : ⨆ k, U k = ⊤) (hD : ∀ k, IsAffineOpen (D k))
    (hm : ∀ k j, ⊤ ≤ x j ⁻¹ᵁ U k → ⊤ ≤ x' j ⁻¹ᵁ D k)
    (h : ∀ k (φ : Γ(X', D k)), ∃ ρ : Γ(X, U k), ∀ j, ⊤ ≤ x j ⁻¹ᵁ U k → valF (x j) _ ρ = valF (x' j) _ φ) :
    ∃ β : X ⟶ X', ∀ j, x j ≫ β = x' j := by
  choose r hr using h
  have loc : ∀ k, ∃ m : (U k).toScheme ⟶ X', ∀ j (z : Sp F ⟶ (U k).toScheme), z ≫ (U k).ι = x j → z ≫ m = x' j :=
    fun k => by
    let ρ : Γ(X', D k) →+* Γ(X, U k) :=
      { toFun := r k
        map_one' := hx.fn_ext fun j hj => by rw [hr k _ j hj, valF_one' hj, valF_one' (hm k j hj)]
        map_mul' := fun a b => hx.fn_ext fun j hj => by
          rw [hr k _ j hj, valF_mul hj, valF_mul (hm k j hj), hr k _ j hj, hr k _ j hj]
        map_zero' := hx.fn_ext fun j hj => by rw [hr k _ j hj, valF_zero' hj, valF_zero' (hm k j hj)]
        map_add' := fun a b => hx.fn_ext fun j hj => by
          rw [hr k _ j hj, valF_add hj, valF_add (hm k j hj), hr k _ j hj, hr k _ j hj] }
    refine ⟨(U k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) ≫ (hD k).fromSpec, fun j z hz => ?_⟩
    have hz' : ⊤ ≤ (z ≫ (U k).ι) ⁻¹ᵁ U k := le_of_mem (z (pt F)).2
    have hj : ⊤ ≤ x j ⁻¹ᵁ U k := hz ▸ hz'
    exact comp_fromSpec (U k) (hD k) ρ z _ hz' (hm k j hj) fun φ => by rw [hz]; exact hr k φ j hj
  choose m hm using loc
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  have hc : ∀ k l, pullback.fst (𝒰.f k) (𝒰.f l) ≫ m k = pullback.snd (𝒰.f k) (𝒰.f l) ≫ m l := fun k l =>
    hx.hom_ext_of_open (pullback.fst (𝒰.f k) (𝒰.f l) ≫ 𝒰.f k) fun j y e => by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine (hm k j _ ((Category.assoc _ _ _).trans e)).trans (hm l j _ ?_).symm
      rw [pullback.condition] at e
      exact (Category.assoc _ _ _).trans e
  refine ⟨𝒰.glueMorphisms m hc, fun j => ?_⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hU.ge (Set.mem_univ (x j (pt F))))
  have hr : Set.range (x j) ⊆ Set.range (U k).ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact le_of_mem hk (Set.mem_univ a)
  have e := IsOpenImmersion.lift_fac (U k).ι (x j) hr
  have e2 : (U k).ι ≫ 𝒰.glueMorphisms m hc = m k := 𝒰.ι_glueMorphisms m hc k
  refine Eq.trans ?_ (hm k j _ e)
  rw [← e2, ← Category.assoc, e]
end MeetsOpens
end GlobalTheory.MatchCoord
