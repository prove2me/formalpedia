-- Prove2me | solution 1 for GlobalTheory.ZJ.OmTest.dvd_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:01.952529+00:00
-- url     : https://prove2.me/submissions/eae71db0-79b5-4919-9bbf-cbbb897e7a59

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_08.hex_79.Thm_GlobalTheory_ZJ_OmTest_exists_dvd_pow_mul
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_9b.hex_cd.Thm_GlobalTheory_DvrModel_isOpenImmersion_generic
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff
import Theorems.hex_27.hex_25.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff_specializes
import Theorems.hex_60.hex_e5.Thm_GlobalTheory_DvrModel_opensRange_generic
import Theorems.hex_5e.hex_1a.Thm_GlobalTheory_DvrModel_prime_res
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
namespace GlobalTheory.ZJ.OmTest
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {H : Scheme.{0}} {f : H ⟶ Spec (.of V)} [Flat f]
    {HK : Scheme.{0}} [IsIntegral HK] {j : HK ⟶ H} {fK : HK ⟶ Spec (.of K)}
    {Hs : Scheme.{0}} [IsIntegral Hs] {i : Hs ⟶ H} {fs : Hs ⟶ Spec (.of (IsLocalRing.ResidueField V))}
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K))))
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))))
    {U : H.Opens} (a b : Γ(H, U)) {x : H} (hx : x ∈ U) (hfx : f x = IsLocalRing.closedPoint V)
    (hb : i (genericPoint Hs) ∈ H.basicOpen b) (h : ∀ y : HK, j y ∈ U → gs j y U b ∣ gs j y U a) :
    gs (𝟙 H) x U b ∣ gs (𝟙 H) x U a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have := DvrModel.isOpenImmersion_generic hK
  have := DvrModel.isIntegral hK
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  have hWU : W ≤ U := hWU
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hp := DvrModel.prime_res hϖ hs hW hxW hfx
  have hξ := (DvrModel.notMem_basicOpen_iff_specializes hϖ hs x).1 ((DvrModel.notMem_basicOpen_iff f hϖ x).2 hfx)
  obtain ⟨n, hn⟩ := exists_dvd_pow_mul hW ((H.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      (f.appTop.hom ((Scheme.ΓSpecIso (.of V)).inv.hom ϖ))) ((H.presheaf.map (homOfLE hWU).op).hom a)
    ((H.presheaf.map (homOfLE hWU).op).hom b) fun z hz => by
    rw [Scheme.basicOpen_res] at hz
    obtain ⟨y, rfl⟩ := (DvrModel.opensRange_generic hϖ hK).ge hz.2
    rw [gs_res (𝟙 H) (j y) hWU hz.1, gs_res (𝟙 H) (j y) hWU hz.1]
    refine dvd_descend j y ?_
    rw [← gs_stalkMap j y U (hWU hz.1), ← gs_stalkMap j y U (hWU hz.1)]
    exact h y (hWU hz.1)
  obtain ⟨c, hc⟩ := hn
  have nd : ¬ (H.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      (f.appTop.hom ((Scheme.ΓSpecIso (.of V)).inv.hom ϖ)) ∣ (H.presheaf.map (homOfLE hWU).op).hom b := by
    rintro ⟨d, hd⟩
    have m : i (genericPoint Hs) ∈ H.basicOpen ((H.presheaf.map (homOfLE hWU).op).hom b) := by
      rw [Scheme.basicOpen_res]
      exact ⟨hξ.mem_open W.isOpen hxW, hb⟩
    rw [hd, Scheme.basicOpen_mul, Scheme.basicOpen_res] at m
    exact (DvrModel.notMem_basicOpen_iff_specializes hϖ hs _).2 specializes_rfl m.1.2
  obtain ⟨d, rfl⟩ := hp.pow_dvd_of_dvd_mul_left n nd ⟨_, hc.symm⟩
  rw [mul_left_comm] at hc
  have e := mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) hc
  rw [← gs_res (𝟙 H) x hWU hxW b, ← gs_res (𝟙 H) x hWU hxW a, e, gs_mul (𝟙 H) x W hxW]
  exact dvd_mul_right _ _
end GlobalTheory.ZJ.OmTest
