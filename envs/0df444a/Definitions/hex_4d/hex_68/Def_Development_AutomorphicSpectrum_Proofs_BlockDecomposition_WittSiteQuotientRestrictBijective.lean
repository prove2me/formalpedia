-- Prove2me | Definitions.hex_4d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittSiteQuotientRestrictBijective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittSiteQuotientRestrictBijective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:42.492726+00:00
-- url     : https://prove2.me/theorems/4d689dce-f9d6-5707-83dc-fe825b6c1e5c
-- title:
--   Witt Site Quotient Restrict Bijective
-- statement:
--   Definitions and structural lemmas for Witt Site Quotient Restrict Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittSiteQuotientRestrictBijective.lean

import Mathlib
import Definitions.hex_5c.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ResVq
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_68.hex_37.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_top
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG CrystallineSemistableComparison.Pb.SubquotientResolution
noncomputable section
namespace GlobalTheory.CompanionTheory.ZariskiStratumQuotient
open GlobalTheory.CompanionTheory.DisoHm
section Main
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (ρ : O →+* k)
abbrev mkW (l : ℕ) [Fact l.Prime] (k : Type) [Field k] (m : ℕ) : WittVector l k →+* Wc.Wm l k m :=
  Ideal.Quotient.mk (Ideal.span {(l : WittVector l k) ^ m})
theorem span_eq (m : ℕ) (𝒱 : Set X.Opens) (c : WittVector l k) (T : (stF q ρ m 𝒱).FullSubcategory) :
    ((IdF.span (sV q ρ m 𝒱).A c).S T : Ideal T.obj.B) = (stdI (stF q ρ m 𝒱) none (mkW l k m c)).S T := by
  change _ = (⊥ : Ideal T.obj.B) ⊔ _
  rw [bot_sup_eq]
  rfl
set_option maxHeartbeats 1000000 in

def scQ (m : ℕ) (𝒱 : Set X.Opens) (c : WittVector l k) :
    CH.Mor (sq (IdF.top (sV q ρ m 𝒱).A) (IdF.span (sV q ρ m 𝒱).A c))
      (sq (IdF.top (sP (stF q ρ m 𝒱)).A) (stdI (stF q ρ m 𝒱) none (mkW l k m c))) (mkW l k m) where
  G := 𝟭 _
  τ T :=
    { toFun := fun x => ⟨Ideal.Quotient.factor (span_eq q ρ m 𝒱 c T).le x.1, by
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.factor (span_eq q ρ m 𝒱 c T).le x.1)
        rw [← hy]
        exact Ideal.mem_map_of_mem _ trivial⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun a x => by
        obtain ⟨x, hx⟩ := x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  nat {T T'} φ x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Subtype.ext ?_
    rfl
theorem st_le_top (m : ℕ) (𝒱 : Set X.Opens) : stF q ρ m 𝒱 ≤ stF q ρ m {⊤} :=
  fun T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
abbrev backF (m : ℕ) : (fl l (B.schFn q) ρ m).FullSubcategory ⥤ (stF q ρ m {⊤}).FullSubcategory :=
  (stF q ρ m {⊤}).lift (fl l (B.schFn q) ρ m).ι fun T => ⟨T.property, ⊤, rfl, inU_top T.obj⟩
def adjF (m : ℕ) : ιS q ρ m {⊤} ⊣ backF q ρ m :=
  (CategoryTheory.Equivalence.mk (ιS q ρ m {⊤}) (backF q ρ m)
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))).toAdjunction
end Main
end GlobalTheory.CompanionTheory.ZariskiStratumQuotient


