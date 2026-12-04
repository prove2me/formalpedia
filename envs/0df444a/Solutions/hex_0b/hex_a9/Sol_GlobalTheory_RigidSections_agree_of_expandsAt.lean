-- Prove2me | solution 1 for GlobalTheory.RigidSections.agree_of_expandsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:58.507969+00:00
-- url     : https://prove2.me/submissions/aa290674-fe86-403f-8f05-e56ead8257a6

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Theorems.hex_10.hex_cc.Thm_P2M_GlobalTheory_RigidSections_fam_B_pr_7896a362c913
import Theorems.hex_a0.hex_a5.Thm_GlobalTheory_RigidSections_prod_fam_coord
import Theorems.hex_a6.hex_d9.Thm_GlobalTheory_FamFieldPull_pmaps_val
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good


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
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (U : UnifPre I D A G) (U' : UnifPre I D' A' G')
  (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre)
namespace GlobalTheory.RigidSections
theorem _root_.solution (e k : ℕ) (j : (thickObj R I e G').left ⟶ (thickObj R I e G).left)
    (hp : pGl U' e ≫ prA hD = j ≫ pGl U e)
    (hO : ∀ x κ, Oφl U' e x κ ≫ prA hD = j ≫ Oφl U e (hD.xe x) κ)
    (ht : ∀ x, PMaps hD.w (Oφl U' e x) (Oφl U e (hD.xe x)) Oinvε (tG U' e x) (tG U e (hD.xe x)) j)
    {σ : H0 U.LG.L k} {σ' : H0 U'.LG.L k} {f : ∀ α, D.toPre.SecB k α} {f' : ∀ α, D'.toPre.SecB k α}
    (hE : U.ExpandsAt e k σ f) (hE' : U'.ExpandsAt e k σ' f')
    (hf : ∀ x, IsSecPull hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε k) (prA hD) (f' x)
      (f (hD.xe x))) : Agree U U' hD e k j σ σ' := by
  classical
  intro Z r z jM jM' jL jL' hM hM' hL hL'
  obtain ⟨J, hJ, eJ⟩ := exists_good D.toPre.P.L D.toPre.P.isLB z (fun _ : Unit => (r ≫ pGl U' e) ≫ prA hD)
    (fun _ => jM) (fun _ _ _ => rfl) (fun _ => hM)
  obtain ⟨J', hJ', eJ'⟩ := exists_good D'.toPre.P.L D'.toPre.P.isLB z (fun _ : Unit => r ≫ pGl U' e)
    (fun _ => jM') (fun _ _ _ => rfl) (fun _ => hM')
  obtain rfl := eJ ()
  obtain rfl := eJ' ()
  obtain ⟨S, H⟩ := expandsAt_val U e k σ f hE
  obtain ⟨S', H'⟩ := expandsAt_val U' e k σ' f' hE'
  obtain ⟨z₁, s₁⟩ := H Z (r ≫ j) z J hJ
  obtain ⟨z₂, s₂⟩ := H' Z r z J' hJ'
  have a : (r ≫ j) ≫ pGl U e = (r ≫ pGl U' e) ≫ prA hD := by rw [Category.assoc, Category.assoc, hp]
  have vf : ∀ x, sval (f (hD.xe x)) ((r ≫ j) ≫ pGl U e) z J =
      (∏ κ, wGerm hD.w z J J' (r ≫ pGl U' e ≫ D'.toPre.famφB x κ) ^ DegPre.famε k κ).val *
        sval (f' x) (r ≫ pGl U' e) z J' := fun x => by
    rw [a, (hf x).val (famφB_pr hD x) _ z hJ hJ']
    simp only [Category.assoc]
  have term : ∀ x, sval (f (hD.xe x)) ((r ≫ j) ≫ pGl U e) z J * (val (tG U e (hD.xe x)) (r ≫ j) z J).val =
      (wGerm hD.w z J J' (r ≫ pGl U' e) ^ k).val *
        (sval (f' x) (r ≫ pGl U' e) z J' * (val (tG U' e x) r z J').val) := fun x => by
    rw [vf, pmaps_val (ht x) (hO x) r z hJ hJ',
      ← prod_fam_coord U' e k x (fun q => wGerm hD.w z J J' (r ≫ q)), Units.val_mul, Units.val_mul]
    ring
  have e₁ := s₁ jL hL
  have e₂ := s₂ jL' hL'
  rw [a, Category.assoc r j (fGl I G e)] at e₁
  rw [e₁, mul_pow, Units.val_mul, _root_.mul_assoc, e₂, ← a, Finset.mul_sum]
  let T : Finset D'.toPre.X := S' ∪ S.map hD.xe.symm.toEquiv.toEmbedding
  have t₁ : S ⊆ T.map hD.xe.toEquiv.toEmbedding := fun y hy =>
    Finset.mem_map.2 ⟨hD.xe.symm y, Finset.mem_union_right _ (Finset.mem_map.2 ⟨y, hy, rfl⟩), hD.xe.apply_symm_apply y⟩
  rw [Finset.sum_subset t₁ (fun y _ hy => by rw [z₁ y hy, zero_mul]),
    Finset.sum_subset (Finset.subset_union_left : S' ⊆ T) (fun x _ hx => by rw [z₂ x hx, zero_mul, mul_zero]),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => (term x).trans ?_
  rw [a]; rfl
end GlobalTheory.RigidSections
