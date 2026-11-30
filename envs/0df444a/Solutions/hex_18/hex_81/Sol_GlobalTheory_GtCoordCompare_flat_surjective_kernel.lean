-- Prove2me | solution 1 for GlobalTheory.GtCoordCompare.flat_surjective_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:47:34.921556+00:00
-- url     : https://prove2.me/submissions/5ddb6f3d-d9ee-46d3-9499-f96967fe0413

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Theorems.hex_e9.hex_79.Thm_GlobalTheory_GtCoordCompare_exists_wchart
import Theorems.hex_3e.hex_75.Thm_GlobalTheory_GtCoordCompare_Img_exists_fn
import Theorems.hex_b6.hex_fe.Thm_GlobalTheory_GtCoordCompare_exists_img_of_fn
import Theorems.hex_42.hex_05.Thm_GlobalTheory_GtCoordCompare_act_mem
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_GtCoordCompare_isWt_app
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_GtCoordCompare_isWt_locU
import Theorems.hex_2a.hex_18.Thm_GlobalTheory_GtCoordCompare_Img_isWt
import Theorems.hex_98.hex_88.Thm_GlobalTheory_GtCoordCompare_isWt_monomial
import Theorems.hex_0c.hex_18.Thm_GlobalTheory_GtCoordCompare_eq_zero_of_sum_isWt
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_02.hex_aa.Thm_GlobalTheory_TorusGrading_eq_zero_of_sum_isWt
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_UU_isWt_zero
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
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CanonicalRigidImages
open GlobalTheory GlobalTheory.GtCoordCompare
variable {S Y : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B] {q : G ⟶ B}
  {i : splitTorus S X ⟶ G} {L : LB Y} {K : Type} [Fintype K] {ε ε' : K → ℤ}
variable [IsMonHom q] [IsMonHom i] [IsAffineHom q.left] (hL : L.IsLB) (hε : ∀ k, ε' k = -ε k)
  {φ : X → K → (B.left ⟶ Y)} {φ' : X → K → (G.left ⟶ Y)} (hφ : ∀ χ k, φ' χ k = q.left ≫ φ χ k)
  {x : ∀ χ, LB.Gen (LB.LinComb L (φ' χ) ε')} (hx : ∀ χ, (x χ).IsGen) (hw : ∀ χ, WtGen i (x χ) χ)
include hL hε hφ hx hw
namespace GlobalTheory.GtCoordCompare
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] (hi : i ≫ q = toUnit _ ≫ η[B])
    (span : ∀ V : B.left.Opens, IsAffineOpen V → ∀ f : Γ(G.left, q.left ⁻¹ᵁ V),
      ∃ (F : Finset X) (s : ∀ χ, LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ χ k) ε)) (a : X → Γ(G.left, q.left ⁻¹ᵁ V)),
        (∀ χ ∈ F, Img q.left (x χ) V (s χ) (a χ)) ∧ f = ∑ χ ∈ F, a χ)
    (indep : ∀ V : B.left.Opens, IsAffineOpen V → ∀ s : LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ 0 k) ε),
      Img q.left (x 0) V s 0 → ∀ j, s.f j = 0) :
    Flat q.left ∧ Surjective q.left ∧ IsPullback i (toUnit _) q η[B] := by
  classical
  obtain ⟨mono, fl, su, -, fib⟩ := LocTriv.main S X G B i q ‹_› ‹_› fun y => by
    let b := Module.Free.chooseBasis ℤ X
    choose j hj using fun χ => exists_wchart hL (φ χ) y
    obtain ⟨V, hV, hy, le⟩ := exists_isAffineOpen_mem_and_subset (x := y)
      (U := LB.wchart L (φ 0) (j 0) ⊓ ⨅ k, LB.wchart L (φ (b k)) (j (b k)))
      ⟨hj 0, (TopologicalSpace.Opens.coe_iInf _).ge (Set.mem_iInter.2 fun k => hj (b k))⟩
    have le₀ : V ≤ LB.wchart L (φ 0) (j 0) := fun _ h => (le h).1
    have le₁ : ∀ k, V ≤ LB.wchart L (φ (b k)) (j (b k)) := fun k _ h =>
      iInf_le (fun k => LB.wchart L (φ (b k)) (j (b k))) k (le h).2
    refine ⟨V, hy, hV, fun a => ⟨fun ha => ?_, ?_⟩, (injective_iff_map_eq_zero _).2 fun c hc => ?_,
      fun z hz => act_mem hi (fst _ _) (snd _ _) z hz,
      isWt_monomial b _ fun k => isWt_locU hi hL (hφ _) (hx _) (hw _) (le₁ k)⟩
    · obtain ⟨F, s, d, hd, e⟩ := span V hV (a * (locU (hφ 0) (x 0) le₀).val)
      have w := ha.mul (isWt_locU hi hL (hφ _) (hx _) (hw _) le₀)
      rw [add_zero] at w
      generalize hf : a * (locU (hφ 0) (x 0) le₀).val = f at e w
      have z := eq_zero_of_sum_isWt hi hV (F := insert 0 F)
        (a := fun χ => (if χ ∈ F then d χ else 0) - if χ = 0 then f else 0) (fun χ _ Z t g h₁ h₂ => by
          have a₁ : IsWt i _ (if χ ∈ F then d χ else 0) χ := by
            by_cases h : χ ∈ F
            · rw [if_pos h]; exact (hd χ h).isWt hi hL (hφ χ) (hx χ) (hw χ)
            · rw [if_neg h]; exact isWt_zero χ
          have a₂ : IsWt i _ (if χ = 0 then f else 0) χ := by
            by_cases h : χ = 0
            · rw [if_pos h, h]; exact w
            · rw [if_neg h]; exact isWt_zero χ
          rw [map_sub, map_sub, a₁ Z t g h₁ h₂, a₂ Z t g h₁ h₂, mul_sub])
        (by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _),
            Finset.inter_eq_right.2 (Finset.subset_insert _ _), ← e, sub_self])
        (Finset.mem_insert_self _ _)
      rw [if_pos rfl, sub_eq_zero] at z
      by_cases h : (0 : X) ∈ F
      · rw [if_pos h] at z
        obtain ⟨c, hc⟩ := (hd 0 h).exists_fn (hφ 0) le₀
        exact ⟨c, (Units.mul_left_inj _).1 (hc.symm.trans (z.trans hf.symm))⟩
      · rw [if_neg h] at z
        exact ⟨0, (map_zero _).trans ((Units.mul_left_eq_zero _).1 (hf.trans z.symm)).symm⟩
    · rintro ⟨c, rfl⟩
      exact isWt_app hi V c
    · obtain ⟨s, hs, h0⟩ := exists_img_of_fn hL (hx 0) hε (hφ 0) le₀ c
      rw [hc, zero_mul] at hs
      exact h0 (indep V hV s hs _)
  refine ⟨fl, su, ⟨hi⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => ((fib _ 1 c.fst).1 (by
    rw [MonObj.one_comp, c.condition, Hom.one_def, toUnit_unique c.snd])).choose) (fun c => ?_)
    (fun c => toUnit_unique _ _) fun c m h _ => ?_⟩⟩
  · exact (_root_.mul_one _).symm.trans (Exists.choose_spec (p := fun t => c.fst = (t ≫ i) * 1) _).symm
  · rw [← cancel_mono i, h]
    exact (Exists.choose_spec (p := fun t => c.fst = (t ≫ i) * 1) _).trans (_root_.mul_one _)
end GlobalTheory.GtCoordCompare
