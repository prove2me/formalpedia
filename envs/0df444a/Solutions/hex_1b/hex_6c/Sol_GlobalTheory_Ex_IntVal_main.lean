-- Prove2me | solution 1 for GlobalTheory.Ex.IntVal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:32:37.719553+00:00
-- url     : https://prove2.me/submissions/763dc771-6356-4572-8205-cb8e8620ca18

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_Ex_IntVal_exists_radius
import Theorems.hex_03.hex_81.Thm_GlobalTheory_Ex_IntVal_exists_int
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Ex_IntVal_norm_vF
import Theorems.hex_59.hex_de.Thm_GlobalTheory_Ex_IntVal_norm_sF
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_Ex_IntVal_norm_psi
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
namespace GlobalTheory.Ex.IntVal
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (C : Type) [NormedField C] [IsUltrametricDist C] [Algebra (FractionRing R) C], CExt R I C → ∀ (N : NumD C) (ν : NumOf D.toPre C N), ν.IntN → ∃ q, N.Int q := by
  intro R _ _ _ I hR D C _ _ _ hC N ν ⟨S, hS, hI⟩
  let f : R →+* C := (algebraMap (FractionRing R) C).comp (algebraMap R _)
  let g : R →+* S := f.codRestrict S fun x => (hS _).2 (hC.1 x)
  have hg : spMap S.subtype ≫ spMap g = (TF (R := R) C).hom := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  have hrig : ‖vF (L := D.toPre.P.L) (φ := fun _ : PUnit => eSec D.toPre.P.A) (ε := fun _ => 1) D.toPre.rig
      (TF (R := R) C).hom ν.J‖ = 1 :=
    norm_vF hS hI _ _ (spMap g) hg fun _ =>
      (congrArg ((TF (R := R) C).hom ≫ ·) (Over.w η[D.toPre.P.A])).trans (Category.comp_id _)
  refine exists_int N (fun x y u => ?_) (fun x => ?_) (fun x => ?_) ?_
  · obtain ⟨x₀, hx⟩ := exists_ext hI g hg (ν.eA x)
    obtain ⟨y₀, hy⟩ := exists_ext hI g hg (ν.eA y)
    obtain ⟨u₀, hu⟩ := exists_ext hI g hg (ν.eA u)
    rw [ν.θ_eq]
    refine norm_vF hS hI _ _ (lift x₀ (lift y₀ u₀)).left ?_ fun k => ?_
    · rw [← hx, ← hy, ← hu, ← comp_lift, ← comp_lift]; rfl
    · exact (congrArg (_ ≫ ·) (Over.w _)).trans (Over.w _)
  · obtain ⟨x₀, hx⟩ := exists_ext hI g hg (ν.eA x)
    rw [ν.σ_eq]
    refine norm_vF hS hI _ _ x₀.left (congrArg CommaMorphism.left hx) fun k => ?_
    fin_cases k
    · exact (congrArg (_ ≫ ·) (Over.w ι[D.toPre.P.A])).trans (Over.w _)
    · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Over.w _)
  · obtain ⟨x₀, hx⟩ := exists_ext hI g hg (ν.eA x)
    have := congrArg norm (ν.th_eq x)
    rw [norm_mul, hrig, _root_.mul_one] at this
    rw [this]
    exact norm_sF hS hI _ _ x₀.left (congrArg CommaMorphism.left hx) fun k =>
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Over.w _)
  · have := hR.1
    obtain ⟨t, h0, h1, ht⟩ := exists_radius f hC.1 I (IsNoetherian.noetherian I) hC.2
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1
    refine Filter.eventually_cofinite.2 (((D.psi_tendsto n).preimage ν.eX.injective.injOn).subset fun χ hχ h => hχ ?_)
    rw [dist_zero_right, norm_norm, ν.ψ_eq, norm_mul, hrig, _root_.mul_one]
    exact (norm_psi hS hI g hg _ _ h _ (ht n)).trans_lt hn
end GlobalTheory.Ex.IntVal
