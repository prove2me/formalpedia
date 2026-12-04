-- Prove2me | solution 1 for GlobalTheory.FormalValue.expandsAt_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:34:31.30988+00:00
-- url     : https://prove2.me/submissions/931919ca-9b9c-4238-82b2-5a8b7ca2bcc8

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FormalValue_toStkA_map_valR
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_46.hex_7f.Thm_GlobalTheory_FormalValue_gs_mul_gm_eq
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_FormalValue_HasCoords_toStkA_wVal
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_FormalValue_top_le_secChart
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable (U)
namespace GlobalTheory.FormalValue
theorem _root_.solution {e k : ℕ} {σ : H0 U.LG.L k} {f : ∀ α : D.toPre.X, D.toPre.SecB k α}
    (h : U.ExpandsAt e k σ f) : ∃ F : Finset D.toPre.X, ∀ (S : Type) [CommRing S] (s : Sp S ⟶ Sp R)
      (g : GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left) (T : Type) [CommRing T] [IsLocalRing T] (ρ : S →+* T)
      (xe : Sp T ⟶ (thickObj R I e G).left), HasCoords U g x e (spMap ρ) xe →
      (∀ α ∉ F, ∀ jf, ⊤ ≤ basePt g ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) jf → ρ (famVal g (f α) jf) = 0) ∧
      ∀ (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) (jf jt : D.toPre.X → Fin 4 → D.toPre.P.L.ι),
        ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM → (∀ α ∈ F, CohCharts g α jM (jf α) (jt α)) →
        wVal U e xe jL jM ^ k * ρ (secVal U σ x jL) = ρ (∑ α ∈ F, famVal g (f α) (jf α) * coordVal g α (jt α)) := by
  obtain ⟨F, hF⟩ := expandsAt_val U e k σ f h
  refine ⟨F, fun S _ s g x T _ _ ρ xe hx => ⟨fun α hα jf hj => ?_, fun jL jM jf jt hL hM hc => ?_⟩⟩
  · choose J hJ using fun ψ : Sp T ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (ψ (cpt T))
    have h₀ := (hF _ xe (cpt T) J hJ).1 α hα
    rw [show xe ≫ pGl U e = spMap ρ ≫ basePt g from hx.2.1] at h₀
    apply toStkA_injective
    refine (toStkA_map_valR ρ _ _ _ hj _).trans ((sec_trans (f α) _ _ (top_le_comp hj _ trivial)
      (Good.mem hJ (D.toPre.famφB α) (spMap ρ ≫ basePt g))).trans ?_)
    exact (congrArg _ h₀).trans ((mul_zero _).trans (map_zero _).symm)
  · obtain ⟨J, hJ, eJ⟩ := exists_good D.toPre.P.L D.toPre.P.isLB (cpt T) (fun _ : PUnit.{1} => spMap ρ ≫ basePt g)
      (fun _ => jM) (fun _ _ _ => rfl) (fun _ => top_le_comp hM _ trivial)
    have eM : J (spMap ρ ≫ basePt g) = jM := eJ PUnit.unit
    have H := (hF _ xe (cpt T) J hJ).2 jL
      ((congrArg (fun q => q (cpt T) ∈ U.LG.L.U jL) hx.1).mpr (top_le_comp hL _ trivial))
    rw [show xe ≫ pGl U e = spMap ρ ≫ basePt g from hx.2.1, show xe ≫ fGl I G e = spMap ρ ≫ x from hx.1, eM] at H
    apply toStkA_injective
    rw [map_mul, map_pow, hx.toStkA_wVal hL hM, map_sum, map_sum]
    refine (congrArg₂ (· * ·) (Units.val_pow_eq_pow_val _ _).symm
      (toStkA_map_valR ρ x _ _ (top_le_secChart hL) _)).trans (H.trans (Finset.sum_congr rfl fun α hα => ?_))
    have hv := hx.val_eq α (𝟙 _) hJ
    rw [Category.id_comp, Category.id_comp] at hv
    rw [hv, ← gs_mul_gm_eq (hc α hα) (f α) (spMap ρ) hJ eM, map_mul, map_mul]
    refine (congrArg₂ (· * ·) (toStkA_map_valR ρ _ _ _ (hc α hα).1 _) ?_).symm
    refine (toStkA_map_valR ρ (𝟙 (Sp S)) (LB.wchart D.toPre.P.L (coordφ g α) (jt α)) _ (hc α hα).2.1 _).trans ?_
    rw [Category.comp_id]
    exact gs_unit _ _ _ ((hc α hα).2.1 (show spMap ρ (cpt T) ∈ (⊤ : (Sp S).Opens) from trivial)) _
end GlobalTheory.FormalValue
