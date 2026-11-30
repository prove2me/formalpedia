-- Prove2me | solution 1 for GlobalTheory.ThetaShiftProofs.psi_value_of_witData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:54:25.912198+00:00
-- url     : https://prove2.me/submissions/1e46fac3-79d3-4520-92ab-a75e70354c19

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
import Theorems.hex_88.hex_2e.Thm_GlobalTheory_ThetaShiftProofs_exists_unit_gm_spMap
import Theorems.hex_3a.hex_0d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_5a.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRel_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaShiftProofs
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k}
namespace GlobalTheory.ThetaShiftProofs
theorem _root_.solution (a : ArcIn D l β k b)
    (P : Out.DegData (PowerSeries k) (Ideal.span {PowerSeries.X})) [Module (𝓞 E) P.toPre.X]
    (oP : letI := H.starRing; P.toPre.OAct (𝓞 E)) (φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left)
    (he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
    (w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)) (e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X) (hW : WitData a P oP φ he w e)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing (PowerSeries k)) F] [Algebra (FractionRing k) F]
    (hF : ∀ x, algebraMap (FractionRing k) F (algebraMap k _ x) =
        algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ (PowerSeries.C x)))
    (z : Sp F) (y : a.D₀.X) (χ : P.toPre.X) (hχ : e y = χ) (j : P.toPre.P.L.ι)
    (hj : (P.toPre.c χ).left (cpt (PowerSeries k)) ∈ P.toPre.P.L.U j) :
    ∃ u : (PowerSeries k)ˣ,
      (gm (Out.jFK (R := PowerSeries k) F) z
        (LB.wchart P.toPre.P.L (K := PUnit) (fun _ => Out.ptK (P.toPre.c χ)) (fun _ => j))
        ((P.toPre.psi χ).s (fun _ => j))).val =
      toStk z ((algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ PowerSeries.X)) ^ (a.be y y / 2) *
        algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ u.val)) := by
  subst hχ
  obtain ⟨-, -, -, -, -, hG⟩ := hW
  have hG' := (genRel_iff w _ _ _ z).1 (hG F _ hF rfl y)
  obtain ⟨hp, hv⟩ := hG'
  let f : PowerSeries k →+* F :=
    (algebraMap (FractionRing (PowerSeries k)) F).comp (algebraMap (PowerSeries k) _)
  let x : Sp (PowerSeries k) ⟶ P.toPre.P.A.left := (P.toPre.c (e y)).left
  have hx : Out.jFK (R := PowerSeries k) F ≫ Out.ptK (P.toPre.c (e y)) = spMap f ≫ x := by
    have : spMap f = Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k) := by
      simp only [f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [this, Category.assoc]
    rfl
  obtain ⟨j₀, hj₀⟩ := exists_chart a.D₀.P.isLB (φ (x (cpt (PowerSeries k))))
  have ht : ⊤ ≤ x ⁻¹ᵁ ((a.D₀.P.L.pull φ).U (fun _ => j₀) ⊓ P.toPre.P.L.U j) :=
    (top_le_iff_cpt _ _).2 ⟨mem_pull.2 hj₀, hj⟩
  have hz : (Out.jFK (R := PowerSeries k) F ≫ Out.ptK (P.toPre.c (e y))) z ∈
      (a.D₀.P.L.pull φ).U (fun _ => j₀) ⊓ P.toPre.P.L.U j := by
    rw [hx]
    exact ht (show spMap f z ∈ (⊤ : (Sp (PowerSeries k)).Opens) from trivial)
  have hz₀ := mem_pull.1 hz.1
  have H1 := hv (fun _ => j) (fun _ => j₀) (fun _ => hz₀) (fun _ => hz.2)
  rw [gm_pullGen', gm_pullGen', Category.id_comp, Category.id_comp, Fintype.prod_unique, zpow_neg_one,
    Units.val_mul, Units.inv_mul_eq_iff_eq_mul] at H1
  obtain ⟨u₁, hu₁⟩ := exists_unit_gm_spMap f x _ ht (w.s (fun _ => j₀, j)) z
  have hz₁ : (Out.jFK (R := k) F ≫ Out.ptK (a.D₀.c y)) z ∈ a.D₀.P.L.U j₀ := by
    rw [← hp PUnit.unit]; exact hz₀
  have ht₀ : ⊤ ≤ (𝟙 (Sp (FractionRing k))) ⁻¹ᵁ
      (LB.wchart a.D₀.P.L (K := PUnit) (fun _ => Out.ptK (a.D₀.c y)) (fun _ => j₀)) :=
    (top_le_iff_mem _ _ (Out.jFK (R := k) F z)).2 (Set.mem_iInter.2 fun _ => hz₁)
  obtain ⟨u₀, hu₀⟩ := exists_unit_gm_spMap (algebraMap (FractionRing k) F) (𝟙 _) _ ht₀ ((a.D₀.psi y).s (fun _ => j₀)) z
  obtain ⟨r, hr⟩ := (FractionRing.algEquiv k k).symm.surjective u₀.val
  have hr' : algebraMap k (FractionRing k) r = u₀.val := by
    rw [← hr]; exact ((FractionRing.algEquiv k k).symm.commutes r).symm
  have hr0 : r ≠ 0 := fun h0 => u₀.ne_zero (by rw [← hr', h0, map_zero])
  rw [← hr', hF, Category.comp_id] at hu₀
  rw [← hx] at hu₁
  refine ⟨u₁ * Units.map (PowerSeries.C (R := k)).toMonoidHom (Units.mk0 r hr0), H1.trans ?_⟩
  refine (congrArg₂ (· * ·) hu₁ (congrArg _ hu₀)).trans ?_
  simp only [Units.val_mul, map_mul]
  rw [mul_left_comm]
  rfl
end GlobalTheory.ThetaShiftProofs
