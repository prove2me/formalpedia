-- Prove2me | solution 1 for GlobalTheory.Reg.Reframe.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:25.283989+00:00
-- url     : https://prove2.me/submissions/94399a94-602f-4667-bf3f-24577a810d0b

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_5e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S]
variable [Algebra c.F S]
private theorem spMap_comp_moduli_spaces {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spMap g ≫ spMap f = spMap (g.comp f) := by
  unfold spMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
private theorem comp_list_prod' {X Y : Over Xo.X} (f : X ⟶ Y) (L : List (Y ⟶ Xo.univ.t.G)) :
    f ≫ L.prod = (L.map (f ≫ ·)).prod := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.prod_cons, MonObj.comp_mul, ih, List.map_cons, List.prod_cons]
end
end GlobalTheory.Reg
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S]
variable [Algebra c.F S]
namespace GlobalTheory.Reg
namespace Reframe
theorem _root_.solution {T : Type} [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T)
    {g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S} {y y' : FrPt Xo c S} {z z' : FrPt Xo c T}
    (h : Reframe g y y') (hz : FrMap φ y z) (hz' : FrMap φ y' z') : Reframe (fun τ => (g τ).map φ) z z' := by
  obtain ⟨hx, hc⟩ := h
  obtain ⟨hzx, hzu, -⟩ := hz
  obtain ⟨hzx', hzu', -⟩ := hz'
  refine ⟨by rw [hzx', hzx, hx], fun τ i => ?_⟩
  obtain ⟨u, hu, hp⟩ := hc τ i
  have r1 : (dualMap φ.toRingHom).comp (algebraMap S (DualNumber S)) =
      (algebraMap T (DualNumber T)).comp φ.toRingHom := by
    refine RingHom.ext fun s => TrivSqZeroExt.ext ?_ ?_ <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
  have r2 : ∀ a : S, (dualMap φ.toRingHom).comp (epsMul a) =
      (epsMul (φ.toRingHom a)).comp (dualMap φ.toRingHom) := by
    intro a
    refine RingHom.ext fun s => TrivSqZeroExt.ext ?_ ?_ <;> simp [dualMap, epsMul, mul_comm]
  have hw : spMap (dualMap φ.toRingHom) ≫ (tEps y.x).hom = (tEps z.x).hom := by
    show spMap (dualMap φ.toRingHom) ≫ (spMap (algebraMap S (DualNumber S)) ≫ y.x) =
      spMap (algebraMap T (DualNumber T)) ≫ z.x
    rw [hzx, ← Category.assoc, ← Category.assoc, spMap_comp_moduli_spaces, spMap_comp_moduli_spaces, r1]
  obtain ⟨F, hF⟩ : ∃ F : tEps z.x ⟶ tEps y.x, F.left = spMap (dualMap φ.toRingHom) :=
    ⟨Over.homMk _ hw, rfl⟩
  refine ⟨fun j => F ≫ u j, fun j => ?_, ?_⟩
  · have hu' : (u j).left = spMap (epsMul (g τ j i)) ≫ y.u τ j := hu j
    show (F ≫ u j).left = spMap (epsMul (φ.toRingHom (g τ j i))) ≫ z.u τ j
    rw [Over.comp_left, hF, hu', hzu τ j, ← Category.assoc, ← Category.assoc, spMap_comp_moduli_spaces,
      spMap_comp_moduli_spaces, r2]
  · have hl : (List.ofFn fun j => F ≫ u j).prod = F ≫ (List.ofFn u).prod := by
      simp only [comp_list_prod', List.map_ofFn, Function.comp_def]
    rw [hl, Over.comp_left, hF, hp, hzu' τ i]
end Reframe
end GlobalTheory.Reg
