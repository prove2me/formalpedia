-- Prove2me | Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:00:11.892803+00:00
-- url     : https://prove2.me/theorems/02c22d23-bef1-5ca5-b62f-115d2cbdea50
-- title:
--   Has Sum Theta Generator Chart Ratio
-- statement:
--   Definitions and structural lemmas for Has Sum Theta Generator Chart Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HasSumThetaGeneratorChartRatio.lean

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_PushInv_mem_chart
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_b4.hex_2b.Thm_GlobalTheory_SecGlue_mem_chart
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
theorem cstMul {V : Type} [CommRing V] {Z : Scheme.{0}} (q : Z ⟶ Sp V) (z : Z) (a b : V) :
    Geo.Tor.cst q z (a * b) = Geo.Tor.cst q z a * Geo.Tor.cst q z b := by rw [Geo.Tor.cst, map_mul, gs_mul q z ⊤ trivial]; rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
theorem gs_scal' {T : Type} [CommRing T] (x : Sp T ⟶ Xo.X) (a : T) (i : (PPx x).ι) {Z : Scheme.{0}} (g : Z ⟶ Gx x)
    (p : Z) (hp : g p ∈ (PPx x).U i) :
    gs g p _ (scal x a i) = Geo.Tor.cst (g ≫ (fst (Over.mk x) Xo.univ.t.G).left) p a :=
  gs_constFn (fst (Over.mk x) Xo.univ.t.G).left _ g p hp a
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
def Cut {T : Type} [CommRing T] (z : Sp T ⟶ Xo.XF c) (x : Sp T ⟶ Xo.X) (a : T) (s : LB.Sec (PPx x)) : Prop :=
  ∀ (Z : Scheme.{0}) (g : Z ⟶ Gx x) (f : Z ⟶ Y.oF.t.G.left) (p : Z) (j : Y.t.PP.L.ι) (k : Y.oF.t.PP.L.ι)
    (j₀ : Xo.univ.t.PP.L.ι), f ≫ Y.m0.toSABMap.φ = g ≫ (snd (Over.mk x) Xo.univ.t.G).left →
    f ≫ Y.oF.t.G.hom = g ≫ (fst (Over.mk x) Xo.univ.t.G).left ≫ z →
    Y.m.φ (f p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j → f p ∈ Y.oF.t.PP.L.U k →
    Y.m0.toSABMap.φ (f p) ∈ Xo.univ.t.PP.L.U j₀ →
    (gw w₀ f p j₀ k).val * gs (f ≫ Y.m.φ) p _ (s₀ j) =
      (gw w₁ f p j k).val * (Geo.Tor.cst (g ≫ (fst (Over.mk x) Xo.univ.t.G).left) p a * gs g p _ (s.f (fun _ => j₀)))
variable {Y V s₀ w₀ w₁}
theorem mem_chart {T : Type} [CommRing T] {x : Sp T ⟶ Xo.X} {Z : Scheme.{0}} {g : Z ⟶ Gx x} {f : Z ⟶ Y.oF.t.G.left}
    (e : f ≫ Y.m0.toSABMap.φ = g ≫ (snd (Over.mk x) Xo.univ.t.G).left) (p : Z) (j₀ : Xo.univ.t.PP.L.ι) :
    g p ∈ (PPx x).U (fun _ => j₀) ↔ Y.m0.toSABMap.φ (f p) ∈ Xo.univ.t.PP.L.U j₀ :=
  ⟨fun h => (congrArg (fun q => q p ∈ Xo.univ.t.PP.L.U j₀) e).mpr (Set.mem_iInter.1 h 0),
    fun h => Set.mem_iInter.2 fun _ => (congrArg (fun q => q p ∈ Xo.univ.t.PP.L.U j₀) e).mp h⟩
theorem Cut.pull {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') {z : Sp T ⟶ Xo.XF c} {x : Sp T ⟶ Xo.X}
    {x' : Sp T' ⟶ Xo.X} {a b : T} {s : LB.Sec (PPx x)} {s' : LB.Sec (PPx x')} (h : Cut Y V s₀ w₀ w₁ z x (a * b) s)
    (hs : SecBC φ b x x' s s') : Cut Y V s₀ w₀ w₁ (spMap φ ≫ z) x' (φ a) s' := by
  obtain ⟨pm, h₁, h₂, h₃⟩ := hs
  intro Z g f p j k j₀ e₁ e₂ m₁ m₂ m₃
  have mg := (mem_chart e₁ p j₀).2 m₃
  have hle := FramedBaseChange.chart_le pm h₁ (fun _ => j₀)
  have e := h Z (g ≫ pm) f p j k j₀ (by rw [Category.assoc, h₁]; exact e₁)
    (by rw [e₂, Category.assoc, reassoc_of% h₂]) m₁ m₂ m₃
  rw [e, ← h₃ _ hle, gs_appLE pm _ _ hle g p mg, gs_mul (g ≫ pm) p _ (hle mg), gs_scal' x b _ (g ≫ pm) p (hle mg),
    cstMul, _root_.mul_assoc, Category.assoc, h₂, ← Category.assoc, cst_comp]
end GlobalTheory.GenRatio
namespace GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory.GenRatio
end GlobalTheory.ArcQ


