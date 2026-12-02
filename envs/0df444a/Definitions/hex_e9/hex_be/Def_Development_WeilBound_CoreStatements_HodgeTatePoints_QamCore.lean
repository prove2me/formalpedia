-- Prove2me | Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T15:56:05.263458+00:00
-- url     : https://prove2.me/theorems/e9be1269-591a-5a98-b30c-ac76441fe962
-- title:
--   Qam Core
-- statement:
--   Definitions and structural lemmas for Qam Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/QamCore.lean

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_61.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArtinSchreierCocycleRootStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleCocyclePullbackTransformStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TruncatedExpansionPthPowerCoeffStatement
import Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUniqueStatement
import Theorems.hex_f3.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Coc_dlt_pow
import Theorems.hex_17.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Coc_secZ_prZ
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_dc.hex_a1.Thm_GlobalTheory_T_zero_section_surjective
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace PositivityTheory.HtPt.Qam.CoreP
section Gen
variable {X Y Y' : Scheme.{0}}
def trU (L : LB X) (a b : Y ⟶ X) (j j' : L.ι) (V : Y.Opens)
    (hA : V ≤ a ⁻¹ᵁ (L.U j ⊓ L.U j')) (hB : V ≤ b ⁻¹ᵁ (L.U j ⊓ L.U j')) : Γ(Y, V)ˣ :=
  Units.map (a.appLE _ V hA).hom.toMonoidHom (L.g j j') *
    (Units.map (b.appLE _ V hB).hom.toMonoidHom (L.g j j'))⁻¹
end Gen
section Thick
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
theorem dltOn_pow (m : ℕ) (V : (Ym G x m).Opens) : dltOn G x m V ^ (m + 1) = 0 := by
  rw [dltOn, ← map_pow, dlt_pow, map_zero]
theorem base_eq (p : ℕ) (a : Ym G x p ⟶ G.left) (ha : secZ G x p ≫ a = pullback.fst G.hom x)
    (y : Ym G x p) : a y = (prZ G x p ≫ pullback.fst G.hom x) y := by
  obtain ⟨z, rfl⟩ := GlobalTheory.T.zero_section_surjective X0 G k x p y
  have e : secZ G x p ≫ prZ G x p ≫ pullback.fst G.hom x = pullback.fst G.hom x := by
    rw [← Category.assoc, secZ_prZ, Category.id_comp]
  have h1 := congrArg (fun q : pullback G.hom x ⟶ G.left => q z) (ha.trans e.symm)
  simpa using h1
end Thick
section Main
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (p : ℕ)
  (L : LB G.left) (a : Ym G x p ⟶ G.left)
theorem le_pre (ha : secZ G x p ≫ a = pullback.fst G.hom x) (O : G.left.Opens) :
    prZ G x p ⁻¹ᵁ (pullback.fst G.hom x ⁻¹ᵁ O) ≤ a ⁻¹ᵁ O := by
  intro y hy
  show a y ∈ O
  rw [base_eq G x p a ha]
  exact hy
theorem le_chart (ha : secZ G x p ≫ a = pullback.fst G.hom x) (m : ℤ) (j : L.ι) :
    prZ G x p ⁻¹ᵁ (pullback.fst G.hom x ⁻¹ᵁ L.U j) ≤
      (LB.LinComb L (K := Fin 2) ![a, prZ G x p ≫ pullback.fst G.hom x] ![m, -m]).U (fun _ => j) := by
  intro y hy
  refine Set.mem_iInter.2 fun q => ?_
  fin_cases q
  · exact le_pre G x p a ha (L.U j) hy
  · exact hy
def tU (W : (pullback G.hom x).Opens) (s : Γ(pullback G.hom x, W)) : Γ(Ym G x 1, prZ G x 1 ⁻¹ᵁ W)ˣ where
  val := 1 + dltOn G x 1 _ * ((prZ G x 1).app W).hom s
  inv := 1 - dltOn G x 1 _ * ((prZ G x 1).app W).hom s
  val_inv := by
    linear_combination (-(((prZ G x 1).app W).hom s) ^ 2) * dltOn_pow G x 1 (prZ G x 1 ⁻¹ᵁ W)
  inv_val := by
    linear_combination (-(((prZ G x 1).app W).hom s) ^ 2) * dltOn_pow G x 1 (prZ G x 1 ⁻¹ᵁ W)
end Main
end PositivityTheory.HtPt.Qam.CoreP
namespace PositivityTheory.HtPt.Qam
end PositivityTheory.HtPt.Qam


