-- Prove2me | solution 1 for GlobalTheory.ChartCompare.tanBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:29.513812+00:00
-- url     : https://prove2.me/submissions/f19ba209-77cf-4342-ad99-1b949dc7f654

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_60.hex_2d.Thm_GlobalTheory_ChartCompare_comb_iff_sum
import Theorems.hex_15.hex_60.Thm_GlobalTheory_FrameTangent_isTanAtG_of
import Theorems.hex_18.hex_31.Thm_GlobalTheory_FrameTangent_smT_zero_ovT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
variable (j : JetPts t.G x0 d)
namespace GlobalTheory.ChartCompare
theorem _root_.solution (h0 : algMap x0 (jetAug : Jet S (Fin d) 1 →ₐ[S] S) ≫ j 1 = 1)
    (tg : κ → (Sp (DualNumber S) ⟶ t.G.left)) (c : κ → Fin d → S) (h : ∀ ℓ, TanIs t.G x0 j (tg ℓ) (c ℓ))
    (hc : Function.Bijective (Fintype.linearCombination S c)) :
    IsTanBasisG t x0 tg ↔ Function.Bijective (dif x0 (j 1) h0) := by
  obtain rfl : tg = fun ℓ => (tv (dif x0 (j 1) h0 (c ℓ))).left := funext h
  have key : ∀ (W : TanM x0 t.G) (a : κ → S), IsCombAtG t x0 (m := Fintype.card κ)
      (fun i => (tv (dif x0 (j 1) h0 (c ((Fintype.equivFin κ).symm i)))).left)
      (fun i => a ((Fintype.equivFin κ).symm i)) (tv W).left ↔
        dif x0 (j 1) h0 (Fintype.linearCombination S c a) = W := fun W a => by
    rw [comb_iff_sum t x0 (Fintype.equivFin κ).symm (fun ℓ => dif x0 (j 1) h0 (c ℓ)) a,
      Fintype.linearCombination_apply, map_sum]
    simp only [map_smul]
    exact ⟨fun h => tv_injective (Over.OverMorphism.ext h), fun h => by rw [h]⟩
  rw [← Function.Bijective.of_comp_iff _ hc, Function.bijective_iff_existsUnique]
  constructor
  · intro hb W
    exact (existsUnique_congr (key W)).1 (hb.2 _ (isTanAtG_of _ (tv_zero' W)))
  · intro hb
    exact ⟨fun ℓ => isTanAtG_of _ (tv_zero' _), fun w hw =>
      (existsUnique_congr (key (mkT (ovT hw) (smT_zero_ovT hw)))).2 (hb _)⟩
end GlobalTheory.ChartCompare
