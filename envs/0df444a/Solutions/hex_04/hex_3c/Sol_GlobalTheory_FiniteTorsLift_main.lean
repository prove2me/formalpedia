-- Prove2me | solution 1 for GlobalTheory.FiniteTorsLift.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:43.302766+00:00
-- url     : https://prove2.me/submissions/9d58d02b-0a23-4207-9948-7ceacdf142be

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
import Theorems.hex_87.hex_26.Thm_GlobalTheory_FiniteTorsLift_isAdicColimit_of_isFinite_noetherian
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d7.hex_c7.Thm_GlobalTheory_TorusModel_exists_mulEquiv
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteTorsLift
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare
namespace GlobalTheory.FiniteTorsLift
theorem _root_.solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N) (x₀ : N ⟶ t.G), IsFinite N.hom → GtTors k g₀ → (∀ (T : Over (Sp R)) (g : GtPt P.D.toPre T), GtTors k g → ∃! h : T ⟶ N, GtPt.IsPull h.left g₀ g) → FormalEq P.U.toUnifPre x₀ g₀ → ∀ T : Over (Sp R), IsFinite T.hom → ∀ x : T ⟶ t.G, x ^ k = 1 → ∃ h : T ⟶ N, h ≫ x₀ = x := by
  intro E _ _ _ H R _ _ _ _ hR t P W _ _ ψW k _ N g₀ x₀ _ _ huniv hform T _ x hx
  obtain ⟨_, _, _, hc⟩ := hR
  have hT := isAdicColimit_of_isFinite_noetherian hc T
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨J, hJ⟩ := exists_mulEquiv P.U.toUnifPre abelianSchemeLaws_all.1.globalFns hΦ
  obtain ⟨w, rfl⟩ := (J T hT).surjective x
  have hw : w ^ k = 1 := (J T hT).injective (by rw [map_pow, hx, map_one])
  obtain ⟨h, hh, -⟩ := huniv T (Φ T w) ((tors_iff hΦ k w).2 hw)
  exact ⟨h, ((hJ T hT w _).2 (((formalEq_iff _ _ _).1 hform).pull h hh)).symm⟩
end GlobalTheory.FiniteTorsLift
