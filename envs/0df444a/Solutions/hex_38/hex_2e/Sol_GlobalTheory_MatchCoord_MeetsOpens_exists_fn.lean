-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.exists_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:06.662487+00:00
-- url     : https://prove2.me/submissions/919bf731-fea2-4a5a-a4dc-53970e3d9e70

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_11.hex_77.Thm_P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
import Theorems.hex_68.hex_c3.Thm_GlobalTheory_MatchCoord_valF_res
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] (hx : MeetsOpens x) (W : X.Opens) (v : J → F) {K : Type}
    (a b : K → Γ(X, W)) (hb : ∀ y ∈ W, ∃ k, y ∈ X.basicOpen (b k))
    (h : ∀ j k, ⊤ ≤ x j ⁻¹ᵁ W → valF (x j) W (a k) = v j * valF (x j) W (b k)) :
    ∃ w : Γ(X, W), ∀ j, ⊤ ≤ x j ⁻¹ᵁ W → valF (x j) W w = v j := by
  have hu : ∀ k, IsUnit (resG X (X.basicOpen_le (b k)) (b k)) := fun k =>
    X.toRingedSpace.isUnit_res_basicOpen (b k)
  obtain ⟨u, hu⟩ : ∃ u : ∀ k, Γ(X, X.basicOpen (b k)), ∀ k j, ⊤ ≤ x j ⁻¹ᵁ X.basicOpen (b k) →
      valF (x j) _ (u k) = v j := by
    refine ⟨fun k => resG X (X.basicOpen_le (b k)) (a k) * ((hu k).unit⁻¹).val, fun k j hj => ?_⟩
    have hW : ⊤ ≤ x j ⁻¹ᵁ W := le_of_mem (X.basicOpen_le _ (mem_of_le hj))
    rw [valF_mul hj, valF_res _ hj, h j k hW, ← valF_res (X.basicOpen_le (b k)) hj (b k), _root_.mul_assoc,
      ← valF_mul hj,
      IsUnit.mul_val_inv, valF_one' hj, _root_.mul_one]
  obtain ⟨w, hw, -⟩ := X.sheaf.existsUnique_gluing' (fun k => X.basicOpen (b k)) W
    (fun k => homOfLE (X.basicOpen_le (b k))) (fun y hy => Opens.mem_iSup.2 (hb y hy)) u
    (fun k l => hx.fn_ext (U := X.basicOpen (b k) ⊓ X.basicOpen (b l)) fun j hj =>
      ((valF_res inf_le_left hj _).trans (hu k j (le_of_mem (mem_of_le hj).1))).trans
        ((valF_res inf_le_right hj _).trans (hu l j (le_of_mem (mem_of_le hj).2))).symm)
  refine ⟨w, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := hb _ (mem_of_le hj)
  rw [← hu k j (le_of_mem hk), ← hw k]
  exact (valF_res (X.basicOpen_le (b k)) (le_of_mem hk) w).symm
end MeetsOpens
end GlobalTheory.MatchCoord
