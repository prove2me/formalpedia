-- Prove2me | solution 1 for GlobalTheory.MatchCoord.HasValueAt.of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:02.755681+00:00
-- url     : https://prove2.me/submissions/f0815995-d49e-4d68-831b-8a0c770ac485

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_1a.hex_19.Thm_GlobalTheory_MatchCoord_stk_valF
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_MatchCoord_le_chart
import Theorems.hex_68.hex_55.Thm_GlobalTheory_MatchCoord_top_le_chart
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_MatchCoord_stk_valF_g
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
variable {L : LB X} {L' : LB X'}
namespace GlobalTheory.MatchCoord
namespace HasValueAt
theorem _root_.solution {N : ℕ} {s : H0 L N} {y : Sp F ⟶ X} {τ : L.ι → F} (hτ : IsFrameAt L y τ) {c : F}
    {b : L.ι} (hb : ⊤ ≤ y ⁻¹ᵁ L.U b) (h : valF y (chart L b) (s.f fun _ => b) = c * τ b ^ N) :
    HasValueAt s y τ c := fun a ha => by
  rw [hτ.2 a b ha hb, mul_pow, mul_left_comm, ← h]
  refine (toStk (pt F)).injective ?_
  rw [map_mul, map_pow, stk_valF_g ha hb]
  refine (stk_valF (top_le_chart ha) _).trans ((sec_trans s y _ (le_chart (mem_of_le ha))
    (le_chart (mem_of_le hb))).trans (congrArg₂ (· * ·) ?_ (stk_valF (top_le_chart hb) _).symm))
  rw [trF, Fin.prod_univ_one, Category.comp_id, zpow_natCast, Units.val_pow_eq_pow_val]
end HasValueAt
end GlobalTheory.MatchCoord
