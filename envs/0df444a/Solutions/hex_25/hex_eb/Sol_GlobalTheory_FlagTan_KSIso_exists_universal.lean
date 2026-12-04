-- Prove2me | solution 1 for GlobalTheory.FlagTan.KSIso.exists_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:14.93557+00:00
-- url     : https://prove2.me/submissions/48675f5e-6199-44dd-9c41-2959d13132dd

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_65.hex_14.Thm_GlobalTheory_FlagTan_IsDef_isTanX
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_FlagTan_exists_lift
import Theorems.hex_11.hex_e9.Thm_GlobalTheory_FlagTan_frMap_of_comp
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlagTan.fst_dir



set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open DeRham Cris
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀]
namespace GlobalTheory.FlagTan
namespace KSIso
theorem _root_.solution {Φ : Finset (E →+* ℂ)} {y : FrPt Xo c K} (h : KSIso Φ y) :
    ∃ (W : FrPt Xo c (TrivSqZeroExt K (HIx Dw Φ → K))) (z : (HIx Dw Φ → K) → FrPt Xo c (DualNumber K)),
      ∀ M, FrMap (dir c M) W (z M) ∧ IsDef y (z M) ∧ IsKS Φ y (z M).x M := by
  obtain ⟨X, h1, h2, h⟩ := h
  obtain ⟨W, rfl, hW⟩ := exists_lift y X h1 h2
  choose z hz using fun M : HIx Dw Φ → K => exists_frMap (dir c M) W
  have hd : ∀ M, IsDef y (z M) := fun M => frMap_of_comp (hz M) hW fun a => fst_dir (c := c) M a
  exact ⟨W, z, fun M => ⟨hz M, hd M, ((h _ (hd M).isTanX).2 M).2 (hz M).1⟩⟩
end KSIso
end GlobalTheory.FlagTan
