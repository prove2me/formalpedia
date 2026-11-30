-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.QTool_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:02:02.013249+00:00
-- url     : https://prove2.me/submissions/97b03c3a-752d-4de7-920d-a82339ec7fee

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_cb.hex_96.Thm_Formalism_MainNotions_CrystallineLiftingInputs_q_exp_le_floor
import Theorems.hex_80.hex_35.Thm_Formalism_MainNotions_CrystallineLiftingInputs_kills_q
import Theorems.hex_79.hex_d4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_jumpsLet_box
import Theorems.hex_32.hex_ad.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Hmax_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hWA : Formalism.MainNotions.LiftingTheory.coreWA W)
    (h : QToolOpen W) : QTool W := by
  intro d T₁ T₂ F b S η m Mi hi hS hJ
  have hbox := jumpsLet_box W hS
  obtain ⟨h1, h2⟩ := h d T₁ T₂ F b S η m Mi hi hS hJ
  obtain ⟨h1', h2'⟩ := h d T₁ T₂ F b S η m _ _ hS hbox
  have hCA := hS.1
  have h11 := hS.2.1
  have hSur := hS.2.2.2.2.2.1
  have hN : Formalism.MainNotions.LiftingTheory.Hmax n (boxM d b S η) (boxh d b S η) / (PD.p - 1) + 1 +
      Formalism.MainNotions.LiftingTheory.eWA PD.p (Formalism.MainNotions.LiftingTheory.Hmax n (boxM d b S η) (boxh d b S η)) - 1 ≤
      ⌈Formalism.MainNotions.RamifiedCoefficientChains.aR PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η)⌉₊ :=
    (q_exp_le_floor PD.p _ _ (by omega) (Hmax_box d b S η)).trans (Nat.floor_le_ceil _)
  refine ⟨fun i => ⟨h1 i, hWA hCA T₁ T₂ F Mi hi hSur hJ i,
    kills_q W F i _ _ _ hN (h1' i) (hWA hCA T₁ T₂ F _ _ hSur hbox i)⟩,
    fun Y ι π hses hY i => ⟨(h2 Y ι π hses hY i).1, (h2 Y ι π hses hY i).2,
      kills_q W π i _ _ _ hN (h2' Y ι π hses hY i).1 (h2' Y ι π hses hY i).2⟩⟩
end Formalism.MainNotions.CrystallineLiftingInputs
