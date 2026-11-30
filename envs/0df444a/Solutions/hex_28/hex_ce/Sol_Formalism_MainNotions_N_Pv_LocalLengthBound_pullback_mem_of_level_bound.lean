-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pullback_mem_of_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:45:07.15886+00:00
-- url     : https://prove2.me/submissions/faae9154-9c61-4f30-a470-24774549031d

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_d7.hex_db.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_smul_series
import Theorems.hex_39.hex_20.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_sq_mem_pullback
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_10.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_mem_Nl_of
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) [IsDomain O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hs : W.s = 1)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (Mi hi : ZMod n → ℕ) (hp5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T Mi hi)
    (c : ZMod n) (η : ℕ) {w : W.DD T}
    (hw : Formalism.MainNotions.LiftingTheory.qp W ^ η • w ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1) 1) :
    (Formalism.MainNotions.LiftingTheory.pk W 1 ^ hi (c - 1) * Formalism.MainNotions.LiftingTheory.qp W ^ η) • w ∈
      Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1 - 1) 2 := by
  obtain ⟨U, hU⟩ := qp_eq_unit W hs hR
  rw [mul_smul]
  generalize Formalism.MainNotions.LiftingTheory.qp W ^ η • w = x at hw ⊢
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, ⟨hzN, hzD⟩, rfl⟩ := hy
    rw [pow_one]
    have hzl : z ∈ W.Nl T (c - 1) := MC.mem_Nl_of W hzN hzD.1
    have h1 := hp5.2.1 (c - 1) z hzl
    have h2 : Formalism.MainNotions.LiftingTheory.qp W ^ hi (c - 1) • z ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1 - 1)) := by
      rw [hU, mul_pow, mul_smul]
      exact Submodule.smul_mem _ _ h1
    have e : Formalism.MainNotions.LiftingTheory.pk W 1 ^ hi (c - 1) • W.φD T z =
        W.φD T (Formalism.MainNotions.LiftingTheory.qp W ^ hi (c - 1) • z) := by
      rw [frobenius_smul_series, map_pow]; rfl
    rw [e]
    clear e h1
    generalize Formalism.MainNotions.LiftingTheory.qp W ^ hi (c - 1) • z = t at h2 ⊢
    induction h2 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      have := frobenius_sq_mem_pullback W T hmod (c - 1 - 1) hm
      rwa [pow_two, Module.End.mul_apply] at this
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul a y _ h => rw [frobenius_smul_series]; exact Submodule.smul_mem _ _ h
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add y y' _ _ h h' => rw [smul_add]; exact Submodule.add_mem _ h h'
  | smul a y _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h
end Formalism.MainNotions.N.Pv.LocalLengthBound
