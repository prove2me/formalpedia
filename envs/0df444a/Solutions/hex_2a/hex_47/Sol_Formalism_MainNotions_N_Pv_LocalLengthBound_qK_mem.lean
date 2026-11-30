-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.qK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:27:17.744668+00:00
-- url     : https://prove2.me/submissions/48a05547-2503-4d38-ab4f-0774884b54e0

import Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_32.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ContentBoundLevel
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_aself_comm
import Theorems.hex_31.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_Nl
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (T : LocLat G Qp LL O) {c : ZMod n} {Bn η : ℕ}
    (hM : ∀ z ∈ W.Nl T (c - 1), W.Q ^ Bn • W.φD T z ∈ W.N T) {x : W.DD T}
    (hx : Formalism.MainNotions.RamifiedCoefficientChains.S9.QPowSmulMemPullback W T c η x) : W.Q ^ (η + Bn) • x ∈ W.N T := by
  have key : ∀ z ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1) 1, W.Q ^ Bn • z ∈ W.N T := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, ⟨hyN, hyD⟩, rfl⟩ := hz
      rw [pow_one]
      exact hM y (mem_Nl W T hyN hyD.1)
    | zero => rw [smul_zero]; exact (W.N T).zero_mem
    | add z₁ z₂ _ _ h₁ h₂ => rw [smul_add]; exact (W.N T).add_mem h₁ h₂
    | smul a z _ h => rw [aself_comm W T]; exact (W.N T).smul_mem a h
  obtain ⟨U, hU⟩ := qp_eq_unit W hs hR
  have h1 := key _ hx.1
  have e : W.Q ^ (η + Bn) • x = ((U⁻¹ : (LetA O n)ˣ) : LetA O n) ^ η •
      (W.Q ^ Bn • (Formalism.MainNotions.LiftingTheory.qp W ^ η • x)) := by
    rw [hU, mul_pow, smul_smul, smul_smul]
    congr 1
    have hUU : ((U⁻¹ : (LetA O n)ˣ) : LetA O n) * (U : LetA O n) = 1 := Units.inv_mul U
    calc W.Q ^ (η + Bn) = (((U⁻¹ : (LetA O n)ˣ) : LetA O n) * (U : LetA O n)) ^ η *
          (W.Q ^ η * W.Q ^ Bn) := by rw [hUU, one_pow, one_mul, pow_add]
      _ = _ := by ring
  rw [e]
  exact (W.N T).smul_mem _ h1
end Formalism.MainNotions.N.Pv.LocalLengthBound
