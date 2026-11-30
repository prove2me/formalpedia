-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.cmp_qpphi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:10:24.383499+00:00
-- url     : https://prove2.me/submissions/0bc91fa7-f326-468d-8b3f-24c4ff5ab008

import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_aself_comm
import Theorems.hex_c2.hex_ef.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_unit
import Theorems.hex_88.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_letter_phi
import Theorems.hex_31.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_Nl
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_smul_letter
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) {c : ZMod n} {B : ℕ}
    (hM : ∀ z ∈ W.Nl T (c - 1), W.Q ^ B • W.φD T z ∈ W.N T) {x : W.DD T} (hx : x ∈ W.N T)
    (hxi : (letE (c - 1) : LetA O n) • x = x) :
    Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x ∈ W.N T ∧
      Formalism.MainNotions.ArcLiftingSetup.cmpD W T (Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x) =
        (PD.p : LL) ^ B • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T x) := by
  have hw := hM x (mem_Nl W T hx hxi)
  obtain ⟨u, hu, hcc⟩ := qp_unit W hs hR
  have e : Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x = u ^ B • (W.Q ^ B • W.φD T x) := by
    rw [hu, mul_pow, mul_smul]
  refine ⟨e ▸ (W.N T).smul_mem _ hw, ?_⟩
  have hwl : (letE c : LetA O n) • (W.Q ^ B • W.φD T x) = W.Q ^ B • W.φD T x := by
    rw [aself_comm W T, letter_phi W T c hxi]
  rw [e, cmpD_smul_letter W T c (u ^ B) hw hwl]
  have h1 : PowerSeries.constantCoeff ((u ^ B) c) = 1 := by rw [Pi.pow_apply, map_pow, hcc, one_pow]
  rw [h1, map_one, one_smul, Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hw,
    Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hx]
  exact h3.2.2 ⟨x, hx⟩ B hw
end Formalism.MainNotions.N.Pv.LocalLengthBound
