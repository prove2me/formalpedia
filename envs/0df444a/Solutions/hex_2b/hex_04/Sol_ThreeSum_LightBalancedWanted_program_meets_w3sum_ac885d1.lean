-- Prove2me | solution 1 for ThreeSum.LightBalancedWanted.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:38:19.602233+00:00
-- url     : https://prove2.me/submissions/5ef824e5-03d6-4a72-9413-50c2f4c74bfb

import Definitions.hex_1c.hex_52.Def_Submission_ThreeSum_LightWantedSetup
import Definitions.hex_f4.hex_a0.Def_Submission_ThreeSum_LightBalancedWanted
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Theorems.hex_5d.hex_61.Thm_ThreeSum_GlobalKeyOffset_selected_lt
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_5e.hex_fe.Thm_ThreeSum_LightOriginalOffset_selected_lt
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Definitions.hex_43.hex_31.Def_WeightedCache3SUM_Alias_db7e3579c631dfa5
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Definitions.hex_34.hex_65.Def_WeightedCache3SUM_Alias_724c353a3aa82655
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Definitions.hex_55.hex_b3.Def_WeightedCache3SUM_Alias_7018b9952430b957
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_6e.hex_29.Thm_ThreeSum_RawAKeyLists_selected_lt
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_36.hex_a3.Thm_ThreeSum_WantedResidueKeys_selected_congr
import Theorems.hex_94.hex_71.Thm_ThreeSum_WantedResidueKeys_selected_total_bound
set_option autoImplicit false
open ThreeSum ThreeSum.LightBalancedWanted
open Light WantedResidueKeys
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits}
namespace ThreeSum.LightBalancedWanted
theorem _root_.solution {μ : ℕ → ℤ} {a b NL NR M free U d : ℕ} [NeZero M] (left right : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (ha : a + NL ≤ free) (hb : b + NR ≤ free)
    (hspace : space free M left right NL NR U ≤ lim.space) (hword : (word M NL NR U : ℤ) ≤ lim.word)
    (hd : d + Nat.clog 2 M + NL + 6 ≤ lim.depth) (hleft : ∀ i < NL, μ (a + i) = left i)
    (hright : ∀ j < NR, μ (b + j) = right j) (hvaluesL : ∀ i < NL, |left i| ≤ (U : ℤ))
    (hvaluesR : ∀ j < NR, |right j| ≤ (U : ℤ)) :
    Meets lim program 25 d [a, b, NL, NR, M, free] μ (time M left right NL NR U)
      (fun r ν =>
        r = (free : ℤ) ∧
          LightWantedSetup.Output ν free M left right NL NR (LightOriginalOffset.selected M left right NL NR) ∧
            M * (ν free).toNat ≤ NL * NR ∧ Kept μ ν free) :=
  by
  let shift := LightOriginalOffset.selected M left right NL NR
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hshift : shift < M := LightOriginalOffset.selected_lt ..
  have hshiftAbs : |(shift : ℤ)| ≤ (M : ℤ) := by
    rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr (by omega)
  have hoffSpace : LightOriginalOffset.space free M (NL + NR) U ≤ lim.space := (le_max_left _ _).trans hspace
  have hwantedSpace : LightWantedSetup.space free M left right NL NR U M shift ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hoffWord : (LightOriginalOffset.word M (NL + NR) U : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwantedWord : (LightSourceResidues.word M M U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hNWord : ((NL + NR : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold LightOriginalOffset.space at hoffSpace; omega)).trans hw
  have hselected : LightOriginalOffset.selected M (fun i => μ (a + i)) (fun j => μ (b + j)) NL NR = shift :=
    selected_congr hleft hright
  apply Meets.of_body (p := 25) (by rfl : program[25]? = some (body 0 24))
  unfold body time
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (NL + NR : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  have ho :=
    ((LightOriginalOffset.program_meets (d := d + 1) (μ := μ) (a := a) (b := b) (nLeft := NL) (nRight := NR) (p := M)
              (N := NL + NR) (free := free) (U := U) hw ha hb (by omega) (by omega) hoffSpace hoffWord (by omega)
              (fun i hi => by rw [hleft i hi]; exact hvaluesL i hi)
              (fun j hj => by rw [hright j hj]; exact hvaluesR j hj)).append
          (LightWantedSetup.program.map (ReportingHostRelocation.relocate 13))).append
      [body 0 24]
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen ho ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    on_goal -1 => (rintro chosen μ₁ ⟨hchosen, hkeepO⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hchosenShift : chosen = (shift : ℤ) := hchosen.trans (congrArg Nat.cast hselected)
  have hs :=
    (ReportingHostRelocation.meets
          (LightWantedSetup.program_meets (d := d + 1) (μ := μ₁) (a := a) (b := b) (NL := NL) (NR := NR) (M := M)
            (free := free) (U := U) (D := M) (shift := shift) left right hw hM ha hb hwantedSpace hwantedWord hshiftAbs
            (by omega) (fun i hi => (hkeepO _ (by omega)).trans (hleft i hi))
            (fun j hj => (hkeepO _ (by omega)).trans (hright j hj)) hvaluesL hvaluesR)
          LightOriginalOffset.program).append
      [body 0 24]
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hs ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hchosenShift, shift]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [hchosenShift, shift] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hchosenShift, shift] <;> omega)
    on_goal -1 => (rintro result ν ⟨hresult, houtput, hkeepS⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  refine ⟨hresult, houtput, ?_, ?_⟩
  · change M * (ν free).toNat ≤ NL * NR
    rw [houtput.1, Int.toNat_natCast]
    exact selected_total_bound M left right NL NR
  · intro i hi
    exact (hkeepS i hi).trans (hkeepO i hi)
end ThreeSum.LightBalancedWanted
