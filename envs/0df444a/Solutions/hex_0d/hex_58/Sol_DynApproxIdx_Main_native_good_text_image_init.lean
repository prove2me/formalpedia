-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_text_image_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:33:33.426611+00:00
-- url     : https://prove2.me/submissions/dc91ce77-5d4e-4c35-b2c4-bc54703fb70e

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_good_paired_text_image_init

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedTextImageInit DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeParseLevelsInit DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsTextInit
open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeNumericFormation

theorem solution : DynApproxIdx.Main.NativeGoodTextImage.InitSpec := by
  intro w sc M X E N C b power k scale R B jobs ops z U H initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit coins
  obtain ⟨paired, rows, dones, decs, names, hrows, hdones, hdecs, parsed, high, htext⟩ :=
    native_good_paired_text_image_init w sc M X E N C b power k scale R B jobs ops z
      initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit coins
  refine ⟨paired, FixedScaleController.firstSource b scale, rows,
    (fun _ => none), dones, decs, names, parsed, high, ?_⟩
  have textEq : ∀ j, levelText ops [] j = emptyTextAt ops j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [levelText, emptyTextAt, ih]
  intro j hj
  simp only [List.map_nil]
  rw [textEq j]
  exact htext j hj

