-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_sound_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:51:15.796244+00:00
-- url     : https://prove2.me/submissions/b13d9631-7f8c-4132-8b4f-6f63a2b6fc10

import Definitions.hex_d2.hex_e3.Def_DynApproxIdx_Main_NativeParseLevelsSoundInit
import Theorems.hex_46.hex_e9.Thm_DynApproxIdx_Main_native_parse_levels_init

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSoundInit
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevelsSound
open DynApproxIdx.Main.NativeParseLevelsInit
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.MeasuredSequence (Sound)
open DynApproxIdx.Main.OrderedNameTable (orderOps)

theorem solution : NativeParseLevelsSoundInit.Spec := by
  intro b power k s before after R B jobs ops decs names U H init zero kinds hB hU hJ hJR hH hF hR
  have hImage := native_parse_levels_init b power k s before after R B jobs ops decs names
    init zero kinds hB hU hJ hJR hH hF hR
  refine ⟨hImage, ?_⟩
  intro j hj
  simp [Family, Sound]
