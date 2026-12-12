-- Prove2me | solution 1 for DynApproxIdx.Main.native_patch_window_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T09:31:16.738496+00:00
-- url     : https://prove2.me/submissions/0db778d9-3ea5-4854-b73b-772d6d9e85dc

import Definitions.hex_36.hex_da.Def_DynApproxIdx_Main_NativePatchWindowCoordinates

open DynApproxIdx.Main
open DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.NativePatchWindowCoordinates

theorem solution : NativePatchWindowCoordinates.Spec := by
  intro p x y h
  rcases h with ⟨pre, suf, hp, hx, hy⟩
  have hprefixX : x.take p.start = pre := by
    rw [hx, List.append_assoc]
    rw [List.take_append_of_le_length (by omega : p.start ≤ pre.length)]
    simp [hp]
  have hprefixY : y.take p.start = pre := by
    rw [hy, List.append_assoc]
    rw [List.take_append_of_le_length (by omega : p.start ≤ pre.length)]
    simp [hp]
  have hsuffixX : x.drop (p.start + p.old.length) = suf := by
    rw [hx, List.append_assoc, List.drop_append]
    simp [hp]
  have hsuffixY : y.drop (p.start + p.new.length) = suf := by
    rw [hy, List.append_assoc, List.drop_append]
    simp [hp]
  have hxl := congrArg List.length hx
  have hyl := congrArg List.length hy
  simp only [List.length_append] at hxl hyl
  refine ⟨pre, suf, hp, hx, hy, hprefixX, hprefixY, hsuffixX, hsuffixY, ?_, ?_, ?_⟩
  · rw [hx]
    simp only [List.length_append]
    omega
  · rw [hy]
    simp only [List.length_append]
    omega
  · omega
