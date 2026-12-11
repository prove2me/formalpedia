-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_origin_schedule_of_plans
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T20:03:45.657898+00:00
-- url     : https://prove2.me/submissions/3771cbe5-bbce-41ba-bfcf-695f1e9817e9

import Definitions.hex_1f.hex_5d.Def_DynApproxIdx_Main_NativeEditOriginScheduleOfPlans
open DynApproxIdx.Main.NativeEditOriginScheduleOfPlans

theorem solution : DynApproxIdx.Main.NativeEditOriginScheduleOfPlans.Spec := by
  intro w K finish Pending st ps
  induction ps with
  | nil =>
    intro edit j x y s h
    obtain ⟨hj,r,g,fin⟩:=st.1 edit j x y s h
    subst hj
    exact DynApproxIdx.Main.NativeRunEditDirectoryOrigin.Schedule.done g fin
  | cons p ps ih =>
    intro edit j x y s h
    obtain ⟨hp,hl,ht,al,hx,N,base,W,cache,rd,eff⟩:=st.2 p ps edit j x y s h
    exact DynApproxIdx.Main.NativeRunEditDirectoryOrigin.Schedule.more hp hl ht al hx rfl rd
      (fun d e=>ih _ _ _ _ _ (eff d e))
