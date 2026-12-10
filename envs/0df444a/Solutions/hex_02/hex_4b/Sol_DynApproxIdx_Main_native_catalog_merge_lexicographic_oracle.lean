-- Prove2me | solution 1 for DynApproxIdx.Main.native_catalog_merge_lexicographic_oracle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:43.774203+00:00
-- url     : https://prove2.me/submissions/13189648-6352-4bd5-97b7-e84bb0f1d670

import Definitions.hex_58.hex_8c.Def_DynApproxIdx_Main_NativeLexMergeOracle
import Theorems.hex_b2.hex_c2.Thm_DynApproxIdx_Main_native_compare_static_catalog_keys
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeMergeCatalog NativeLexMergeOracle

theorem solution : NativeLexMergeOracle.Spec := by
  intro back σ h q bound depth name inv m input
  obtain ⟨capEq,code,protect,stable,decode⟩:=input
  refine ⟨?_,code.symm ▸ native_compare_static_catalog_keys.2.2.2.2 back⟩
  intro s l r x y inv_state gp lp rp ll lf rl rf xw yw xf yf
  obtain ⟨a,b,ax,by_,physical,ws,limit⟩:=decode s l r x y inv_state gp lp rp ll lf rl rf xw yw xf yf
  obtain ⟨n,d,nt,run,bit,_,di,doo,hold⟩:=native_compare_static_catalog_keys.2.2.2.1 back σ m.g h q l r bound depth name inv a b s physical ws
  have frame : ∀j,m.kept j → d.mem j=s.mem j := fun j h=>hold j (protect j h).1 (protect j h).2
  refine ⟨n,d,nt.trans limit,?_,stable s d inv_state frame,by simpa only [ax,by_] using bit,di,doo,frame⟩
  rw [capEq,code];exact run
