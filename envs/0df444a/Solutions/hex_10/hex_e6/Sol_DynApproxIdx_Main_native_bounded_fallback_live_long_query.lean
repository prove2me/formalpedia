-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_live_long_query
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:18:02.041505+00:00
-- url     : https://prove2.me/submissions/54311807-3793-4abf-9eaf-3737c9f3f8ba

import Definitions.hex_63.hex_03.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongQuery
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_25.hex_2b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_long_keep_bare

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLiveLongQuery
open DynApproxIdx.Main.NativeBoundedFallbackInputFromLive
open DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeepBare
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeBoundedFallbackLiveLongQuery.Spec := by
  intro R U inv B top k t L old T P tail κ s u live topInv lenK letters pLen kFit rootFit
    uIn u0 u4 u5 u6 heap long
  have readInput := native_bounded_fallback_input_from_live R U inv B top k t L old T P tail κ s u
    live topInv lenK letters pLen kFit rootFit uIn u0 u4 u5 u6 heap
  exact native_bounded_fallback_query_long_keep_bare R base (pattern U inv) (snapshot U inv)
    (scratch U inv) (s.mem FixedScaleController.directory) inv k T.length P T tail κ u
    readInput rfl long
