-- Prove2me | solution 1 for ThreeFlow.three_flow_of_six_edge_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:54:58.691719+00:00
-- url     : https://prove2.me/submissions/45fe0e0c-e04a-4898-8bf4-259f3a4a18c4

module
public import Mathlib
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Definitions.hex_2a.hex_8f.Def_ThreeFlowLib_ThreeFlowLTWZ
public import Definitions.hex_fa.hex_19.Def_ThreeFlowLib_ThreeFlow
public import Theorems.hex_da.hex_11.Thm_SixFlow_Tutte_lift
public import Theorems.hex_fc.hex_91.Thm_ThreeFlow_ltwz
public import Theorems.hex_03.hex_d7.Thm_ThreeFlow_zmod3_flow_of_LTWZ


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ThreeFlow
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace ThreeFlow
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ℤ, IsNowhereZeroFlow G 3 φ := by
  obtain ⟨φ, ha, hn, hc⟩ := zmod3_flow_of_LTWZ G (ltwz (Option V) G.Dart) hG
  obtain ⟨ψ, hψ, -⟩ := SixFlow.Tutte.lift (by norm_num) φ ha hn hc
  exact ⟨ψ, hψ⟩
end ThreeFlow
