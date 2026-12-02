-- Prove2me | solution 1 for KKP.connected_counterexample_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:07:30.639236+00:00
-- url     : https://prove2.me/submissions/84fb89e7-07ee-4a10-b7ea-2d56e9b9f78f

module
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Definitions.hex_a8.hex_e6.Def_KKPSpectral_Solution
public import Theorems.hex_3e.hex_bd.Thm_KKPSpectral_BN_F_adjMatrix_eq
public import Theorems.hex_dc.hex_85.Thm_KKP_bridgeGraph_connected
public import Theorems.hex_b8.hex_a9.Thm_KKP_bridgeGraph_edge_count
public import Theorems.hex_c8.hex_24.Thm_KKP_bridgeGraph_free
public import Theorems.hex_64.hex_86.Thm_KKP_bridgeGraph_noncomplete
public import Theorems.hex_c9.hex_6a.Thm_KKP_bridgeGraph_ordered_excess
public import Theorems.hex_3a.hex_90.Thm_KKP_bridgeGraph_spectral_gap
public import Theorems.hex_c6.hex_dc.Thm_KKP_forbidden_chromaticNumber
public import Theorems.hex_a7.hex_16.Thm_KKP_forbidden_color_critical


set_option autoImplicit true
@[expose] public section
public section
open KKP
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    forbiddenGraph.chromaticNumber = 4 ∧
      (∃ i j : Fin 5, forbiddenGraph.Adj i j ∧
        (forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < forbiddenGraph.chromaticNumber) ∧
      (bridgeGraph s).Connected ∧ forbiddenGraph.Free (bridgeGraph s) ∧
      (bridgeGraph s).edgeFinset.card = 3 * s ^ 2 + 7 ∧
      (656 * (s : ℝ) ^ 2 - 1366 * (s : ℝ) + 62) /
          (3 * (37 * (s : ℝ) - 1) ^ 2) ≤
        BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 -
          (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) ∧
      (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
        BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 := by
  refine ⟨forbidden_chromaticNumber, forbidden_color_critical,
    bridgeGraph_connected s (by omega), bridgeGraph_free s, bridgeGraph_edge_count s (by omega),
    ?_, bridgeGraph_ordered_excess s hs⟩
  have h := bridgeGraph_spectral_gap s hs
  rwa [BN.F_adjMatrix_eq (bridgeGraph s) (bridgeGraph_noncomplete s hs)] at h
end KKP
