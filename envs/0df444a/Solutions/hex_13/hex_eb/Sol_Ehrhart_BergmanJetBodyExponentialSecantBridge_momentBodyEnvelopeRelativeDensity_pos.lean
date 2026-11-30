-- Prove2me | solution 1 for Ehrhart.BergmanJetBodyExponentialSecantBridge.momentBodyEnvelopeRelativeDensity_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:25.11006+00:00
-- url     : https://prove2.me/submissions/7a9f18be-bca1-42ed-b2d4-f503098be51e

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetBodyExponentialSecantBridge
open Set Function Filter MeasureTheory
open TorusCharacters WeightedTorusHilbert JetEnvelopeSlopeConvergence LogPartitionConvexity
open BergmanJetPartitionEndpoint BergmanJetTorusRightSlopeGibbsBridge
open BergmanJetBodyLogPartitionSharpGrowth
open scoped BigOperators ENNReal Topology
namespace Ehrhart.BergmanJetBodyExponentialSecantBridge
theorem _root_.solution
    {n : ℕ} (K : CenteredBody n)
    (p : LogSpace n) (t : ℝ) (q : LogTorus n) :
    0 < momentBodyEnvelopeRelativeDensity K p t q :=
  Real.exp_pos _
end Ehrhart.BergmanJetBodyExponentialSecantBridge
