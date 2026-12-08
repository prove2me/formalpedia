-- Prove2me | solution 3 for pullbackLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:56.325334+00:00
-- url     : https://prove2.me/submissions/fb72bd89-4fdb-42f9-a4d6-c43cb2e292fe

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem solution (Ω : Set ℂ) (Φ : ℂ → ℂ) (u : ℂ → ℝ) :
    pullbackLin Ω Φ u = Ω.indicator (fun z => u (Φ z)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pullbackLin; try unfold indicator; first | rfl | simp_all | ring | omega | grind | aesop)
