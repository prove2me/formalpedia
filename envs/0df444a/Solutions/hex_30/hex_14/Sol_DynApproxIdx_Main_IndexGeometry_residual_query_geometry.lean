-- Prove2me | solution 1 for DynApproxIdx.Main.IndexGeometry.residual_query_geometry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:29:39.451625+00:00
-- url     : https://prove2.me/submissions/4a26b226-45f3-461b-b654-1889a94b0bac

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

theorem solution (k t m : ℕ) (κ : QKind) (h : directCount k t m κ = none) :
    k < m ∧ m ≤ t + k := by
  cases κ <;> simp only [directCount] at h ⊢ <;> split_ifs at h <;> simp_all <;> omega
