-- Prove2me | solution 2 for HermitekLEAN.qkn_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:39.567791+00:00
-- url     : https://prove2.me/submissions/73de6c29-986a-48b4-b1e2-79f6c25755c8

module
public import Definitions.hex_63.hex_7b.Def_LeanPool_PhaseRetrieval_FourierParseval
public import Definitions.hex_6c.hex_78.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite_Definitions
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Gamma
public import Definitions.hex_8e.hex_0a.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermitek_TrueLevelBasis
set_option autoImplicit true
@[expose] public section
public section
open Complex MeasureTheory Real Finset
open scoped BigOperators Topology
noncomputable section
open HermitekLEAN
theorem solution :
    ∀ {k n : ℕ} {r : ℝ}, star (qkn k n r : ℂ) = (qkn k n r : ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
