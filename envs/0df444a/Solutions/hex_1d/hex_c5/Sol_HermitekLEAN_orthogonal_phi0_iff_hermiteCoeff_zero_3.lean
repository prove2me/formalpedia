-- Prove2me | solution 3 for HermitekLEAN.orthogonal_phi0_iff_hermiteCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:30.532345+00:00
-- url     : https://prove2.me/submissions/794ecfad-fada-4413-8a7c-1ab53a2c18f6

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
    ∀ {k : ℕ} {G : ℂ → ℂ},
      weightedInner G (phi0 k) = 0 ↔ hermiteCoeff k G 0 = 0 := by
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
  | (try unfold weightedInner; try unfold phi0; first | rfl | simp_all | ring | omega | grind | aesop)
