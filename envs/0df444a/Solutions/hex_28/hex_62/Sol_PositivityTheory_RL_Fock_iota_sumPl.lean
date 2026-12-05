-- Prove2me | solution 1 for PositivityTheory.RL.Fock.iota_sumPl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:55:47.906181+00:00
-- url     : https://prove2.me/submissions/429791d6-ce77-4998-802e-f3fc2a816c56

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_d7.hex_f9.Thm_PositivityTheory_RL_Fock_heisOp_eq
import Theorems.hex_81.hex_e4.Thm_PositivityTheory_RL_Fock_iota_hop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {P Q R S : ℕ}
theorem solution (c : InfinitePlace F → Matrix (Ix P Q) (Ix R S) ℂ) (T : Tens F P Q R S) :
    iota (InfinitePlace F) (Ln P Q R S) (sumPl (fun w => heisOp (c w)) T) =
      hop (tw c) (iota (InfinitePlace F) (Ln P Q R S) T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r p =>
    rw [map_smul, map_smul, map_smul, map_smul, ← iota_hop, sumPl, LinearMap.sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [atPl, PiTensorProduct.map_tprod, heisOp_eq]
    congr 2
    funext w'
    by_cases h : w' = w
    · subst h
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]
