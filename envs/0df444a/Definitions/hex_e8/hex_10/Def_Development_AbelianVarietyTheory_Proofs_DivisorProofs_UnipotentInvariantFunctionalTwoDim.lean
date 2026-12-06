-- Prove2me | Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:46:24.965035+00:00
-- url     : https://prove2.me/theorems/e810b9e4-7d5e-54e8-b4b1-4bdcf176a693
-- title:
--   Unipotent Invariant Functional Two Dim
-- statement:
--   Definitions and structural lemmas for Unipotent Invariant Functional Two Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentInvariantFunctionalTwoDim.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.FullRankCoinv.JacReduce
open GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def rtr {n d : ℕ} (M : GL (Fin d) k) :
    (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) k → ℂ) where
  toFun Ψ := fun Y => Ψ (Y * M.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def diffSp (n d : ℕ) (ν : kˣ →* ℂˣ) : Submodule ℂ (Matrix (Fin n) (Fin d) k → ℂ) :=
  Submodule.span ℂ {z | ∃ (g : GL (Fin n) k) (Ψ' : Matrix (Fin n) (Fin d) k → ℂ),
    Ψ' ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) k) ∧ z = lact ν g Ψ' - Ψ'}
end GlobalTheory.FullRankCoinv.JacReduce


