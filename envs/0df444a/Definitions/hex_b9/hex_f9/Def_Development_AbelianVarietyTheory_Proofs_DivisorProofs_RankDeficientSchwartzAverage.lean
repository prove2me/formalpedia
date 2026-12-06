-- Prove2me | Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:49:27.364734+00:00
-- url     : https://prove2.me/theorems/b9f9129c-534d-5d64-ae9e-5a5f1e9ccbb2
-- title:
--   Rank Deficient Schwartz Average
-- statement:
--   Definitions and structural lemmas for Rank Deficient Schwartz Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
namespace GlobalTheory.TorusSupportAvg
section Generic
variable {K V Ω : Type} [AddCommGroup K] [AddCommGroup V]
def IsCharAvg (ψ : AddChar K ℂ) (G : V →+ (Ω → K)) (h : Ω → ℂ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℂ) (w : Fin N → V), ∑ m, a m = 1 ∧ ∀ Y, ∑ m, a m * ψ (G (w m) Y) = h Y
end Generic
def killPoly (Z : Finset ℂ) : Polynomial ℂ :=
  ∏ ζ ∈ Z.filter (· ≠ 1), (Polynomial.C (1 - ζ)⁻¹ * (Polynomial.X - Polynomial.C ζ))
end GlobalTheory.TorusSupportAvg
namespace GlobalTheory.TorusSupportAvg
end GlobalTheory.TorusSupportAvg


