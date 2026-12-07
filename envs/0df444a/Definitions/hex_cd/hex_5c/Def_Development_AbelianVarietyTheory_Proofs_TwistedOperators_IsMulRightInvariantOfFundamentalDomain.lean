-- Prove2me | Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:48:18.390525+00:00
-- url     : https://prove2.me/theorems/cd5c0b4a-2867-58de-b6b7-56c1bb001e8a
-- title:
--   Is Mul Right Invariant Of Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Is Mul Right Invariant Of Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMulRightInvariantOfFundamentalDomain.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
def uniSet (D : D7) (ρ : ℕ) : Set (Matrix (Fin ρ) (Fin ρ) (AE D)) :=
  {M | ∀ i j : Fin ρ, (j < i → M i j = 0) ∧ M i i = 1}
theorem det_of_mem {M : Matrix (Fin ρ) (Fin ρ) (AE D)} (hM : M ∈ uniSet D ρ) : M.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j h => (hM i j).1 h)]
  exact Finset.prod_eq_one fun i _ => (hM i i).2
def toUnit (M : Matrix (Fin ρ) (Fin ρ) (AE D)) (hM : M ∈ uniSet D ρ) : GL (Fin ρ) (AE D) :=
  ⟨M, M.adjugate, by rw [Matrix.mul_adjugate, det_of_mem hM, one_smul],
    by rw [Matrix.adjugate_mul, det_of_mem hM, one_smul]⟩
end GlobalTheory.UnitU
namespace GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
noncomputable def row (u : Matrix (Fin ρ) (Fin ρ) (AE D)) (pick : AE D → D.host.E) (i : Fin ρ) (j : Fin ρ) : D.host.E :=
  if j < i then 0 else if j = i then 1 else
    pick (∑ l : Fin ρ, if h : l < j then incA D (row u pick i l) * u l j else 0)
termination_by j.val
decreasing_by exact h
end GlobalTheory.UnitU


