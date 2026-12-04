-- Prove2me | solution 1 for GlobalTheory.T.mem_span_restrictionLattice_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:40.721668+00:00
-- url     : https://prove2.me/submissions/bc6af73e-0a36-45f6-b21d-d4c7900b48ce

import Mathlib
import Definitions.hex_9d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRestrictionLatticeColumns
import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_9b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRestrictionLatticeColumnsStatement
import Theorems.hex_b5.hex_67.Thm_GlobalTheory_PMon_ResR_mem_span_colv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ), 0 < r → ∀ (ω : Fin r → ↥(MaximalUnramifiedExtension l)), (∀ k, fr l r (ω k) = ω k) → ∀ (hdet : (frobMat ω).det ≠ 0) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR) (x y : Fin r × n) (A₀ : GL (n × Fin r) P.R.B), (∀ i j, P.φB ((A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B) i j) = (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B) i j) → ∀ W₀ : GL (n × Fin r) P.R.BdR, UnitM P W₀ → (A₀ : Matrix (n × Fin r) (n × Fin r) P.R.B).map (ev P 0) = (U0 P ω hdet U : Matrix (n × Fin r) (n × Fin r) P.R.BdR) * Matrix.diagonal (fun j : n × Fin r => tz P (eps x y (j.2, j.1))) * (W₀ : Matrix (n × Fin r) (n × Fin r) P.R.BdR) → ∀ a : n → P.R.B, LatC P U x y a → a ∈ Submodule.span ℚ_[l] (Set.range (colv P ω A₀)) := by
  first | exact @GlobalTheory.PMon.ResR.mem_span_colv | exact GlobalTheory.PMon.ResR.mem_span_colv | (intros; apply GlobalTheory.PMon.ResR.mem_span_colv <;> assumption)
end _root_.GlobalTheory.T
