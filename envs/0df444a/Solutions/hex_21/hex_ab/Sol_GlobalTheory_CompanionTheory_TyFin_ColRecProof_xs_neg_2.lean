-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:21.411816+00:00
-- url     : https://prove2.me/submissions/36400367-cf88-4e8a-a5ea-ea52834e681e

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem solution {N : ℕ} (b k : Fin N) (hbk : b ≠ k) (s : K) : xs b k hbk (-s) = (xs b k hbk s)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
