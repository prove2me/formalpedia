-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitDict.whitChar_eq_psiN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:22:38.870408+00:00
-- url     : https://prove2.me/submissions/93d4af11-96f8-4cb9-89fa-e17923478d64

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Theorems.hex_47.hex_62.Thm_GlobalTheory_CompanionTheory_WhitDict_sum_filter_superdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitDict
namespace GlobalTheory.CompanionTheory.WhitDict
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (n : ℕ) (u : unipB k (Fin n)), ((whitChar ψ n u : ℂˣ) : ℂ) = GroundTheory.Automorphic.Whittaker.psiN (Circle.coeHom.compAddChar ψ) (u : GL (Fin n) k) := by
  intro k _ _ _ _ ψ n u
  change ((Circle.toUnits (ψ (∑ p : Fin n × Fin n with (p.2 : ℕ) = p.1 + 1, (u : GL (Fin n) k).val p.1 p.2)) : ℂˣ) : ℂ) = _
  rw [sum_filter_superdiag]
  rfl
end GlobalTheory.CompanionTheory.WhitDict
