-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_congr__baa97c1bc6f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:15:30.008051+00:00
-- url     : https://prove2.me/submissions/67bb4dfa-15d3-448a-80eb-7528ed5acda1

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_3d.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_mem__6cc3a09cef84
import Theorems.hex_f7.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {x y : GL (Fin n) F}
    (h : x ∈ unitGL (n := Fin n) F ↔ y ∈ unitGL (n := Fin n) F) :
    unitFn (n := Fin n) F x = unitFn (n := Fin n) F y := by
  by_cases hx : x ∈ unitGL (n := Fin n) F
  · rw [unitFn_of_mem' hx, unitFn_of_mem' (h.1 hx)]
  · rw [unitFn_of_notMem' hx, unitFn_of_notMem' (fun hy => hx (h.2 hy))]
end GlobalTheory.CompanionTheory.UnitFL
