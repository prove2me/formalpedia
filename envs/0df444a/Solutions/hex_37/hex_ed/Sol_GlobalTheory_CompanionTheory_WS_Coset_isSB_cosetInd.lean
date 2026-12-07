-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.Coset.isSB_cosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:30.177768+00:00
-- url     : https://prove2.me/submissions/f799a852-b0ce-4550-b966-c54336e37eb9

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_c7.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorSchwartzBruhat
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Coset
namespace GlobalTheory.CompanionTheory.WS.Coset
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (n : ℤ) (x : F × F), GlobalTheory.CompanionTheory.WS.IsSB (GlobalTheory.CompanionTheory.WS.cosetInd n x) := by
  intro F _ _ _ _ _ _ n x
  have hB : IsClopen (valBall F n : Set F) :=
    ⟨AddSubgroup.isClosed_of_isOpen _ (isOpen_valBall n), isOpen_valBall n⟩
  have hP : IsClopen ((valBall F n : Set F) ×ˢ (valBall F n : Set F)) := hB.prod hB
  have hS : {v : F × F | v - x ∈ Ln F n} =
      (fun v : F × F => v - x) ⁻¹' ((valBall F n : Set F) ×ˢ (valBall F n : Set F)) := rfl
  have hC : IsClopen {v : F × F | v - x ∈ Ln F n} := by
    rw [hS]
    exact hP.preimage (continuous_id.sub continuous_const)
  have hK : IsCompact {v : F × F | v - x ∈ Ln F n} := by
    rw [hS]
    exact (Homeomorph.subRight x).isCompact_preimage.2
      ((isCompact_valBall n).prod (isCompact_valBall n))
  refine ⟨?_, ?_⟩
  · exact (LocallyConstant.indicator (1 : LocallyConstant (F × F) ℂ) hC).isLocallyConstant
  · exact HasCompactSupport.intro hK fun v hv => Set.indicator_of_notMem hv _
end GlobalTheory.CompanionTheory.WS.Coset
