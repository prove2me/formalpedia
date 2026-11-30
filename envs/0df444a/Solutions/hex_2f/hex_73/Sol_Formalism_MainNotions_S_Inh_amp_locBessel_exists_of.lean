-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_locBessel_exists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:54:08.492046+00:00
-- url     : https://prove2.me/submissions/8fd5ff4b-3099-4e76-9c7e-e2d0bc1d910f

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {k r : ℕ} (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (z z' : Fin (2 * r + k + 1) → ℂ) (u u' : Fin k → ℝ) (c : ℂ) (κN : ℝ≥0∞) (hlam : IsHCParam lam)
    (hz : inWb k r z ∧ 0 < Tz k r z) (hz' : inWb k r z' ∧ 0 < Tz k r z')
    (hσ : amp_HDS k r ε lam) (hπ : amp_HType k r z u) (hπ' : amp_HType k r z' u')
    (hW : amp_HHaarW k r z) (hW' : amp_HHaarW k r z') :
    ∃ L : LocBessel k r, L.ε = ε ∧ L.lam = lam ∧ L.z = z ∧ L.z' = z' ∧ L.u = u ∧ L.u' = u' ∧ L.c = c ∧ L.κN = κN := by
  obtain ⟨Hs, i1, i2, i3, σ, hσ1⟩ := hσ
  obtain ⟨Wp, j1, j2, j3, π, hπ1⟩ := hπ
  obtain ⟨Wq, l1, l2, l3, π', hπ2⟩ := hπ'
  obtain ⟨μW, hμW⟩ := hW
  obtain ⟨μW', hμW'⟩ := hW'
  exact ⟨{ ε := ε, lam := lam, hlam := hlam, z := z, z' := z', hz := hz, hz' := hz', u := u, u' := u', Hs := Hs, hsN := i1, hsI := i2, hsC := i3, σ := σ, hσ := hσ1, Wp := Wp, wpN := j1, wpI := j2, wpF := j3, π := π, hπ := hπ1, Wq := Wq, wqN := l1, wqI := l2, wqF := l3, π' := π', hπ' := hπ2, c := c, μW := μW, μW' := μW', hμW := hμW, hμW' := hμW', κN := κN }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.MainNotions.S.Inh
