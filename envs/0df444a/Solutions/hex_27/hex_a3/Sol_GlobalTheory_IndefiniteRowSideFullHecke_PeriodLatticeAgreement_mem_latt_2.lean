-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_latt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:53.232506+00:00
-- url     : https://prove2.me/submissions/844d4728-ae9e-4f19-a14b-56b44d5a940f

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open Formalism.MainNotions.TaylorLogMetric
open scoped UpperHalfPlane
theorem solution {ω₁ τ w : ℂ} : w ∈ latt ω₁ τ ↔ ∃ m n : ℤ, w = ω₁ * ((m : ℂ) + (n : ℂ) * τ) := by 
  exact Iff.rfl
