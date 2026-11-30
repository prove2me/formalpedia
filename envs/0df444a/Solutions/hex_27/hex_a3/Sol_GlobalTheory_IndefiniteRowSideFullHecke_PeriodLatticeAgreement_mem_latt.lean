-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.mem_latt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:12:57.321456+00:00
-- url     : https://prove2.me/submissions/e523af19-68f4-4b64-88bc-cfe138ac068f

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
theorem _root_.solution {ω₁ τ w : ℂ} : w ∈ latt ω₁ τ ↔ ∃ m n : ℤ, w = ω₁ * ((m : ℂ) + (n : ℂ) * τ) := Iff.rfl
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
