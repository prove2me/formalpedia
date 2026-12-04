-- Prove2me | Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:50:12.465482+00:00
-- url     : https://prove2.me/theorems/987104fd-c37e-5251-9c59-b6fd644cffdb
-- title:
--   Cyclotomic Frobenius System Continuation Open Disc
-- statement:
--   Definitions and structural lemmas for Cyclotomic Frobenius System Continuation Open Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.Cyc.Cont
section Bound
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def Bd (r c : ℝ) (a : K⟦X⟧) : Prop := ∀ k, ‖coeff k a‖ * r ^ k ≤ c
end Bound
variable (l : ℕ) [hl : Fact l.Prime]
variable (LL : FinExt l)
end GlobalTheory.Cyc.Cont
namespace GlobalTheory.Cyc
open Cont
end GlobalTheory.Cyc


