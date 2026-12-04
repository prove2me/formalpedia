-- Prove2me | solution 1 for GlobalTheory.Cyc.InvBasis.apply_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:54:29.081771+00:00
-- url     : https://prove2.me/submissions/1bbd6d43-0b8c-448b-bfd6-d1335e76f46b

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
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
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (G : Matrix ι ι K⟦X⟧)
omit [DecidableEq ι]
namespace GlobalTheory.Cyc.InvBasis
theorem _root_.solution (x : K) : γ (C x) = C x := γ.commutes x
end GlobalTheory.Cyc.InvBasis
