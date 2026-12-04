-- Prove2me | Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:41:01.204863+00:00
-- url     : https://prove2.me/theorems/4aa26dc1-2419-5524-9fdc-3dbcd7b70dd9
-- title:
--   Exists Invariant Basis
-- statement:
--   Definitions and structural lemmas for Exists Invariant Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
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
namespace GlobalTheory.Cyc.InvBasis
section Formal
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (G : Matrix ι ι K⟦X⟧)
end Formal
section Bound
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (G : Matrix ι ι K⟦X⟧)
end Bound
end GlobalTheory.Cyc.InvBasis
namespace GlobalTheory.Cyc
open InvBasis
end GlobalTheory.Cyc


