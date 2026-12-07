-- Prove2me | solution 1 for GlobalTheory.FrobChainSeries.dvd_of_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:50:50.673644+00:00
-- url     : https://prove2.me/submissions/48ab1ac7-abb2-4773-bfde-ae9baa5b3278

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobChainSeries
open Finset
variable {A R : Type*} [CommRing A] [CommRing R]
namespace GlobalTheory.FrobChainSeries
theorem _root_.solution (w L : A) (b : ℕ → A) (hL : ∀ n, L - ∑ i ∈ range n, w ^ i * b i ∈ Ideal.span {w ^ n})
    (M : ℕ) : w ^ M ∣ L - ∑ j ∈ range M, b j * w ^ j := by
  have h := Ideal.mem_span_singleton.1 (hL M)
  rwa [Finset.sum_congr rfl (fun i _ => mul_comm (w ^ i) (b i))] at h
end GlobalTheory.FrobChainSeries
