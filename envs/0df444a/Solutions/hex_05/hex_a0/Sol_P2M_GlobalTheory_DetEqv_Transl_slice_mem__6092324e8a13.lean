-- Prove2me | solution 1 for P2M_GlobalTheory_DetEqv_Transl_slice_mem__6092324e8a13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:30.625701+00:00
-- url     : https://prove2.me/submissions/2aaf6e47-12b0-4a6f-9d74-791ec116235f

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_DetEqv_Transl_mem_SB_of_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
omit [AddCommGroup A]
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution {G : A × Z → ℂ} (hG : G ∈ SB (A × Z)) (c : A) : (fun z => G (c, z)) ∈ SB Z :=
  mem_SB_of_compact (hG.1.comp_continuous (by fun_prop)) (hG.2.image continuous_snd) fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz ⟨(c, z), h, rfl⟩
end GlobalTheory.DetEqv.Transl
