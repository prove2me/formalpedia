-- Prove2me | solution 1 for GlobalTheory.AdSpan.reframe_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:14:27.780213+00:00
-- url     : https://prove2.me/submissions/c4683a8d-b85a-423c-ab87-a713d1bfbfb3

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceInverseGramConjSmulEq
import Definitions.hex_67.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameChangeWeakWeilRepresentation
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_AdSpan_omRe_reF
import Theorems.hex_36.hex_2b.Thm_GlobalTheory_AdSpan_isWeak_omRe
import Theorems.hex_d3.hex_80.Thm_GlobalTheory_AdSpan_contT_omRe
import Theorems.hex_51.hex_bc.Thm_GlobalTheory_AdSpan_reGrp_mem_GinfC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan
variable {D : D7} (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
namespace GlobalTheory.AdSpan
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V),
    ∃ e : GA D (reS S b) ≃* GA D S, (∀ h, e h ∈ GinfC S ↔ h ∈ GinfC (reS S b)) ∧
      ∀ (ψ : AddChar (AF D.host.F) ℂ) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)),
        IsWeak ψ S T om → ContT ψ om →
        ∃ om' : GA D (reS S b) × GA D T →* Module.End ℂ (WO (reS S b) T → ℂ),
          IsWeak ψ (reS S b) T om' ∧ ContT ψ om' ∧
            ∀ h g f, om' (h, g) (reF S T b f) = reF S T b (om (e h, g) f) := by
  intro D S T b
  exact ⟨reGrp S b, reGrp_mem_GinfC S b, fun ψ om hom hc =>
    ⟨omRe S T b om, isWeak_omRe S T b ψ om hom, contT_omRe S T b ψ om hc, fun h g f => omRe_reF S T b om h g f⟩⟩
end GlobalTheory.AdSpan
