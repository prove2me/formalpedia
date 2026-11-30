-- Prove2me | solution 1 for GlobalTheory.TopSteps.cocExtRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:26.41472+00:00
-- url     : https://prove2.me/submissions/569fe4dd-2dd9-4ad5-9f7a-d7cbcbb86e9d

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps
namespace GlobalTheory.TopSteps
theorem _root_.solution {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Representation k G V) (Z : G → W →ₗ[k] V) (h1 : ∀ w, Z 1 w = 0)
    (hm : ∀ σ τ w, Z (σ * τ) w = ρ σ (Z τ w) + Z σ w) (σ : G) (x : V × W) :
    cocExtRep ρ Z h1 hm σ x = (ρ σ x.1 + Z σ x.2, x.2) := rfl
end GlobalTheory.TopSteps
