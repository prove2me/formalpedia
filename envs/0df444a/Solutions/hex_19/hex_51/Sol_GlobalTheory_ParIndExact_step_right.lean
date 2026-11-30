-- Prove2me | solution 1 for GlobalTheory.ParIndExact.step_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:01.794855+00:00
-- url     : https://prove2.me/submissions/573dfa41-6041-4dc6-a207-f72827e43b88

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_37.hex_1b.Thm_GlobalTheory_ParIndExact_subQuot_exact
import Theorems.hex_af.hex_09.Thm_GlobalTheory_ParIndExact_extTensor_exact_right
import Theorems.hex_00.hex_eb.Thm_P2M_GlobalTheory_ParIndExact_ind__dichotomy_1a0171661784

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParIndExact
theorem _root_.solution {r t : ℕ} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin (r + t)) k) U)
    (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W)
    (hπ : π.IsIrreducible) {S M T : Subrepresentation B} (hTM : T ≤ M) (hMS : M ≤ S)
    (h : IsSubquotient π (prod₂ A (subQuot S T))) :
    IsSubquotient π (prod₂ A (subQuot M T)) ∨ IsSubquotient π (prod₂ A (subQuot S M)) := by
  obtain ⟨ι, p, hι, hp, hpι, hex⟩ := subQuot_exact (ρ := B) hTM hMS
  obtain ⟨ι', p', hι', hex'⟩ := extTensor_exact_right (F := ℂ) (G := GL (Fin r) k) (H := GL (Fin t) k) A ι p hι hp hpι hex
  exact ind₂_dichotomy _ ι' p' hι' hex' hπ h
end GlobalTheory.ParIndExact
