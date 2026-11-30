-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:39.54075+00:00
-- url     : https://prove2.me/submissions/490246e7-791b-4988-a6fb-47c0798bd6ab

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
namespace GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
theorem _root_.solution (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (n : ℕ)
    (A : Matrix (Fin N') (Fin N) D.host.E) : GoodLift D lam cc δ L L' 1 n A ↔ AdmLift D lam cc δ L L' n A :=
  ⟨fun h => h.1, fun h => ⟨h, h.1.imp fun _ hk => ⟨_, hk, (one_nsmul _).symm⟩⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
