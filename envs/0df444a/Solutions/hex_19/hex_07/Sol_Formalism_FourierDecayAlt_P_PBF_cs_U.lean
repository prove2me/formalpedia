-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.cs_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:37.775253+00:00
-- url     : https://prove2.me/submissions/3ff43a3c-bf82-424d-b162-306ab0f1e4be

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Theorems.hex_53.hex_ad.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_cs_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (hβ : SesqCls U β) (M : SlopeTestRemainingChoices S (Q.Pr V)) (hM : ∀ a b, ∀ x ∈ U, (M a b).1 x ∈ U)
    (hP : ∀ X : Ix S → V, InU U X → 0 ≤ (pairS β (actP M X) X).re ∧ (pairS β (actP M X) X).im = 0)
    (X X' : Ix S → V) (hX : InU U X) (hX' : InU U X') :
    ‖pairS β (actP M X) X'‖ ^ 2 ≤ (pairS β (actP M X) X).re * (pairS β (actP M X') X').re := by
  let W := Submodule.pi Set.univ (fun _ : Ix S => U)
  let x : W := ⟨X, fun z _ => hX z⟩
  let x' : W := ⟨X', fun z _ => hX' z⟩
  have := Formalism.FourierDecayAlt.P.GramProductIdentities.cs_of_pos (frmU hβ M hM) (fun m => hP m.1 fun z => m.2 z (Set.mem_univ z)) x x'
  exact this
end Formalism.FourierDecayAlt.P.PBF
