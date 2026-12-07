-- Prove2me | solution 1 for GlobalTheory.T.finite_pushforward_euler_char_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:44:57.404739+00:00
-- url     : https://prove2.me/submissions/4b0fe11f-82d8-4695-8c20-ed6dfe4e1a5f

import Mathlib
import Definitions.hex_ba.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwist
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_a1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwistStatement
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_PushTwistChi_eventually_isFiniteQC_and_chi_pushforward_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (T T' : Scheme.{0}) [Algebra k Γ(T, ⊤)] [Algebra k Γ(T', ⊤)], IsProjSurface k T → IsProjSurface k T' → ∀ (ρ : T' ⟶ T), ρ ≫ strHom k T = strHom k T' → ∀ (L : LB T'), IsAmpleLB L → ∀ (H : T'.Modules), QCoh.IsFiniteQC H → ∀ᶠ n in atTop, QCoh.IsFiniteQC ((Scheme.Modules.pushforward ρ).obj (twist H (lbPow L n))) ∧ chi k ((Scheme.Modules.pushforward ρ).obj (twist H (lbPow L n))) = chi k (twist H (lbPow L n)) := by
  first | exact @GlobalTheory.PushTwistChi.eventually_isFiniteQC_and_chi_pushforward_twist | exact GlobalTheory.PushTwistChi.eventually_isFiniteQC_and_chi_pushforward_twist | (intros; apply GlobalTheory.PushTwistChi.eventually_isFiniteQC_and_chi_pushforward_twist <;> assumption)
end _root_.GlobalTheory.T
