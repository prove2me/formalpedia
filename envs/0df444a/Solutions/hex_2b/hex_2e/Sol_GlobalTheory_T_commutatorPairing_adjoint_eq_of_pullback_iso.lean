-- Prove2me | solution 1 for GlobalTheory.T.commutatorPairing_adjoint_eq_of_pullback_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:11:02.871845+00:00
-- url     : https://prove2.me/submissions/caf295ae-c70c-485b-886c-cbdd3a3d2f26

import Mathlib
import Definitions.hex_16.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingAdjointEqOfPullbackIso
import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_48.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingAdjointEqOfPullbackIsoStatement
import Theorems.hex_f4.hex_97.Thm_GlobalTheory_AdjPairing_weilIs_adj_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (P : LB (G2 A).left), IsAbelianScheme A → P.IsLB → ∀ α β : A ⟶ A, IsMonHom α → IsMonHom β → LBIso (P.pull (lift (fst A A ≫ α) (snd A A)).left) (P.pull (lift (fst A A) (snd A A ≫ β)).left) → ∀ (n : ℤ) (T : Over S) (a b : T ⟶ A) (c c' : Γ(T.left, ⊤)ˣ), Out.WeilIs (G2 A) P n (lift (a ≫ α) 1) (lift 1 b) c → Out.WeilIs (G2 A) P n (lift a 1) (lift 1 (b ≫ β)) c' → c = c' := by
  first | (exact @GlobalTheory.AdjPairing.weilIs_adj_eq) | (exact GlobalTheory.AdjPairing.weilIs_adj_eq) | (intros; apply GlobalTheory.AdjPairing.weilIs_adj_eq  <;> assumption)
end _root_.GlobalTheory.T
