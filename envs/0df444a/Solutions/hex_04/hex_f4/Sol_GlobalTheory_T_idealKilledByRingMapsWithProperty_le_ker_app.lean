-- Prove2me | solution 1 for GlobalTheory.T.idealKilledByRingMapsWithProperty_le_ker_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:06.87631+00:00
-- url     : https://prove2.me/submissions/c48fa6e5-d65a-45e1-ab04-485427bec0bd

import Mathlib
import Definitions.hex_b7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealKilledByRingMapsWithPropertyLeKerApp
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsKillIdeal
import Definitions.hex_09.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealKilledByRingMapsWithPropertyLeKerAppStatement
import Theorems.hex_c8.hex_8e.Thm_GlobalTheory_PtClosed_killIdeal_le_ker_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PtClosed
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (P : ∀ (R' : Type) [CommRing R'], (Sp R' ⟶ S) → Prop),
  (∀ (R' : Type) [CommRing R'] (R'' : Type) [CommRing R''] (g : R' →+* R'') (x : Sp R' ⟶ S),
    P R' x → P R'' (spMap g ≫ x)) →
  ∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ S), P R' x →
    ∀ (V : S.Opens) (hV : IsAffineOpen V), killIdeal (ptQ P V hV) ≤ RingHom.ker (x.app V).hom := by
  first | exact @GlobalTheory.PtClosed.killIdeal_le_ker_app | exact GlobalTheory.PtClosed.killIdeal_le_ker_app | (intros; apply GlobalTheory.PtClosed.killIdeal_le_ker_app; all_goals assumption)
end _root_.GlobalTheory.T
