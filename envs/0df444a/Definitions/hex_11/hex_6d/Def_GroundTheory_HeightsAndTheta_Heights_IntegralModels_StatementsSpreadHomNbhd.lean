-- Prove2me | Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:25:42.639061+00:00
-- url     : https://prove2.me/theorems/116d4064-1270-5b36-87d3-5a70ca210173
-- title:
--   Statements Spread Hom Nbhd
-- statement:
--   Definitions and structural lemmas for Statements Spread Hom Nbhd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/StatementsSpreadHomNbhd.lean

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}}
@[reassoc (attr := simp)]
lemma toOpen_homOfLE (f : X ⟶ SpecZ) (R : Type) [CommRing R] (W : X.Opens)
    (hW : Set.range (baseChangeMap f R) ⊆ Set.range W.ι) {m : ℤ} (hm : IsUnit (m : R))
    (h : W ≤ invOpen f m) : toOpen f R W hW ≫ X.homOfLE h = toInvOpen f R m hm := by
  rw [← cancel_mono (invOpen f m).ι]
  simp [Scheme.homOfLE_ι, toOpen, IsOpenImmersion.lift_fac]
def SpreadHomNbhd.Statement : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ SpecZ) [LocallyOfFiniteType f] [QuasiCompact f] (a : ℕ) (ha : 0 < a)
    (F G : (invOpen f a : Scheme.{0}).Modules), IsVectorBundle F → IsVectorBundle G →
    ∀ φ : (Scheme.Modules.pullback (toInvOpen f ℚ a (isUnit_intCast_rat a (by exact_mod_cast ha.ne')))).obj F ⟶
      (Scheme.Modules.pullback (toInvOpen f ℚ a (isUnit_intCast_rat a (by exact_mod_cast ha.ne')))).obj G,
    ∃ (W : X.Opens) (hWa : W ≤ invOpen f a) (hW : Set.range (baseChangeMap f ℚ) ⊆ Set.range W.ι)
      (ψ : (Scheme.Modules.pullback (X.homOfLE hWa)).obj F ⟶
        (Scheme.Modules.pullback (X.homOfLE hWa)).obj G),
      pullbackHomAlong (toOpen_homOfLE f ℚ W hW
        (isUnit_intCast_rat a (by exact_mod_cast ha.ne')) hWa) ψ = φ
end
end GroundTheory.Heights₂.Heights.Model


