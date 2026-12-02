-- Prove2me | Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
-- name    : Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:39:54.084441+00:00
-- url     : https://prove2.me/theorems/7f0fb6cf-f127-5fd5-94f0-91dc6eccb4b5
-- title:
--   Tate Twist Section Constant On Points Of Tw Loc Pt Cov
-- statement:
--   Definitions and structural lemmas for Tate Twist Section Constant On Points Of Tw Loc Pt Cov, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.EtaleTrace
def ConnLoc : Prop := ∀ {X : Scheme.{0}}, ConnectedSpace X → ∀ (P Q : ∀ V : Scheme.{0}, (V ⟶ X) → Prop),
  (∀ (V W : Scheme.{0}) (g : V ⟶ X) (h : W ⟶ V), P V g → P W (h ≫ g)) →
  (∀ (V W : Scheme.{0}) (g : V ⟶ X) (h : W ⟶ V), Q V g → Q W (h ≫ g)) →
  (∀ (V : Scheme.{0}) (g : V ⟶ X), IsEmpty V → P V g ∧ Q V g) →
  (∀ (V : Scheme.{0}) (g : V ⟶ X), P V g → Q V g → IsEmpty V) →
  Loc X (fun V g => P V g ∨ Q V g) → Loc X P ∨ Loc X Q
def PtLift : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] {X : Scheme.{0}} (z : S k ⟶ X)
  (R : ∀ V : Scheme.{0}, (V ⟶ X) → Prop), Loc X R →
    ∃ (V : Scheme.{0}) (g : V ⟶ X) (w : S k ⟶ V), R V g ∧ w ≫ g = z
end LateralTheory.EtaleTrace


