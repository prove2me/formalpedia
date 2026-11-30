-- Prove2me | Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
-- name    : Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:23:50.230133+00:00
-- url     : https://prove2.me/theorems/579ec769-142e-59dc-aa55-47785d05567e
-- title:
--   Fibre Eqv Pf
-- statement:
--   Definitions and structural lemmas for Fibre Eqv Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibreEqvPf.lean

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf LateralTheory.E.FibStalkPf
namespace LateralTheory.E.FibreEqvPf
def StalkFib : Prop := Hyp → HZero → AICAcyc → ∀ (q : ℕ) (i : ℤ) {Z S : Scheme.{0}} (c : Z ⟶ S) [QuasiCompact c]
  [QuasiSeparated c] [IsDominant c], AICSch Z → AICSch S → ∀ x : S, IsUnit (q : S.presheaf.stalk x) →
  Eqv _ (sch.map (pullback.snd c (S.fromSpecStalk x))) (tw q i)
end LateralTheory.E.FibreEqvPf
namespace LateralTheory.E.FibreEqvPf
def BaseAIC : Prop := ∀ {Z S : Scheme.{0}} (c : Z ⟶ S) [QuasiCompact c] [QuasiSeparated c] [IsDominant c],
  AICSch Z → AICSch S → ∀ x : S, AICSch (pullback c (S.fromSpecStalk x))
def StalkAIC : Prop := ∀ (S : Scheme.{0}), AICSch S → ∀ x : S, AICSch (Spec (S.presheaf.stalk x))
end LateralTheory.E.FibreEqvPf
namespace LateralTheory.E.FibreEqvPf
def StalkAICRing : Prop := ∀ (S : Scheme.{0}), AICSch S → ∀ x : S, AIC (S.presheaf.stalk x)
def SpecAIC : Prop := ∀ (B : CommRingCat.{0}), IsDomain B → AIC B → AICSch (Spec B)
end LateralTheory.E.FibreEqvPf


