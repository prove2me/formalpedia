-- Prove2me | Definitions.hex_53.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_CechLevelIso
-- name    : Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_CechLevelIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:45:36.990273+00:00
-- url     : https://prove2.me/theorems/5383e81e-fbc0-596c-929c-3b64854825f3
-- title:
--   Cech Level Iso
-- statement:
--   Definitions and structural lemmas for Cech Level Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/CechLevelIso.lean

import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
namespace LateralTheory.E.LevelsPf.Tp
def tp {D E : CommRingCat.{0}} (e : D ⟶ E) : ℕ → Σ C : CommRingCat.{0}, (D ⟶ C)
  | 0 => ⟨E, e⟩
  | p + 1 => ⟨pushout (tp e p).2 e, (tp e p).2 ≫ pushout.inl _ _⟩
def CechLevelIso : Prop := ∀ (p : ℕ) {D E Y' Y'' : CommRingCat.{0}} (e : D ⟶ E) (φ' : D ⟶ Y') (u : Y' ⟶ Y'') (φ'' : E ⟶ Y'')
    (hpo : IsPushout φ' e u φ''),
    Nonempty (Arrow.mk ((Arrow.mapCechNerve (sq e φ' u φ'' hpo.w)).app (op (SimplexCategory.mk p))) ≅
      Arrow.mk (yoneda.map (Spec.map (pushout.inr φ' (tp e p).2))))
end LateralTheory.E.LevelsPf.Tp


