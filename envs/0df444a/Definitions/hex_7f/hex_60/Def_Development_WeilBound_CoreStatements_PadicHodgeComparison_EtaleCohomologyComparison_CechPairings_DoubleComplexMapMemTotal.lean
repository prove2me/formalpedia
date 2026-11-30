-- Prove2me | Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:33.928135+00:00
-- url     : https://prove2.me/theorems/7f60fdb8-10ea-40cf-8fd9-fe1e9d10000e
-- title:
--   Double Complex Map Mem Total
-- statement:
--   Definitions and structural lemmas for Double Complex Map Mem Total, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.Auxfm
section
variable {R : Type} [CommRing R]
variable (K : DCx.{w} R)
def Sup (k : ℕ) (x : ∀ p q, K.X p q) : Prop := ∀ p q, p < k → x p q = 0
def Bf : ℕ → Submodule R (∀ p q, K.X p q)
  | 0 => ⊥
  | n + 1 => (K.T n).map K.D
variable {K} {L : DCx.{w'} R}
def Φ (φ : DCx.Hom K L (RingHom.id R)) : (∀ p q, K.X p q) →ₗ[R] (∀ p q, L.X p q) where
  toFun x p q := φ.f p q (x p q)
  map_add' x y := by funext p q; exact map_add _ _ _
  map_smul' r x := by funext p q; exact map_smul _ _ _
end
end CrystallineSemistableComparison.Auxfm
namespace CrystallineSemistableComparison.Auxfm
section
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
end
end CrystallineSemistableComparison.Auxfm
namespace CrystallineSemistableComparison.Auxfm
section
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
end
end CrystallineSemistableComparison.Auxfm
namespace CrystallineSemistableComparison.Auxfm
section
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
end
end CrystallineSemistableComparison.Auxfm
namespace CrystallineSemistableComparison.Auxfm
section
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
def flipHom (φ : DCx.Hom K L (RingHom.id R)) : DCx.Hom K.flip L.flip (RingHom.id R) :=
  ⟨fun p q => φ.f q p, fun p q x => φ.cv q p x, fun p q x => φ.ch q p x⟩
end
end CrystallineSemistableComparison.Auxfm


