-- Prove2me | Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:38:48.001172+00:00
-- url     : https://prove2.me/theorems/56a63882-27a1-53dd-8e3e-2cefb8705135
-- title:
--   Loc Split Type
-- statement:
--   Definitions and structural lemmas for Loc Split Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocSplitType.lean

import Definitions.hex_d6.hex_78.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
section Loc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
def LocTypeAt (h : V →ₗ⋆[E] V →ₗ[E] E) (p : Ideal (𝓞 E)) (L : Submodule (𝓞 E) V) : Prop :=
  Nonempty ((↥(loc (K := E) p (dual h L)) ⧸ (loc (K := E) p L).comap (loc (K := E) p (dual h L)).subtype) ≃ₗ[𝓞 E]
    (𝓞 E ⧸ (p * conjIdeal (K := E) p)))
end Loc
def ArithType : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E],
    Formalism.BasicNotions.CMData F E → ∀ (S : Formalism.BasicNotions.HSpace E) (T : ℕ), T.Prime → 3 ≤ T → Formalism.MainNotions.S.SplitsCompl E T →
    ∀ L : Submodule (𝓞 E) S.V, IsTypeT (F := F) S.hT T L →
      (∀ p : Ideal (𝓞 E), p.IsMaximal → ((T : ℕ) : 𝓞 E) ∉ p → IsUnimodularAt S.hT p L) ∧
      (∀ p : Ideal (𝓞 E), p.IsMaximal → ((T : ℕ) : 𝓞 E) ∈ p → conjIdeal (K := E) p ≠ p ∧ LocTypeAt S.hT p L)
def LocUnimod : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E],
    Formalism.BasicNotions.CMData F E → ∀ (S : Formalism.BasicNotions.HSpace E) (L M : Submodule (𝓞 E) S.V),
    Submodule.IsLattice E L → Submodule.IsLattice E M →
    ∀ p : Ideal (𝓞 E), p.IsMaximal → IsUnimodularAt S.hT p L → IsUnimodularAt S.hT p M →
      ∃ g ∈ isom S.hT, gmap g (loc (K := E) p L) = loc (K := E) p M
def LocSplitType : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E],
    Formalism.BasicNotions.CMData F E → ∀ (S : Formalism.BasicNotions.HSpace E) (L M : Submodule (𝓞 E) S.V),
    Submodule.IsLattice E L → Submodule.IsLattice E M → IsIntegralLat S.hT L → IsIntegralLat S.hT M →
    ∀ p : Ideal (𝓞 E), p.IsMaximal → conjIdeal (K := E) p ≠ p → LocTypeAt S.hT p L → LocTypeAt S.hT p M →
      ∃ g ∈ isom S.hT, gmap g (loc (K := E) p L) = loc (K := E) p M
end Formalism.MainNotions.BridgeRowsGenus
end


