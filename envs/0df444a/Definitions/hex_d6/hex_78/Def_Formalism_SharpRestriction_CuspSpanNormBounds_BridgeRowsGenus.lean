-- Prove2me | Definitions.hex_d6.hex_78.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsGenus
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsGenus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:30:20.911819+00:00
-- url     : https://prove2.me/theorems/d67880ec-37b6-5baf-92fc-c6b9d92cb96f
-- title:
--   Bridge Rows Genus
-- statement:
--   Definitions and structural lemmas for Bridge Rows Genus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeRowsGenus.lean

import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
def IsTypeT (h : V →ₗ⋆[E] V →ₗ[E] E) (T : ℕ) (L : Submodule (𝓞 E) V) : Prop :=
  Submodule.IsLattice E L ∧ Formalism.HermitianLatticesTheory.IsIntegralLat h L ∧
    latDetH h L = ((T ^ Module.finrank ℚ F : ℕ) : ℝ) ∧ DiscGen h L 1 ∧
    ∀ p : Ideal (𝓞 F), p.IsMaximal → ((T : ℕ) : 𝓞 F) ∈ p → eP h L p = 1
end Gen
def TypeGenus : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E],
    Formalism.BasicNotions.CMData F E → ∀ (S : Formalism.BasicNotions.HSpace E) (T : ℕ), T.Prime → 3 ≤ T → Formalism.MainNotions.S.SplitsCompl E T →
    ∀ L M : Submodule (𝓞 E) S.V, IsTypeT (F := F) S.hT T L → IsTypeT (F := F) S.hT T M →
      M ∈ Formalism.HermitianLatticesTheory.genus S.hT L
end Formalism.MainNotions.BridgeRowsGenus
end


