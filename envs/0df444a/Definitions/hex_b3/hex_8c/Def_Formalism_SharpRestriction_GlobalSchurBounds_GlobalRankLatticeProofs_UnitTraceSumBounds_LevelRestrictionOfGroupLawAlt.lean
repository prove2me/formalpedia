-- Prove2me | Definitions.hex_b3.hex_8c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawAlt
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:58:28.561218+00:00
-- url     : https://prove2.me/theorems/b38c678c-ec5c-5e08-9a17-df5073f99fd6
-- title:
--   Level Restriction Of Group Law Alt
-- statement:
--   Definitions and structural lemmas for Level Restriction Of Group Law Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/LevelRestrictionOfGroupLawAlt.lean

import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
namespace Formalism.MainNotions.Ext.CutA
def LevelRestrictionOfGroupLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : G1 p) (S : Set (ℂ_[p] × ℂ_[p])), g.Ok →
    (∀ (κ ι ι' : Type) [Fintype κ] [Fintype ι] [Fintype ι'] (a : ι → κ → ℂ_[p] × ℂ_[p])
        (a' : ι' → κ → ℂ_[p] × ℂ_[p]), (∀ e k, a e k ∈ S) → (∀ e k, a' e k ∈ S) →
        SimeqW (sdL g a a') (sdR g a a')) →
    (∀ (κ ι : Type) [Fintype κ] [Fintype ι] (b b' : ι → κ → ℂ_[p] × ℂ_[p]), (∀ e k, b e k ∈ S) →
        (∀ e k, b' e k ∈ S) → DualIso b b' → SimeqW (g.PhOn (Sum.elim b b')) (g.beSum ι)) →
    ∀ (κ ι ι' : Type) [Fintype κ] [Fintype ι] [Fintype ι'] (b b' : ι → κ → ℂ_[p] × ℂ_[p])
      (b'' : ι' → κ → ℂ_[p] × ℂ_[p]), (∀ e k, b e k ∈ S) → (∀ e k, b' e k ∈ S) → (∀ e k, b'' e k ∈ S) →
      DualIso b b' → (∀ e f, hP (b e) (b'' f) = 0) → (∀ e f, hP (b' e) (b'' f) = 0) →
      SimeqW (g.PhOn (Sum.elim (Sum.elim b b') b''))
        (∑ e : ι, g.be (Xv (Sum.inl (Sum.inl e))) (Xv (Sum.inl (Sum.inr e))) + PhV g b'' (fun f => Xv (Sum.inr f)))
end Formalism.MainNotions.Ext.CutA


