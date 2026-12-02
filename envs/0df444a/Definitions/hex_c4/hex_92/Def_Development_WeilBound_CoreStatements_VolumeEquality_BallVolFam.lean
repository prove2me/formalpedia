-- Prove2me | Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:19:55.154584+00:00
-- url     : https://prove2.me/theorems/c4920670-8b16-5ff6-8d6f-7a5db428495d
-- title:
--   Ball Vol Fam
-- statement:
--   Definitions and structural lemmas for Ball Vol Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolFam.lean

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem InLevel.form {H : Host E} {l : Level H} {D : Datum H} {γ : D.La ≃ₗ[𝓞 E] D.La} (h : InLevel l D γ)
    {form : D.La →ₗ[ℤ] D.La →ₗ[ℤ] ℤ} (hF : form = D.EF ∨ form = -D.EF) (u v : D.La) : form (γ u) (γ v) = form u v := by
  rcases hF with e | e
  · rw [e]
    exact h.1 u v
  · rw [e]
    exact congrArg Neg.neg (h.1 u v)
end SheetDecomposition


