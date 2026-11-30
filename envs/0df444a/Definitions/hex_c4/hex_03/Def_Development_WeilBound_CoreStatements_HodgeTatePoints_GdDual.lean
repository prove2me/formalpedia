-- Prove2me | Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:22.501787+00:00
-- url     : https://prove2.me/theorems/c4030bf8-afe6-5844-af71-ea38b81c5595
-- title:
--   Gd Dual
-- statement:
--   Definitions and structural lemmas for Gd Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdDual.lean

import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
namespace PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [IsAlgClosed C] [CharZero C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
omit [IsAlgClosed C] [CharZero C] in

theorem proj_ht_mem (P : HTPoint C O c κ N V Ω) (τ : E →+* C) {y : V} (hy : y ∈ P.T) :
    eigProj P.ρΩ τ (P.ht y) ∈ P.omHT τ := by
  exact ⟨P.ht y, ⟨y, hy, rfl⟩, rfl⟩
end PositivityTheory.HtPt.Gd


