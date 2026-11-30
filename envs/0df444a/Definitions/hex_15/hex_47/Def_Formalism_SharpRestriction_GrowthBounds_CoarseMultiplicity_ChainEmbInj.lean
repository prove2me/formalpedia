-- Prove2me | Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:28:33.581237+00:00
-- url     : https://prove2.me/theorems/154768bd-8caa-5e70-b62d-2831469a6a54
-- title:
--   Chain Emb Inj
-- statement:
--   Definitions and structural lemmas for Chain Emb Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
section NV
variable {K σ : Type} [Field K]
end NV
section GlobalTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
def pairP (O : Type) [CommRing O] [IsDomain O] (r : ℕ) {D : BlockData N} (hT : TieOK D) (i : Fin D.T.t) :
    MvPolynomial (Fin N × Fin r) (KK O) :=
  ∑ c, X (tieW hT i, c) * X (tieE hT i, c)
def OddV (D : BlockData N) : BVar N r D.T.t → Prop
  | Sum.inl (a, _) => a ≠ Fin.castSucc D.uPos ∧ a ≠ Fin.last N
  | Sum.inr (l, _) => l ≠ Fin.last D.T.t
end GlobalTheory
end Formalism.MainNotions.ColumnSystems.Pf


