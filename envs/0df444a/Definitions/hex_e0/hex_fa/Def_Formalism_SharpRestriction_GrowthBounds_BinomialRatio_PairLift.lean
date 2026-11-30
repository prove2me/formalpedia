-- Prove2me | Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:08:39.546794+00:00
-- url     : https://prove2.me/theorems/e0faa50e-fa88-55f5-b178-6635b78fd9bd
-- title:
--   Pair Lift
-- statement:
--   Definitions and structural lemmas for Pair Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
def FamOK (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (C0 CE1 CE2 Cm : ℝ) (X : Loc) [NeZero X.m]
    (β : ∀ j : Fin (numSeg X.TT), SegBlock (segS X.TT j) X.m)
    (u : ∀ j : Fin (numSeg X.TT), SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t) : Prop :=
  ∀ j, u j ∈ Lj O C0 CE1 CE2 Cm X j ∧ ∀ b, b ≠ β j → u j b = 0
open Classical in

def PairLiftAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m] (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (jO : W →+* O) (w : O),
    UnramifiedQuadraticSetting X.p X.n' W Qq O Kf ι σ jO w → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → 1 ≤ X.c →
    ∀ e : Edge W Qq (X.m + 1), IsEdge X.p X.n' 1 e →
      ∃ (κ : (∀ j : Fin (numSeg X.TT), SegBlock (segS X.TT j) X.m) → O)
        (F : (∀ j : Fin (numSeg X.TT), SegBlock (segS X.TT j) X.m) →
          (∀ j : Fin (numSeg X.TT), SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t) →
          VHH (m := X.m) Kf X.TT X.aT X.bT)
        (G : (∀ j : Fin (numSeg X.TT), SegBlock (segS X.TT j) X.m) →
          (∀ j : Fin (numSeg X.TT), SegVs O X.m (segS X.TT j) (X.seg C0 CE1 CE2 j).t) →
          Module.Dual Kf (VHH (m := X.m) Kf X.TT X.aT X.bT)),
        (∀ β, κ β ≠ 0 ∧ vLEO X.p (κ β) (4 * X.kap0)) ∧
        (∀ β u, FamOK O C0 CE1 CE2 Cm X β u →
          F β u ∈ CCe X.p ι σ w X.TT X.aT X.bT ⌊X.t0 C0 Ct⌋₊ X.c e ∧
          G β u ∈ CCe' X.p ι σ w X.TT X.aT X.bT ⌊X.t0 C0 Ct⌋₊ X.c e) ∧
        ∀ β u β' u', FamOK O C0 CE1 CE2 Cm X β u → FamOK O C0 CE1 CE2 Cm X β' u' →
          ∀ a : Fin (numSeg X.TT) → O,
            (∀ j, segForm O X.p X.m (X.seg C0 CE1 CE2 j) (u j) (u' j) = algebraMap O (KK O) (a j)) →
            ∃ ν : O, beHH (m := X.m) X.p X.TT X.aT X.bT (F β u) (G β' u') =
              algebraMap O Kf ((if β = β' then κ β * ∏ j, a j else 0) + w ^ X.c * ν)
def RestPairLift : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => ∃ Ct0 : ℝ, 0 < Ct0 ∧ ∀ Ct : ℝ, Ct0 ≤ Ct →
    PairLiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc
end Formalism.MainNotions.ColumnSystems.Pf


