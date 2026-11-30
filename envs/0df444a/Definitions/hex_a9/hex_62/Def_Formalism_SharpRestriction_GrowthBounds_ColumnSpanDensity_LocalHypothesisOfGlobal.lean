-- Prove2me | Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:23:31.910687+00:00
-- url     : https://prove2.me/theorems/a962f41e-e86f-5e65-8fb0-d9c491fb01d6
-- title:
--   Local Hypothesis Of Global
-- statement:
--   Definitions and structural lemmas for Local Hypothesis Of Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
structure MeanKappaNumericalFacts (K : Cst) (X : Dat) : Prop where
  hyp' : HypI K.C₀ K.CH X.p X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) (X.a : ℝ) X.b' X.bl X.bu X.ccl X.Dp X.cStar
  cb : CBoundI 4 X.p X.m X.TT X.a X.ccl X.cStar X.c4
  j0nn : 0 ≤ X.J0 K
  windowLowerBound : (X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y) ≤ ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ)
  winA : ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) ≤ X.a + X.a / (((X.m : ℝ) + 1) * X.Y) + 2 * X.J0 K
  winB : ((X.ub + X.Jn K + X.ccl : ℕ) : ℝ) ≤ X.bu + 2 * X.J0 K
  logl : ((X.m : ℝ) + 1) * X.Y ^ 2 * Real.log X.a ≤ X.a / X.b'
  m0nn : 0 ≤ m0I K.Cm X.p X.m X.G' X.N₁ X.c4
  m0le : m0I K.Cm X.p X.m X.G' X.N₁ X.c4 ≤ X.b' / (((X.m : ℝ) + 1) * (X.p : ℝ) ^ X.G' * X.Y)
def locOf (X : Dat) (aT bT : Fin X.n' → ℕ) : Formalism.MainNotions.ColumnSystems.Loc :=
  { p := X.p, n' := X.n', m := X.m, TT := X.TT, aT := aT, bT := bT, a := X.a, b' := X.b', Y := X.Y, Yb := X.Yb / 2,
    N1 := X.N₁, G' := X.G', bl := X.bl, bh := X.bu, ccl := X.ccl, DLP := X.Dp, cs := X.cStar, c := X.c4 }
def instOf (K : Cst) (X : Dat) (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) : Inst :=
  { L := locOf X (fun _ => 0) (ex B), hm := X.hm, W := R.W, Qq := R.Qq, O := R.O, Kf := R.Kf, ι := R.ι, σ := R.σ,
    jO := R.jO, w := R.w, std := R.std, j := jj, m := m0I K.Cm X.p X.m X.G' X.N₁ X.c4,
    xa := ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) - ((X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y)),
    xb := 2 * X.J0 K }
def kapSeg (K : Cst) (X : Dat) (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ)
    (f : Fin (segS X.TT jj) → ℕ) (x : ℕ) : ℝ :=
  Formalism.MainNotions.G.kapT R.O X.p X.m (segI K.C₀ K.CE1 K.CE2 X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4 (ex B) jj)
    (m0I K.Cm X.p X.m X.G' X.N₁ X.c4) (DjI K.CA X.p X.m X.TT X.N₁ X.Y X.a) f x
end Formalism.MainNotions.flipOneThree.Pf
end


