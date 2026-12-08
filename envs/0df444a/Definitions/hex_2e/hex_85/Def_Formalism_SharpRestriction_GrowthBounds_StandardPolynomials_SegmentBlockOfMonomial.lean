-- Prove2me | Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:28:29.156728+00:00
-- url     : https://prove2.me/theorems/2e851146-e668-56cb-a36d-3cf07a98b5a1
-- title:
--   Segment Block Of Monomial
-- statement:
--   Definitions and structural lemmas for Segment Block Of Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean

import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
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
open Formalism.MainNotions.G MvPolynomial
def mEps (K : Type) [CommRing K] {s r : ℕ} (ez ey : Fin s → Fin r → ℕ) (ax : Fin r → ℕ) :
    MvPolynomial (Fin (2 * s + 1) × Fin r) K :=
  (∏ i, ∏ c, (X (chW i, c) ^ ez i c * X (chE i, c) ^ ey i c)) * ∏ c, X (chU s, c) ^ ax c
section A
variable (O : Type) [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))
def ezA (A : MonH X) (i : Fin (segS X.TT j)) (c : Fin X.m) : ℕ :=
  A ((topOdd X j i, true), c.succ) / (X.seg C0 CE1 CE2 j).P X.p i
def eyA (A : MonH X) (i : Fin (segS X.TT j)) (c : Fin X.m) : ℕ :=
  A ((topOdd X j i, false), c.succ) / (X.seg C0 CE1 CE2 j).P X.p i
def axA (A : MonH X) (c : Fin X.m) : ℕ := A ((topEnd X j, true), c.succ)
def z0A (A : MonH X) (i : Fin (segS X.TT j)) : ℕ := A ((topOdd X j i, true), 0) / (X.seg C0 CE1 CE2 j).P X.p i
def y0A (A : MonH X) (i : Fin (segS X.TT j)) : ℕ := A ((topOdd X j i, false), 0) / (X.seg C0 CE1 CE2 j).P X.p i
def segmentBlockOfMonomial (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (jp : ℕ) (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X) :
    SegBlock (segS X.TT j) X.m where
  rz := fun i c => A ((topOdd X j i, true), c) % (X.seg C0 CE1 CE2 j).P X.p i
  ry := fun i c => A ((topOdd X j i, false), c) % (X.seg C0 CE1 CE2 j).P X.p i
  o := fun i => if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then 0 else
    jE (X.seg C0 CE1 CE2 j) ju i.val + du (chW i) + y0A C0 CE1 CE2 X j A i + ∑ c, ezA C0 CE1 CE2 X j A i c
  w := fun i => if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then du (chW i) + ∑ c, ezA C0 CE1 CE2 X j A i c else 0
  sg := fun i => if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then y0A C0 CE1 CE2 X j A i else 0
  oPlus := jp + du (chU _) + ∑ c, axA X j A c
end A
end Formalism.MainNotions.ColumnSystems.Pf


