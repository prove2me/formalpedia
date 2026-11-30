-- Prove2me | Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:24:37.138823+00:00
-- url     : https://prove2.me/theorems/958441d3-f588-59cb-b9a0-e5a4814a498f
-- title:
--   DIVfrom GLb
-- statement:
--   Definitions and structural lemmas for DIVfrom GLb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
def NumsL (D : D7) (L : SizeData₂ D) (Cn cL : ℝ) : Prop :=
  ∀ u, flipTwoThree.Nums D (flipTwoThree.Tu D u) (D.host.g 0) (D.host.g 1) Cn L.sc.x L.sc.b (cL * L.sc.L) L.sc.b' L.Sc
    L.etaSz
def WtsL (D : D7) (L : SizeData₂ D) (Cn : ℝ) : Prop :=
  ∀ u, flipTwoThree.Wts D u Cn L.sc.x L.sc.b L.sc.b' L.Sc L.etaSz
def SupTie (D : D7) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) : Prop :=
  ∀ u i L L', i + 1 ≤ D.R.m →
    ∃ (T : ∀ s : D.what₂.LL →+* ℂ, flipTwoThree.Torus D i s) (Th : ∀ _ : D.what₂.LL →+* ℂ, (flipTwoThree.Gx D i → ℂ) → ℂ),
      (∀ s, (T s).Admis (Th s) ∧ (T s).l2Sq (Th s) = 1) ∧
      Lc.thSup u i L L' = DV.meanE D (fun s => Real.log (⨆ z, flipTwoThree.dens D i s (Th s) z))
def SupSize (D : D7) (large₂ : SizeData₂ D) (Cs : ℝ) : Prop :=
  ∀ i, i + 1 ≤ D.R.m →
    Real.log 4 + Real.log (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ≤ Cs * large₂.sc.L
end Formalism.MainNotions.J


