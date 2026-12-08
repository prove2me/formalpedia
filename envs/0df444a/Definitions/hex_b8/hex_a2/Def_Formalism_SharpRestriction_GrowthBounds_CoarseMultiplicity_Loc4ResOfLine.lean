-- Prove2me | Definitions.hex_b8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:51:03.676483+00:00
-- url     : https://prove2.me/theorems/b8a25427-9c8f-5a9d-b35a-4b6806da47ee
-- title:
--   Loc4 Res Of Line
-- statement:
--   Definitions and structural lemmas for Loc4 Res Of Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Loc4ResOfLine.lean

import Definitions.hex_51.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4DivOf
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
def psiRes0 (X : Loc) [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O] (w : O)
    (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (a : Fin (X.m + 1)) : O ⧸ Ideal.span {w} :=
  Ideal.Quotient.mk (Ideal.span {w}) (psiO X.p X.n' O 0 (g⁻¹ 0 a))
def ResPowAt : Prop :=
  ∀ (X : Loc) [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF X.p X.n') O] (S : UniformizedDVR X.p O), S.SqP → D1num X →
    ∀ (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (a : Fin (X.m + 1)),
      (∀ j : Fin (numSeg X.TT), psiRes X O S.w g j a = psiRes0 X O S.w g a ^ (X.p ^ (segStart X.TT j).val)) ∧
      psiRes0 X O S.w g a ^ (X.p ^ X.n') = psiRes0 X O S.w g a
def ResTelAt : Prop :=
  ∀ (X : Loc) (K : Type) [Field K] (y : K), D1num X → 2 ≤ numSeg X.TT → y ≠ 0 → y ^ (X.p ^ X.n') = y →
    ∏ j : Fin (numSeg X.TT), (y ^ (X.p ^ (segStart X.TT j).val)) ^ (X.p ^ segG X.TT j - 1) = 1
def ResLineAt : Prop :=
  ∀ (X : Loc) [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF X.p X.n') O] (S : UniformizedDVR X.p O), S.SqP → D1num X →
    ∀ (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')), IsGLW g →
      ratPlane X.p X.n' 1 g ≠ ratPlane X.p X.n' 1 1 → psiRes0 X O S.w g 0 ≠ 0 →
      ∃ c : Fin X.m, psiRes0 X O S.w g c.succ ≠ 0
end Formalism.MainNotions.ColumnSystems.Pf


