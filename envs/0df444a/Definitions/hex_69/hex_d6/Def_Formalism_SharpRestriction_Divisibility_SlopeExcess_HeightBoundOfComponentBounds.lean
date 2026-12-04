-- Prove2me | Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
-- name    : Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:32:03.014153+00:00
-- url     : https://prove2.me/theorems/69d69f6e-aa31-5cee-8a7d-537cfca6d5b8
-- title:
--   Height Bound Of Component Bounds
-- statement:
--   Definitions and structural lemmas for Height Bound Of Component Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
def HHRestB {eps : ℝ} (Fm : FamP eps) (CH : ℝ) : Prop :=
  ∀ C : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ (i : Fm.Ix x) u,
    (((Fm.D x i).fm u).lat 0).muMax + (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u +
      C * (Fm.D x i).R.m * (Fm.L x i).B0 - hExpl6 (Fm.D x i) (Fm.L x i) (Fm.X x i) Fm.Csz u +
      (Fm.D x i).div.RR.muMax ≤ (Fm.L x i).sc.x ^ CH * (Fm.L x i).sc.b
def EdHH (l : List ℝ) : ℝ := 9 * (max (l.headD 0) 5 + 3) + 1
def thrHH (Eb Ec CF0 : List ℝ → ℝ) : TransportedAlt :=
  ⟨0, fun _ => 0, fun l => max (max (Eb l) (Ec l)) (max (CF0 l) (EdHH l)) + 1, fun _ => 0⟩
end Formalism.MainNotions.DIV.Proofs
end


