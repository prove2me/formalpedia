-- Prove2me | Definitions.hex_ab.hex_03.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsWeilFunction
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsWeilFunction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:07.016532+00:00
-- url     : https://prove2.me/theorems/ab033b80-7465-58fb-abca-e293bf4b5e4d
-- title:
--   Weil function for a divisor
-- statement:
--   A predicate saying a local height system is a Weil function for a divisor, i.e. it matches minus the log of a local equation up to a bounded error on affine charts away from the divisor.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:172

import Mathlib
import Definitions.hex_76.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_bound
import Definitions.hex_95.hex_86.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsEquationOn
import Definitions.hex_e7.hex_51.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_support
import Definitions.hex_45.hex_67.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsCoordinates
import Definitions.hex_ad.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight
import Definitions.hex_ea.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic.VojtaInequality.SchemeSetting
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}

def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.IsEquationOn U f ∧
    IsCoordinates U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')


