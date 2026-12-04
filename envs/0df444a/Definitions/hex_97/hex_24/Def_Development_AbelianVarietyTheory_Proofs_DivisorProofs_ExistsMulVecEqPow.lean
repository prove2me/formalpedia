-- Prove2me | Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:40:49.300707+00:00
-- url     : https://prove2.me/theorems/972403fa-e281-5841-9005-906d384f8d37
-- title:
--   Exists Mul Vec Eq Pow
-- statement:
--   Definitions and structural lemmas for Exists Mul Vec Eq Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
namespace GlobalTheory.WachPlace
section Columns
variable {F : Type} [Field F] {a b c : ℕ}
def vecL (y : Fin a → F⟦X⟧) : Fin a → LaurentSeries F := fun j => algebraMap F⟦X⟧ (LaurentSeries F) (y j)
def linL (A : Mx F⟦X⟧ a b) : (Fin b → LaurentSeries F) →ₗ[LaurentSeries F] (Fin a → LaurentSeries F) :=
  (A.map (algebraMap F⟦X⟧ (LaurentSeries F))).mulVecLin
def colL (A : Mx F⟦X⟧ a b) : Submodule (LaurentSeries F) (Fin a → LaurentSeries F) := LinearMap.range (linL A)
end Columns
end GlobalTheory.WachPlace
end


