-- Prove2me | Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:18:07.187213+00:00
-- url     : https://prove2.me/theorems/28e52f94-7151-5bd9-a676-02fb5530e94e
-- title:
--   Finite Dimensional Nabla Sq
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Nabla Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/FiniteDimensionalNablaSq.lean

import Mathlib
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
namespace GlobalTheory.Published
def WeylDimensionGL : Prop :=
  ∀ (n : ℕ) (lam : DomWeight n),
    (FiniteDimensional ℂ (nablaSq ℂ n lam) ∧
      (Module.finrank ℂ (nablaSq ℂ n lam) : ℚ) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((lam.w i : ℚ) - (lam.w j : ℚ) + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) / (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ))) ∧
    (FiniteDimensional ℂ (delSq ℂ n lam) ∧
      (Module.finrank ℂ (delSq ℂ n lam) : ℚ) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((lam.w i : ℚ) - (lam.w j : ℚ) + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) / (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)))
end GlobalTheory.Published
namespace GlobalTheory.WeylDimGL
end GlobalTheory.WeylDimGL
namespace GlobalTheory.Published
open GlobalTheory.WeylDimGL
end GlobalTheory.Published


