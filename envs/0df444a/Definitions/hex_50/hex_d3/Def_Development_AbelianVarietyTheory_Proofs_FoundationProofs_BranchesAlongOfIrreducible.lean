-- Prove2me | Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:10:36.792743+00:00
-- url     : https://prove2.me/theorems/50d34c4a-8823-522f-b2fd-8e6d289c621f
-- title:
--   Branches Along Of Irreducible
-- statement:
--   Definitions and structural lemmas for Branches Along Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BranchesAlongOfIrreducible.lean

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InitMinorNeZeroOfStrictMono
import Definitions.hex_87.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankLeFinrankDirectSumBelow
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankIntertwiningMapDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
namespace GlobalTheory.Branching
instance finite_cointertwining {H : Type} [Group H] {n N : ℕ} (ι : H →* GL (Fin n) ℂ) (h : n + 1 = N)
    (lam : DomWeight N) (mu : DomWeight n) :
    FiniteDimensional ℂ ((resRep ι h lam).IntertwiningMap (smallRep ι mu)) := by
  let L : (resRep ι h lam).IntertwiningMap (smallRep ι mu) →ₗ[ℂ] (nablaSq ℂ N lam →ₗ[ℂ] nablaSq ℂ n mu) :=
    { toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L fun _ _ e => Representation.IntertwiningMap.ext e
end GlobalTheory.Branching
namespace GlobalTheory.Published
end GlobalTheory.Published


