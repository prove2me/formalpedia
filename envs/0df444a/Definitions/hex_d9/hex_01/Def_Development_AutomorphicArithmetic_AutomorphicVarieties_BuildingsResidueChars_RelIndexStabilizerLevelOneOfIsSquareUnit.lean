-- Prove2me | Definitions.hex_d9.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerLevelOneOfIsSquareUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_RelIndexStabilizerLevelOneOfIsSquareUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:42:04.045346+00:00
-- url     : https://prove2.me/theorems/d9013241-9723-5490-8d49-befa26fd8e41
-- title:
--   Rel Index Stabilizer Level One Of Is Square Unit
-- statement:
--   Definitions and structural lemmas for Rel Index Stabilizer Level One Of Is Square Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/RelIndexStabilizerLevelOneOfIsSquareUnit.lean

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
namespace UpperTheory.IdxOne
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
def el (x : Etau K τ) (a b : O) : Etau K τ :=
  algebraMap O (Etau K τ) a + algebraMap O (Etau K τ) b * x
end
noncomputable def pt {k : Type} [Field k] (α β : k) : Option k := by
  classical exact if α = 0 then none else some (β / α)
section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
end
end UpperTheory.IdxOne


