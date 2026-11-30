-- Prove2me | Definitions.hex_3b.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:32.737664+00:00
-- url     : https://prove2.me/theorems/3b92caa7-58ef-5e81-b281-3c4e036506c6
-- title:
--   Cell Functor Scalar Diagonal
-- statement:
--   Definitions and structural lemmas for Cell Functor Scalar Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorScalarDiagonal.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.CellDiag
def evalOne {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (H : Subgroup G) (σ : Representation ℂ H W) :
    smoothPart (ind H σ) →ₗ[ℂ] W :=
  (LinearMap.proj (1 : G)).comp ((indSpace H σ).subtype.comp (smoothPart (ind H σ)).subtype)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.CellDiag


