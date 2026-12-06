-- Prove2me | Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:50:52.82111+00:00
-- url     : https://prove2.me/theorems/5ca52837-d3d1-5327-bd7a-e0e072794786
-- title:
--   Centralizer Finite Decomposition
-- statement:
--   Definitions and structural lemmas for Centralizer Finite Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.OrbFinP
def FinConj {H : Type} [Group H] (U : Subgroup H) (a : H) : Prop :=
  ∀ E : Finset H, ∃ D : Finset H, ∀ x : H, (∃ e ∈ E, ∃ k ∈ U, x⁻¹ * a * x = e * k) →
    ∃ t : H, t * a = a * t ∧ ∃ d ∈ D, ∃ k ∈ U, x = t * d * k
def glPi {R S : Type} [CommRing R] [CommRing S] (k n : ℕ) (e : R ≃+* (Fin k → S)) :
    GL (Fin n) R ≃* (Fin k → GL (Fin n) S) :=
  (Units.mapEquiv (e.mapMatrix.trans (matPiEquiv S n k)).toMulEquiv).trans MulEquiv.piUnits
variable (p : ℕ) [Fact p.Prime]
end GlobalTheory.OrbFinP
namespace GlobalTheory.OrbFinP
end GlobalTheory.OrbFinP


