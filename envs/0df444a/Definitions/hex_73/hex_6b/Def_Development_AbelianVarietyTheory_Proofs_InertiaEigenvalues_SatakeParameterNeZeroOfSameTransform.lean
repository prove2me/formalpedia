-- Prove2me | Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNeZeroOfSameTransform
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNeZeroOfSameTransform
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:41:17.336301+00:00
-- url     : https://prove2.me/theorems/736b1a92-1a9c-5d90-a133-ba040bbfdea6
-- title:
--   Satake Parameter Ne Zero Of Same Transform
-- statement:
--   Definitions and structural lemmas for Satake Parameter Ne Zero Of Same Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNeZeroOfSameTransform.lean

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChange
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.SatNonzero
variable {m : ℕ}
def mon (α : Fin m → ℂ) (a : Fin m → ℤ) : ℂ := ∏ i, α i ^ a i
def ev0 (α : Fin m → ℂ) : ((Fin m → ℤ) →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (mon α)
def lin (c₀ : ℂ) (a b : Fin m → ℂ) : (Fin m → ℤ) →₀ ℂ :=
  Finsupp.single 0 c₀ + ∑ k, (Finsupp.single (Pi.single k 1) (a k) + Finsupp.single (-Pi.single k 1) (b k))
def sqCoeff (c₀ A : ℂ) : (Fin m → ℤ) →₀ ℂ :=
  Finsupp.single 0 (c₀ ^ 2) + ∑ k, (Finsupp.single (Pi.single k 1) (2 * c₀ * A) +
    Finsupp.single (-Pi.single k 1) (2 * c₀ * A)) +
  ∑ j, ∑ k, (Finsupp.single (Pi.single j 1 + Pi.single k 1) (A ^ 2) +
    Finsupp.single (Pi.single j 1 + -Pi.single k 1) (A ^ 2) +
    Finsupp.single (Pi.single k 1 + -Pi.single j 1) (A ^ 2) +
    Finsupp.single (-Pi.single j 1 + -Pi.single k 1) (A ^ 2))
end GlobalTheory.SatNonzero


