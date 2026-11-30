-- Prove2me | Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:22.348795+00:00
-- url     : https://prove2.me/theorems/d4f19aad-2395-503b-85bf-9cd74d84f196
-- title:
--   Homogeneous Component Mem Van Ideal
-- statement:
--   Definitions and structural lemmas for Homogeneous Component Mem Van Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HomogeneousComponentMemVanIdeal.lean

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
noncomputable abbrev part {σ R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R)) (e : ℕ) :
    Submodule R (homogeneousSubmodule σ R e) :=
  (J.restrictScalars R).comap (homogeneousSubmodule σ R e).subtype
noncomputable def ev {σ R Hh : Type} [CommRing R] (d : ℕ) (p : Hh → σ → R) :
    homogeneousSubmodule σ R d →ₗ[R] (Hh → R) :=
  LinearMap.pi fun h => (aeval (p h)).toLinearMap ∘ₗ (homogeneousSubmodule σ R d).subtype
end GlobalTheory.FamAlg


