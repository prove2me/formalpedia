-- Prove2me | Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:23:47.01916+00:00
-- url     : https://prove2.me/theorems/8523b106-5382-5d55-b782-f0a13f35da0b
-- title:
--   Finite Set Of Hilbert Functions Fibres
-- statement:
--   Definitions and structural lemmas for Finite Set Of Hilbert Functions Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteSetOfHilbertFunctionsFibres.lean

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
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
namespace GlobalTheory
namespace HilbertFamily
open MvPolynomial
noncomputable def piece {A σ : Type} [CommRing A] (I : Ideal (MvPolynomial σ A)) (e : ℕ) :
    Submodule A (MvPolynomial σ A ⧸ I) :=
  (homogeneousSubmodule σ A e).map (Ideal.Quotient.mkₐ A I).toLinearMap
instance {A σ : Type} [CommRing A] [Finite σ] (I : Ideal (MvPolynomial σ A)) (e : ℕ) :
    Module.Finite A (piece I e) :=
  Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg σ A e).map _)
end HilbertFamily
end GlobalTheory


