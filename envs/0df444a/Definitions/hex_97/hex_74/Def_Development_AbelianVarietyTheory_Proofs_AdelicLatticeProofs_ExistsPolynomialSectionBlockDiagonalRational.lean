-- Prove2me | Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalRational
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalRational
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:17:57.957532+00:00
-- url     : https://prove2.me/theorems/97742787-fdf4-40c3-8e65-8d54c85968bc
-- title:
--   Exists Polynomial Section Block Diagonal Rational
-- statement:
--   Definitions and structural lemmas for Exists Polynomial Section Block Diagonal Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPolynomialSectionBlockDiagonalRational.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_53.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin.PolySection
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def IsNatural (F : ∀ (R : Type) [CommRing R] [Algebra ℚ R], Matrix ι ι R → Matrix ι ι R) : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (x : Matrix ι ι R),
    φ.mapMatrix (F R x) = F S (φ.mapMatrix x)
noncomputable def evHom {R : Type} [CommRing R] [Algebra ℚ R] (y : Matrix ι ι R) :
    MvPolynomial (ι × ι) ℚ →ₐ[ℚ] R :=
  MvPolynomial.aeval (fun ij : ι × ι => y ij.1 ij.2)
end GlobalTheory.ClassFin.PolySection


