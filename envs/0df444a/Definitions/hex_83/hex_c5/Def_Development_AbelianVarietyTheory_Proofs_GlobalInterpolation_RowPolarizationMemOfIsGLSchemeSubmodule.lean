-- Prove2me | Definitions.hex_83.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmodule
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationMemOfIsGLSchemeSubmodule
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:44:42.334507+00:00
-- url     : https://prove2.me/theorems/83c5e9a5-ef1b-51a7-bfdf-b283d0969c78
-- title:
--   Row Polarization Mem Of Is GLScheme Submodule
-- statement:
--   Definitions and structural lemmas for Row Polarization Mem Of Is GLScheme Submodule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowPolarizationMemOfIsGLSchemeSubmodule.lean

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
namespace GlobalTheory.Alc
def polyOfMv (k : Type) [CommRing k] (σ : Type) :
    MvPolynomial σ (Polynomial k) →+* Polynomial (MvPolynomial σ k) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (C : k →+* MvPolynomial σ k)) (fun v => Polynomial.C (X v))
end GlobalTheory.Alc
noncomputable section
namespace GlobalTheory.Alc
def transvGL (k : Type) [CommRing k] {N : ℕ} (a b : Fin N) (h : a ≠ b) : GL (Fin N) (Polynomial k) :=
  Matrix.nonsingInvUnit (Matrix.transvection a b (Polynomial.X : Polynomial k))
    (by rw [Matrix.det_transvection_of_ne a b h]; exact isUnit_one)
end GlobalTheory.Alc
noncomputable section
namespace GlobalTheory.Alc
end GlobalTheory.Alc


