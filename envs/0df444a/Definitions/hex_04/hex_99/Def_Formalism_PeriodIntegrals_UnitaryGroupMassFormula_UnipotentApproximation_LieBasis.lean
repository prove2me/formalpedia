-- Prove2me | Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_LieBasis
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_LieBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:38.309133+00:00
-- url     : https://prove2.me/theorems/0499ff03-2768-5baf-827e-7049a9449f91
-- title:
--   Lie Basis
-- statement:
--   Definitions and structural lemmas for Lie Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentApproximation/LieBasis.lean

import Mathlib
import Definitions.hex_6e.hex_44.Def_Formalism_UnipotentAdelicQuotients_UnipotentStrongApprox
import Definitions.hex_c9.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_MemZeroLocusGLIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace PI.UnipApproxD
def Lie {F : Type} [Field F] {n : ℕ} (S : Set (MvPolynomial (Fin n × Fin n) F)) (R : Type) [CommRing R]
    [Algebra F R] : Set (Matrix (Fin n) (Fin n) R) :=
  {X | Pts S (DualNumber R) (1 + X.map (TrivSqZeroExt.inr : R → DualNumber R))}
noncomputable def mlog (F : Type) [Field F] {R : Type} [CommRing R] [Algebra F R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.Ico 1 n, ((-1 : F) ^ (k + 1) / (k : F)) • (M - 1) ^ k
def LieLin : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)), HeckeCharacterZeroLocus.IsGroupLocus S →
    ∀ (R : Type) [CommRing R] [Algebra F R] (d : ℕ) (X : Fin d → Matrix (Fin n) (Fin n) F),
      (∀ i, X i ∈ Lie S F) → ∀ a : Fin d → R, lc X a ∈ Lie S R
def LieBasis : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)), HeckeCharacterZeroLocus.IsGroupLocus S →
    ∃ (d : ℕ) (X : Fin d → Matrix (Fin n) (Fin n) F), (∀ i, X i ∈ Lie S F) ∧
      ∀ (R : Type) [CommRing R] [Algebra F R], ∀ Y ∈ Lie S R, ∃ a : Fin d → R, Y = lc X a
def LieToG : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)),
    HeckeCharacterZeroLocus.IsGroupLocus S →
    ∀ (R : Type) [CommRing R] [Algebra F R], ∀ X ∈ Lie S R, X ^ n = 0 → Pts S R (mexp F n X)
def LieNilp : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)),
    HeckeCharacterZeroLocus.IsGroupLocus S →
    (∀ (K : Type) [Field K] [Algebra F K], ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S K,
      ((g : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0) →
    ∀ X ∈ Lie S F, X ^ n = 0
def GToLie : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)),
    HeckeCharacterZeroLocus.IsGroupLocus S →
    ∀ (R : Type) [CommRing R] [Algebra F R], ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S R,
      ((g : Matrix (Fin n) (Fin n) R) - 1) ^ n = 0 → mlog F n (g : Matrix (Fin n) (Fin n) R) ∈ Lie S R
def ExpLog : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (R : Type) [CommRing R] [Algebra F R]
    (M : Matrix (Fin n) (Fin n) R), (M - 1) ^ n = 0 →
      mexp F n (mlog F n M) = M ∧ (mlog F n M) ^ n = 0
def PolyNilp : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n d : ℕ) (X : Fin d → Matrix (Fin n) (Fin n) F),
    (∀ b : Fin d → F, (lc X b) ^ n = 0) →
    ∀ (R : Type) [CommRing R] [Algebra F R] (a : Fin d → R), (lc X a) ^ n = 0
end PI.UnipApproxD


