-- Prove2me | Definitions.hex_12.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_AdeleUnip
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_AdeleUnip
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:55:08.192935+00:00
-- url     : https://prove2.me/theorems/1203f715-65b2-572e-abd7-7295edf80ef4
-- title:
--   Adele Unip
-- statement:
--   Definitions and structural lemmas for Adele Unip, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentCocompact/AdeleUnip.lean

import Mathlib
import Definitions.hex_23.hex_de.Def_Formalism_UnipotentAdelicQuotients_UnipotentAdelicCocompact
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_LieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace PI.UnipCocptD
open PI.UnipApproxD
def Above {d : ℕ} {R : Type} [Zero R] (k : ℕ) (a : Fin d → R) : Prop :=
  ∀ i : Fin d, i.val < k → a i = 0
def Malcev (F : Type) [Field F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)) : Prop :=
  ∃ (d : ℕ) (X : Fin d → Matrix (Fin n) (Fin n) F),
    (∀ (R : Type) [CommRing R] [Algebra F R] (a : Fin d → R),
      (lc X a) ^ n = 0 ∧ Pts S R (mexp F n (lc X a))) ∧
    (∀ (R : Type) [CommRing R] [Algebra F R],
      (∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S R, ((g : Matrix (Fin n) (Fin n) R) - 1) ^ n = 0) →
      ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S R, ∃ a : Fin d → R, (g : Matrix (Fin n) (Fin n) R) = mexp F n (lc X a)) ∧
    (∀ (R : Type) [CommRing R] [Algebra F R] (k : ℕ) (a b : Fin d → R), Above k a → Above k b →
      ∃ c : Fin d → R, Above k c ∧ mexp F n (lc X a) * mexp F n (lc X b) = mexp F n (lc X c)) ∧
    (∀ (R : Type) [CommRing R] [Algebra F R] (k : ℕ) (a b : Fin d → R), Above k a → Above k b →
      ∃ c : Fin d → R, Above (k + 1) c ∧
        mexp F n (lc X (a + b)) = mexp F n (lc X a) * mexp F n (lc X c) * mexp F n (lc X b))
def MalcevEx : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)),
    HeckeCharacterZeroLocus.IsGroupLocus S →
    (∀ (K : Type) [Field K] [Algebra F K], ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S K,
      ((g : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0) →
    Malcev F n S
def AdeleUnip : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)),
    (∀ (K : Type) [Field K] [Algebra F K], ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S K,
      ((g : Matrix (Fin n) (Fin n) K) - 1) ^ n = 0) →
    ∀ g ∈ HeckeCharacterZeroLocus.zeroLocusGL S (AdeleRing (𝓞 F) F),
      ((g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) - 1) ^ n = 0
end PI.UnipCocptD


