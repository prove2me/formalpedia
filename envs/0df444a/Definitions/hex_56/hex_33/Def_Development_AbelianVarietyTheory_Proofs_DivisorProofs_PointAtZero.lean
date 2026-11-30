-- Prove2me | Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:06.069699+00:00
-- url     : https://prove2.me/theorems/5633391c-8f96-5146-9447-aa353bee7959
-- title:
--   Point At Zero
-- statement:
--   Definitions and structural lemmas for Point At Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointAtZero.lean

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
namespace GlobalTheory.KeyOriginEnlarge
def Fits (T O : Type) [CommRing T] [CommRing O] [Algebra T O] [Algebra (Polynomial T) O]
    (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A] (i : A →+* T)
    (EA : Type) [CommRing EA] [Algebra (Polynomial A) EA] [Algebra A EA]
    (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
    (ψA : GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA) →+* GlobalTheory.LocAcyc.GenFib T O)
    (DA : Type) [CommRing DA] [Algebra (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)) DA]
    (actA : Multiplicative (ZMod q) →* (DA ≃ₐ[GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)] DA)) :
    Prop :=
  Function.Injective i ∧ IsLocalHom i ∧ IsUnit (q : A) ∧
    QA.comap (algebraMap (Polynomial A) EA) = GlobalTheory.KeyOriginCut.originIdeal A ∧
    jA.comp (algebraMap (Polynomial A) (Localization.AtPrime QA)) =
      (algebraMap (Polynomial T) O).comp (Polynomial.mapRingHom i) ∧
    ψA.comp (algebraMap (Localization.AtPrime QA) (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA))) =
      (algebraMap O (GlobalTheory.LocAcyc.GenFib T O)).comp jA ∧
    GlobalTheory.KeyOriginCut.IsZTorsor (GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA)) DA q actA
def Retracts (T O : Type) [CommRing T] [CommRing O] [Algebra T O] [Algebra (Polynomial T) O]
    (A : Type) [CommRing A] (i : A →+* T)
    (EA : Type) [CommRing EA] [Algebra (Polynomial A) EA] [Algebra A EA]
    (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
    (ρ : Localization.AtPrime QA →+* A) : Prop :=
  ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A ∧
    RingHom.ker ρ = Ideal.span {algebraMap (Polynomial A) (Localization.AtPrime QA) Polynomial.X} ∧
    ∀ x : Localization.AtPrime QA,
      algebraMap T O (i (ρ x)) - jA x ∈ Ideal.span {algebraMap (Polynomial T) O Polynomial.X}
def PointAtZero (A R D : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing D]
    [Algebra (GlobalTheory.LocAcyc.GenFib A R) D] (ρ : R →+* A) : Prop :=
  letI := GlobalTheory.KeyOriginNoeth.closureAlg A R D
  ∃ s : GlobalTheory.KeyOriginNoeth.closure A R D →+* FractionRing A,
    s.comp (algebraMap R (GlobalTheory.KeyOriginNoeth.closure A R D)) = (algebraMap A (FractionRing A)).comp ρ
end GlobalTheory.KeyOriginEnlarge


