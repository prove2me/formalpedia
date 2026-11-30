-- Prove2me | Definitions.hex_ab.hex_fd.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSubCocycleComponent
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_GammaSubCocycleComponent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:23:38.964159+00:00
-- url     : https://prove2.me/theorems/abfdb512-70d9-59a3-a15d-cbfb1755dc15
-- title:
--   Gamma Sub Cocycle Component
-- statement:
--   Definitions and structural lemmas for Gamma Sub Cocycle Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSubCocycleComponent.lean

import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section Core
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (s₁ σ : ℕ) (yv zv : W.DD T)
  (ms t : ZMod n → W.DD T)
def gammaDefectOfLetterLift (c : ZMod n) : W.DD T :=
  ((PD.p : ℕ) : O) ^ s₁ • ((letE c : LetA O n) • zv) + (W.γ T (ms c) - ms c)
def liftCorrection (c : ZMod n) : W.DD T :=
  ((PD.p : ℕ) : O) ^ σ • W.φD T (ms c) +
    ((PD.p : ℕ) : O) ^ (s₁ + σ) • ((letE (c + 1) : LetA O n) • yv) - t c
def gammaDefectOfLiftCorrection (c : ZMod n) : W.DD T :=
  ((PD.p : ℕ) : O) ^ (s₁ + σ) • ((letE (c + 1) : LetA O n) • zv) +
    (W.γ T (liftCorrection W T s₁ σ yv ms t c) - liftCorrection W T s₁ σ yv ms t c)
def frobeniusShiftDefectOfLiftCorrection (c : ZMod n) : W.DD T :=
  W.φD T (liftCorrection W T s₁ σ yv ms t (c - 2)) +
    ((PD.p : ℕ) : O) ^ (s₁ + σ) • ((letE c : LetA O n) • yv) - ((PD.p : ℕ) : O) ^ σ • ms c
def frobeniusSquareDefectOfLiftCorrection (c : ZMod n) : W.DD T :=
  ((PD.p : ℕ) : O) ^ (s₁ + σ) •
      ((letE (c + 1) : LetA O n) • yv + W.φD T ((letE c : LetA O n) • yv)) +
    W.φD T (W.φD T (liftCorrection W T s₁ σ yv ms t (c - 2))) - liftCorrection W T s₁ σ yv ms t c
def liftCorrectionSum [NeZero n] (d : ℕ) : W.DD T :=
  ∑ c ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.evens n d, (liftCorrection W T s₁ σ yv ms t c +
    ((PD.p : ℕ) : O) ^ (s₁ + σ) • ((letE (c + 2) : LetA O n) • yv) +
      W.φD T (liftCorrection W T s₁ σ yv ms t c))
variable {W T s₁ σ yv zv}
end Core
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I
end


