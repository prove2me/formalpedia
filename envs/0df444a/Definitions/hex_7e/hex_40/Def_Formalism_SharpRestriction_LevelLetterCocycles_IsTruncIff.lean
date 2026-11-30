-- Prove2me | Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T20:36:13.981544+00:00
-- url     : https://prove2.me/theorems/7e404a41-151c-5d91-bd06-8c10d3360a69
-- title:
--   Is Trunc Iff
-- statement:
--   Definitions and structural lemmas for Is Trunc Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IsTruncIff.lean

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN eY IsRem fMX pullJ IsSer IsTrunc TCase)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def IsSerZ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : W.DD T)
    (c : ℕ → W.DD T) : Prop :=
  c 0 = 0 ∧ (∀ y, DL W T i (c y) ∧ c y ∈ W.N T) ∧
    ∀ K : ℕ, ∃ j : ℕ, InPN W T K (((PD.p : ℕ) : O) ^ j •
      (((PD.p : ℕ) : O) ^ eY PD.p K • ζ -
        ∑ y ∈ Finset.range K, ((PD.p : ℕ) : O) ^ (eY PD.p K - eY PD.p y) •
          (W.γ T (W.π₀ ^ y • c y) - W.π₀ ^ y • c y)))
def IsTrZ (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (j M X σ : ℕ)
    (ζ t : W.DD T) : Prop :=
  ∃ (c : ℕ → W.DD T) (r s : ℕ → LetA O n), IsSerZ W T i ζ c ∧
    (∀ y, IsRem W j M X y (r y) ∧
      ((PD.p : ℕ) : LetA O n) ^ eY PD.p y * s y = ((PD.p : ℕ) : LetA O n) ^ σ * r y) ∧
    t = ∑ y ∈ Finset.range (max M X + 1), s y • ((W.φD T) ^ j) (c y)
def TTool2Z [NeZero n] (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 11 ≤ PD.p → ∀ (j M X σ : ℕ), TCase PD.p j M X σ →
  ∀ (T : LocLat G Qp LL O), IsCrys PD T.ρ → ∀ (i : ZMod n),
    (∀ ζ, DL W T i ζ → InPN W T 1 ζ → ∃ t, IsTrZ W T i j M X σ ζ t) ∧
    (∀ ζ t, DL W T i ζ → InPN W T 1 ζ → IsTrZ W T i j M X σ ζ t →
      DL W T (i + (j : ZMod n)) t ∧ t ∈ pullJ W T i j ∧
      ∃ p ∈ pullJ W T i j,
        ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) ζ - (W.γ T t - t) = fMX W M X • p) ∧
    (∀ (a a' : O) (ζ ζ' t t' t'' : W.DD T), DL W T i ζ → InPN W T 1 ζ → DL W T i ζ' →
      InPN W T 1 ζ' → IsTrZ W T i j M X σ ζ t → IsTrZ W T i j M X σ ζ' t' →
      IsTrZ W T i j M X σ (a • ζ + a' • ζ') t'' →
      ∃ p ∈ pullJ W T i j, t'' - (a • t + a' • t') = fMX W M X • p) ∧
    (∀ ζ t, DL W T i ζ → InPN W T M ζ → j = 1 → X ≤ (PD.p - 1) * M →
      IsTrZ W T i j M X σ ζ t → ∃ p ∈ pullJ W T i j, t = fMX W M X • p)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
end


