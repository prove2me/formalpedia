-- Prove2me | Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:43.653541+00:00
-- url     : https://prove2.me/theorems/11e15f3c-fe46-5503-b6e8-7eacb9850e02
-- title:
--   Uniformizer Unit And QFactor
-- statement:
--   Definitions and structural lemmas for Uniformizer Unit And QFactor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniformizerUnitAndQFactor.lean

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
section
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
end
section Red
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
end Red
section Split
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
def ftE (T : LocLat G Qp LL O) {r : ℕ} (e' : Fin r → W.DD T) (Z : Matrix (Fin r) (Fin r) (PowerSeries O))
    (k : Fin r) : W.DD T :=
  ∑ m, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (Z m k) • ((W.φD T) ^ 1) (e' m)
def gE (T : LocLat G Qp LL O) (h c : ℕ) {r : ℕ} (e' : Fin r → W.DD T)
    (Z : Matrix (Fin r) (Fin r) (PowerSeries O)) (k : Fin r) : W.DD T :=
  (Ring.inverse (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W))) ^ c •
    (Formalism.MainNotions.LiftingTheory.qp W ^ h • ftE W T e' Z k)
def ZProps (T : LocLat G Qp LL O) (i : ZMod n) (X σ : ℕ) {r : ℕ} (e' : Fin r → W.DD T)
    (he' : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsBas W T (i - 1) e') (Z : Matrix (Fin r) (Fin r) (PowerSeries O)) : Prop :=
  (∀ m k, PowerSeries.constantCoeff (Z m k) = if m = k then ((PD.p : ℕ) : O) ^ σ else 0) ∧
  ∀ k (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ d,
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T (i - 1 + ((1 : ℕ) : ZMod n)) ζ (ftE W T e' Z k) d →
    ∀ s : ℤ, s < X → d s = if s = 0 then (PD.p : LL) ^ σ • ιV PD (LL := LL) (V := T.V)
      ((φVB PD (LL := LL) (V := T.V))^[1] (W.cmp T ⟨e' k, (he'.1 k).1⟩)) else 0
def GMem : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ i ∈ evens n d,
      ∀ (e' : Fin (finrank LL T₂.V) → W.DD T₂) (m' : ℕ) (u : Fin m' → ℤ)
        (had : AdaptData W T₂ i (b i + S) η m e' m' u) (σ : ℕ) (Z : Matrix _ _ (PowerSeries O)),
        ZProps W T₂ i (b i + S + η) σ e' had.1 Z →
        ∀ (j : Fin m') (hmr : m' ≤ finrank LL T₂.V),
          gE W T₂ (b i + S) ((b i + S : ℕ) + u j).toNat e' Z (Fin.castLE hmr j) ∈ NDl W T₂ i
def DetAlg : Prop :=
  ∀ (d : ℕ) (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (b : ZMod n → ℕ) (S η m : ℕ),
    SetCS W d T₁ T₂ F b S η m → ∀ i ∈ evens n d,
      ∀ (e' : Fin (finrank LL T₂.V) → W.DD T₂) (m' : ℕ) (u : Fin m' → ℤ)
        (had : AdaptData W T₂ i (b i + S) η m e' m' u) (σ : ℕ) (Z : Matrix _ _ (PowerSeries O)),
        σ ≤ 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ →
        (∀ m₁ k, PowerSeries.constantCoeff (Z m₁ k) = if m₁ = k then ((PD.p : ℕ) : O) ^ σ else 0) →
        (∀ (j : Fin m') (hmr : m' ≤ finrank LL T₂.V),
          gE W T₂ (b i + S) ((b i + S : ℕ) + u j).toNat e' Z (Fin.castLE hmr j) ∈ NDl W T₂ i) →
        ∃ (r : ℕ) (red : ↥(NDl W T₂ i) →ₗ[O] (Fin r → O)) (_ : IsRed W T₂ i red)
          (m'' : ℕ) (_ : m'' ≤ m) (g : Fin m'' → W.DD T₂) (_ : ∀ j, g j ∈ NDl W T₂ i)
          (cols : Fin r → ↥(NDl W T₂ i)),
          (∀ k, ((cols k : ↥(NDl W T₂ i)) : W.DD T₂) ∈ QhP W T₂ i (b i + S) ∨
            ∃ j, ((cols k : ↥(NDl W T₂ i)) : W.DD T₂) = g j) ∧
          ∃ V : ℕ, V ≤ finrank LL T₂.V * S + 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ * m ∧
            (Matrix.of fun l k => red (cols k) l).det ∣ ((PD.p : ℕ) : O) ^ V
end Split
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS


