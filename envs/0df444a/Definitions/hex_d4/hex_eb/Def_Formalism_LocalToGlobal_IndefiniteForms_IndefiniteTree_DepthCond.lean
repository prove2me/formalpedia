-- Prove2me | Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:24:43.423813+00:00
-- url     : https://prove2.me/theorems/d4ebbb14-54d2-51ef-96d9-e5b2a625cdaf
-- title:
--   Depth Cond
-- statement:
--   Definitions and structural lemmas for Depth Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCond.lean

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
namespace Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
def RoundCore : Prop :=
  ∀ (e₁ e₂ : ℕ) (x : ℝ) (E : ℕ), 1 ≤ e₁ → 1 ≤ e₂ → (E : ℤ) ≤ (e₁ : ℤ) * ⌈(e₂ : ℝ) * x⌉ →
    (E : ℝ) / ((e₁ : ℝ) * (e₂ : ℝ)) < x + 1 / (e₂ : ℝ)
def NuLevelCore : Prop :=
  ∀ (g T ν D D' : ℝ), 3 ≤ g → 0 ≤ T → ν ≤ D / (g - 1) → T * D ≤ D' → D' < (g - 2) / 2 → T * ν < 1 / 2
def LevelCore : Prop :=
  ∀ (e T ν s n X : ℝ), 2 ≤ e → 1 ≤ T → T * ν < 1 / 2 → 0 ≤ s → X < T * (ν + 1) + 1 / e → X - (n + s) ≤ 2 * T - n
def RamCore : Prop :=
  ∀ (l T ν s s' D D' C k B X : ℝ), 1 < l → 0 ≤ T → ν ≤ D / (l - 1) → 0 ≤ s' → T * D ≤ D' → D' ≤ C * k * B →
    C * k ≤ l - 1 → 0 ≤ B → X < T * (ν + s + 1) + 1 → X - (T * s + s') ≤ B + T + 1
def FjPCore : Prop :=
  ∀ (Nd : NumDatum) (j p : ℕ),
    ((p = Nd.g 0 ∨ p = Nd.g 1) → Nd.FjP j p = Nd.FTypeG j) ∧
    (p ≠ Nd.g 0 → p ≠ Nd.g 1 → (p ∈ Nd.H.small ∨ p = Nd.q) → Nd.FjP j p = 0) ∧
    (p ≠ Nd.g 0 → p ≠ Nd.g 1 → p ≠ 2 → p ≠ Nd.q → p = Nd.d → Nd.FjP j p = Nd.FRamD j)
def FRamDCore : Prop :=
  ∀ (Nd : NumDatum) (j : ℕ) (b : ℝ), 1 ≤ Nd.R.k →
    (∀ t : Nd.R.A, 0 ≤ Nd.w j (false, t) ∧ 0 ≤ Nd.w j (true, t) ∧ min (Nd.w j (false, t)) (Nd.w j (true, t)) ≤ 2 * b) →
    -((Nd.R.n : ℝ) * (((Nd.R.k : ℝ) - 1) * b)) ≤ Nd.FRamD j ∧ Nd.FRamD j ≤ 0
section Record
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
def TieT (O : OnObj S P c) (TO : ℕ) : Prop := O.T = (TO : ℝ)
def TieE (O : OnObj S P c) (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ) (ν : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) : Prop :=
  AtPair S fun v => 1 ≤ e₁ v ∧ 1 ≤ e₂ v ∧ ramw v = (e₁ v : ℤ) * (e₂ v : ℤ) ∧
    ∀ j, (O.E v j : ℤ) ≤ (e₁ v : ℤ) * ⌈(e₂ v : ℝ) * O.T * (ν v j + if plc v ∈ O.Bad then 1 else 0)⌉
def ContentEqualsDatumContent (N : IndefNum Bs) (Nd : NumDatum) (ι : Bs.J → ℕ) : Prop := ∀ w j, N.F0 w j = Nd.Fj (ι j) w
def TiePrimes (O : OnObj S P c) (Nd : NumDatum) : Prop := O.g1 = Nd.g 0 ∧ O.g2 = Nd.g 1 ∧ O.q1 = Nd.q ∧ O.dd = Nd.d ∧ O.sm = Nd.H.small
def TieFK (O : OnObj S P c) (Nd : NumDatum) : Prop := O.f = 2 * (Nd.R.n : ℝ) ∧ O.k = (Nd.R.k : ℝ)
def NuLevel (O : OnObj S P c) (ν : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL : Bs.J → ℝ) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.g1 ∨ plc w = O.g2) → ∀ j,
    ν w j ≤ DL j / ((plc w : ℝ) - 1) ∧ ν (conjPl w) j ≤ DL j / ((plc w : ℝ) - 1)
def DegScale (O : OnObj S P c) (DL Dk : Bs.J → ℝ) : Prop := ∀ j, O.T * DL j ≤ Dk j
def DegLevelPage (O : OnObj S P c) (Dk : Bs.J → ℝ) : Prop :=
  ∀ j, Dk j < ((O.g1 : ℝ) - 2) / 2 ∧ Dk j < ((O.g2 : ℝ) - 2) / 2
def RamLevel (O : OnObj S P c) (e₂ : HeightOneSpectrum (𝓞 K) → ℕ) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.g1 ∨ plc w = O.g2) → (plc w : ℝ) - 1 ≤ e₂ w ∧ (plc w : ℝ) - 1 ≤ e₂ (conjPl w)
def SigmaLevel (O : OnObj S P c) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.g1 ∨ plc w = O.g2) → ∀ j,
    (∃ s : ℝ, 0 ≤ s ∧ (vw w (O.σ w j) : ℝ) / (ramw w : ℝ) = O.nn w j + s) ∧
    (∃ s : ℝ, 0 ≤ s ∧ (vw (conjPl w) (O.σ (conjPl w) j) : ℝ) / (ramw (conjPl w) : ℝ) = O.nn (conjPl w) j + s)
def NnLevel (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.g1 ∨ plc w = O.g2) → ∀ j,
    O.nn w j + O.nn (conjPl w) j = ((Nd.Dplus (ι j) + Nd.Dminus (ι j) : ℚ) : ℝ)
def TieScale (S : IndefData Df) (ν νW sW : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) : Prop :=
  AtPair S fun v => ∀ j, ν v j = νW v j + sW v j
def TieSigma (O : OnObj S P c) (sW s1 : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) : Prop :=
  AtPair S fun v => ∀ j, (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.T * sW v j + s1 v j
def CrudeRam (O : OnObj S P c) (νW : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL : Bs.J → ℝ) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.q1 ∨ plc w = O.dd) → ∀ j,
    νW w j ≤ DL j / ((plc w : ℝ) - 1) ∧ νW (conjPl w) j ≤ DL j / ((plc w : ℝ) - 1)
def SprimeRam (O : OnObj S P c) (s1 : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) : Prop :=
  ∀ w ∈ S.Tw, (plc w = O.q1 ∨ plc w = O.dd) → ∀ j, 0 ≤ s1 w j ∧ 0 ≤ s1 (conjPl w) j
def DegWeight (O : OnObj S P c) (Dk : Bs.J → ℝ) (C₀ : ℝ) : Prop := ∀ j, Dk j ≤ C₀ * O.k * O.sB j
def PageRam (O : OnObj S P c) (C₀ : ℝ) : Prop := C₀ * O.k ≤ (O.q1 : ℝ) - 1 ∧ C₀ * O.k ≤ (O.dd : ℝ) - 1
def WtRam (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ) : Prop :=
  ∀ j (t : Nd.R.A), 0 ≤ Nd.w (ι j) (false, t) ∧ 0 ≤ Nd.w (ι j) (true, t) ∧
    min (Nd.w (ι j) (false, t)) (Nd.w (ι j) (true, t)) ≤ 2 * O.bp
end Record
end Formalism.L2.Indef.Tree.DepthCond


