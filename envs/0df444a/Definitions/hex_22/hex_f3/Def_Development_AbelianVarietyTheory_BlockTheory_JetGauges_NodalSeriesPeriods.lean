-- Prove2me | Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:42.191906+00:00
-- url     : https://prove2.me/theorems/22f3e76c-7f8d-4b39-bf2f-ed2c1b56ae2c
-- title:
--   Nodal Series Periods
-- statement:
--   Definitions and structural lemmas for Nodal Series Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
abbrev Qbar : Type := ↥(algebraicClosure ℚ ℂ)
abbrev Place (p : ℕ) [Fact p.Prime] : Type := Qbar →+* ℂ_[p]
def IsLattice (Λ : AddSubgroup ℂ) : Prop :=
  ∃ L : PeriodPair, L.lattice.toAddSubgroup = Λ
def eisSum (Λ : AddSubgroup ℂ) (k : ℕ) : ℂ :=
  ∑' ω : {ω : ℂ // ω ∈ Λ ∧ ω ≠ 0}, ((ω : ℂ) ^ k)⁻¹
def g₂ (Λ : AddSubgroup ℂ) : ℂ := 60 * eisSum Λ 4
def g₃ (Λ : AddSubgroup ℂ) : ℂ := 140 * eisSum Λ 6
def disc (Λ : AddSubgroup ℂ) : ℂ := g₂ Λ ^ 3 - 27 * g₃ Λ ^ 2
def shortCurve {K : Type} [Field K] (a b : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩
def curveAt {p : ℕ} [Fact p.Prime] (Λ : AddSubgroup ℂ) (h₂ : g₂ Λ ∈ algebraicClosure ℚ ℂ)
    (h₃ : g₃ Λ ∈ algebraicClosure ℚ ℂ) (lam : Place p) : WeierstrassCurve ℂ_[p] :=
  shortCurve (lam ⟨g₂ Λ, h₂⟩) (lam ⟨g₃ Λ, h₃⟩)
abbrev incl (p : ℕ) [Fact p.Prime] : 𝓞_ℂ_[p] →+* ℂ_[p] := algebraMap 𝓞_ℂ_[p] ℂ_[p]
def IsModel {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℂ_[p]) (W : WeierstrassCurve 𝓞_ℂ_[p])
    (C : WeierstrassCurve.VariableChange ℂ_[p]) : Prop :=
  C • E = W.map (incl p) ∧ IsUnit W.Δ
def HasLocalCoefficients {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve 𝓞_ℂ_[p]) : Prop :=
  ∃ k : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] k ∧
    incl p W.a₁ ∈ k ∧ incl p W.a₂ ∈ k ∧ incl p W.a₃ ∈ k ∧ incl p W.a₄ ∈ k ∧ incl p W.a₆ ∈ k
def diffFactor {p : ℕ} [Fact p.Prime] (C : WeierstrassCurve.VariableChange ℂ_[p]) : ℂ_[p]ˣ := C.u
section Expansion
variable {A : Type} [CommRing A] (W : WeierstrassCurve A)
def step (v : A⟦X⟧) : A⟦X⟧ :=
  1 + C W.a₁ * X * v + C W.a₂ * X ^ 2 * v + C W.a₃ * X ^ 3 * v ^ 2 + C W.a₄ * X ^ 4 * v ^ 2
    + C W.a₆ * X ^ 6 * v ^ 3
def vSer : A⟦X⟧ := mk fun n => coeff n ((step W)^[n + 1] 0)
def wSer : A⟦X⟧ := X ^ 3 * vSer W
def epSer : A⟦X⟧ := invOfUnit (vSer W) 1
def numSer : A⟦X⟧ := X * d⁄dX A (epSer W) - 2 * epSer W
def denSer : A⟦X⟧ := -2 * epSer W + C W.a₁ * X * epSer W + C W.a₃ * X ^ 3
def jacSer : A⟦X⟧ :=
  1 - C W.a₁ * X - C W.a₂ * X ^ 2 - 2 * C W.a₃ * wSer W - 2 * C W.a₄ * X * wSer W
    - 3 * C W.a₆ * wSer W ^ 2
def omegaSer : A⟦X⟧ := invOfUnit (jacSer W) 1
end Expansion
def primitive {K : Type} [Field K] [CharZero K] (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n + 1 => coeff n f / (n + 1)
def logSer {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve 𝓞_ℂ_[p]) : ℂ_[p]⟦X⟧ :=
  primitive (PowerSeries.map (incl p) (omegaSer W))
def coordSer {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve 𝓞_ℂ_[p]) (ε₀ : ℂ_[p]ˣ) : ℂ_[p]⟦X⟧ :=
  C ((ε₀⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * logSer W
def IsParameter {A : Type} [CommRing A] (t : A⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ IsUnit (coeff 1 t)
def IsSeriesPeriod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve 𝓞_ℂ_[p]) (ε₀ Ω : ℂ_[p]ˣ) : Prop :=
  ∃ t : 𝓞_ℂ_[p]⟦X⟧, IsParameter t ∧
    coordSer W ε₀ = C (Ω : ℂ_[p]) * (PowerSeries.log ℂ_[p]).subst (PowerSeries.map (incl p) t)
def IsPeriod {p : ℕ} [Fact p.Prime] (Λ : AddSubgroup ℂ) (lam : Place p) (Ω : ℂ_[p]ˣ) : Prop :=
  IsLattice Λ ∧ disc Λ = 1 ∧
    ∃ (h₂ : g₂ Λ ∈ algebraicClosure ℚ ℂ) (h₃ : g₃ Λ ∈ algebraicClosure ℚ ℂ)
      (W : WeierstrassCurve 𝓞_ℂ_[p]) (C : WeierstrassCurve.VariableChange ℂ_[p]),
      IsModel (curveAt Λ h₂ h₃ lam) W C ∧ IsSeriesPeriod W (diffFactor C) Ω
example {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve 𝓞_ℂ_[p]) (h : IsUnit W.Δ) :
    IsModel (W.map (incl p)) W 1 := ⟨one_smul _ _, h⟩
end GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods


