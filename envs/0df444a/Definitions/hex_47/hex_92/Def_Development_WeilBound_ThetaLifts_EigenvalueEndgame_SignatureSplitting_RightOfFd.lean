-- Prove2me | Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:05.952293+00:00
-- url     : https://prove2.me/theorems/47926b03-6a4c-57a2-b482-b95e9eba54bd
-- title:
--   Right Of Fd
-- statement:
--   Definitions and structural lemmas for Right Of Fd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
def IsAv {B G : Type} [Group B] [TopologicalSpace B] [MeasurableSpace B] [Mul G] (Γ : Subgroup B) (ι : B → G) (f c : G → ℂ) : Prop :=
  ∀ (μ : Measure B) (𝓕 : Set B), μ.IsHaarMeasure → IsFundamentalDomain Γ 𝓕 μ → μ 𝓕 = 1 → ∀ h, c h = ∫ u in 𝓕, f (ι u * h) ∂μ
structure Lat {B : Type} [Group B] [TopologicalSpace B] (Γ : Subgroup B) : Prop where
  cnt : Countable Γ
  disc : DiscreteTopology Γ
  cov : ∃ C : Set B, IsCompact C ∧ ∀ u, ∃ γ ∈ Γ, γ * u ∈ C
section One
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}
end One
structure Semi {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    (Γ : Subgroup S) (ΓA : Subgroup A) (ΓB : Subgroup B) (j : A →* S) (ι : B →* S) (p : S → A) (π : S →* B) : Prop where
  cj : Continuous j
  cι : Continuous ι
  cp : Continuous p
  cπ : Continuous π
  inj : Function.Injective j
  dec : ∀ s, j (p s) * ι (π s) = s
  πj : ∀ a, π (j a) = 1
  πι : ∀ b, π (ι b) = b
  hA : ∀ a, j a ∈ Γ ↔ a ∈ ΓA
  hB : ∀ b ∈ ΓB, ι b ∈ Γ
  hπ : ∀ s ∈ Γ, π s ∈ ΓB
section Two
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}
variable [IsTopologicalGroup S] [IsTopologicalGroup A] [IsTopologicalGroup B] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSpace B] [BorelSpace S] [BorelSpace A] [BorelSpace B] [LocallyCompactSpace S] [LocallyCompactSpace A]
  [LocallyCompactSpace B] [SecondCountableTopology S] [SecondCountableTopology A] [SecondCountableTopology B]
  [T2Space S] [T2Space A] [T2Space B]
end Two
end PositivityTheory.ThKEnd.Two
end


