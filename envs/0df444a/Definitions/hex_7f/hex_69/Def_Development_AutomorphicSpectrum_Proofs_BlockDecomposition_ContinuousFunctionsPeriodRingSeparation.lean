-- Prove2me | Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:38.476368+00:00
-- url     : https://prove2.me/theorems/7f69e005-19e0-5880-9eda-214687da7655
-- title:
--   Continuous Functions Period Ring Separation
-- statement:
--   Definitions and structural lemmas for Continuous Functions Period Ring Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
section Abs
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
def Simple (j : B →+* R) (ev : X → R →+* B) (E : Clopens X → R) (x : R) : Prop :=
  ∀ z, ∃ V : Clopens X, z ∈ V ∧ E V * x = E V * j (ev z x)
def simpleRing (j : B →+* R) (ev : X → R →+* B) (E : Clopens X → R)
    (hmul : ∀ V W, E (V ⊓ W) = E V * E W) : Subring R where
  carrier := {x | Simple j ev E x}
  mul_mem' := by
    intro x y hx hy z
    obtain ⟨V, hV, h⟩ := hx z
    obtain ⟨W, hW, h'⟩ := hy z
    refine ⟨V ⊓ W, ⟨hV, hW⟩, ?_⟩
    rw [hmul, map_mul, map_mul]
    linear_combination (E W * y) * h + (E V * j (ev z x)) * h'
  one_mem' := fun z => ⟨⊤, trivial, by rw [map_one, map_one]⟩
  add_mem' := by
    intro x y hx hy z
    obtain ⟨V, hV, h⟩ := hx z
    obtain ⟨W, hW, h'⟩ := hy z
    refine ⟨V ⊓ W, ⟨hV, hW⟩, ?_⟩
    rw [hmul, map_add, map_add]
    linear_combination E W * h + E V * h'
  zero_mem' := fun z => ⟨⊤, trivial, by rw [map_zero, map_zero]⟩
  neg_mem' := by
    intro x hx z
    obtain ⟨V, hV, h⟩ := hx z
    refine ⟨V, hV, ?_⟩
    rw [map_neg, map_neg]
    linear_combination -h
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}
end Abs
section Gen
variable {l : ℕ} [Fact l.Prime]
variable {A D : PAlg l} {Γ : Type} [TopologicalSpace Γ]
def EE (ind : Clopens Γ → D.A) (n : ℕ) (V : Clopens Γ) : D.Acr n := D.toAcr n (WittVector.teichmuller l (ind V))
end Gen
section Main
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) {Γ : Type} [TopologicalSpace Γ]
def ind (V : Clopens Γ) : A.contR Γ :=
  ⟨Set.indicator (V : Set Γ) 1, fun k => by
    have h : IsLocallyConstant (Set.indicator (V : Set Γ) (1 : Γ → A.A)) := by
      rw [← LocallyConstant.coe_charFn A.A V.isClopen]
      exact LocallyConstant.isLocallyConstant _
    exact h.comp (Ideal.Quotient.mk (Ideal.span {A.pi ^ k}))⟩
end Main
end GlobalTheory.CompanionTheory.ContAcr


