-- Prove2me | Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
-- name    : Formalism_LocalToGlobal_Divisibility_NumbersLemmas
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T05:33:05.658872+00:00
-- url     : https://prove2.me/theorems/a207a05e-10d6-5ca3-b36a-19b19ad81a5a
-- title:
--   Numbers Lemmas
-- statement:
--   Definitions and structural lemmas for Numbers Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Theorems.hex_13.hex_ba.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerExists
import Theorems.hex_0b.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_h_injective_ac6f7ae456b6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
namespace NumDatum
variable (N : NumDatum)
section Cases
variable (j : ℕ) {p : ℕ}
end Cases
def FjConj : Prop :=
  ∀ (N : NumDatum) (K : Type) [Field K] [NumberField K] [StarRing K] (j : ℕ) (w : HeightOneSpectrum (𝓞 K)),
    N.Fj j (Formalism.DivisionValues.conjPl w) = N.Fj j w
def RowsArePartitions : Prop :=
  ∀ (N : NumDatum) (j : ℕ), 1 ≤ j → j ≤ N.R.m → ∀ z : RPl N.R,
    (∀ i, i + 1 < (N.R.sigW j).1 → N.aPlus j z (i + 1) ≤ N.aPlus j z i) ∧
    1 ≤ N.aPlus j z ((N.R.sigW j).1 - 1) ∧
    (∀ c, c + 1 < (N.R.sigW j).2 → N.aMinus j z c ≤ N.aMinus j z (c + 1)) ∧
    (0 < (N.R.sigW j).2 → 1 ≤ N.aMinus j z 0)
def ChiKIsKronecker : Prop :=
  ∀ N : NumDatum, (∀ n : ℕ, Odd n → N.chiK (n : ZMod N.d) = ((jacobiSym (-(N.d : ℤ)) n : ℤ) : ℂ)) ∧
    N.chiK (2 : ZMod N.d) = 1
def FoPlaces : Prop :=
  ∀ (N : NumDatum) (K : Type) [Field K] [NumberField K],
    (∀ j, (Function.support fun w : HeightOneSpectrum (𝓞 K) =>
      Formalism.DivisionValues.lw w * ((Formalism.EigenvalueLevelCeiling.ramw w : ℝ) * N.Fj j w)).Finite) ∧
    ∑ j ∈ N.lifts, ∑ᶠ w : HeightOneSpectrum (𝓞 K), Formalism.DivisionValues.lw w * ((Formalism.EigenvalueLevelCeiling.ramw w : ℝ) * N.Fj j w) = N.Fo
def FInertGe : Prop :=
  ∀ (N : NumDatum) (j p : ℕ), p.Prime → (N.cls p = PrimeClass.inertClass ∨ N.cls p = PrimeClass.signal) →
    (∀ z, 0 ≤ N.w j z) →
    ∑ z : RPl N.R, ((N.R.k : ℝ) - 1) * N.w j z / ((p : ℝ) ^ 2 - 1) ≤ N.FInert j p
def FInertFlat : Prop :=
  ∀ (N : NumDatum) (j p : ℕ), p.Prime → (N.cls p = PrimeClass.inertClass ∨ N.cls p = PrimeClass.signal) →
    (∀ z, 0 ≤ N.w j z) → (∀ z z', N.w j z' ≤ (p : ℝ) * N.w j z) →
    N.FInert j p = ∑ z : RPl N.R, ((N.R.k : ℝ) - 1) * N.w j z / ((p : ℝ) ^ 2 - 1)
def HookLower : Prop :=
  ∀ (N : NumDatum) (j : ℕ), 1 ≤ j → j ≤ N.R.m → ∀ z : RPl N.R,
    Formalism.DivisionValues.logFactRows (N.apRows j z) ≤ N.logHook j z
end NumDatum
def HFrobMul : Prop := ∀ (e a b : ℕ), Odd a → Odd b → hFrob e (a * b) = hFrob e a + hFrob e b
def HFrobZero : Prop :=
  ∀ (e p : ℕ), Odd p → (hFrob e p = 0 ↔ (p : ZMod (2 ^ (e + 2))) = 1 ∨ (p : ZMod (2 ^ (e + 2))) = -1)
open Formalism.MainNotions.G
abbrev ofRecord (D : D7) (L : SizeData₂ D) (Del h0 : ℕ) : NumDatum where
  R := D.R
  sc := L.sc
  H := D.host.toHostAx
  g := D.host.g
  g_prime := D.host.g_prime
  TT := D.host.TT
  Del := Del
  h0 := h0
  hc := fun z => D.hc (tauPl D z)
section Record
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
abbrev letterOf (u : D.what₂.Word) : Code (ofRecord D L Del h0) := D.s.letter u
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
def FockDegTie : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (Del h0 : ℕ), DV.KapDef D → ∀ j, 1 ≤ j → j ≤ D.R.m →
    ((fockDeg D j : ℤ) : ℚ) = (ofRecord D L Del h0).Dplus j + (ofRecord D L Del h0).Dminus j
open Classical in

abbrev codeOf : Finset (Code (ofRecord D L Del h0)) := Finset.univ.image (letterOf D L Del h0)
theorem codeOf_nonempty : (codeOf D L Del h0).Nonempty :=
  ⟨letterOf D L Del h0 D.u₀, by unfold codeOf; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
end Record
theorem hostHypEx : HostHyp 11 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num
theorem layerEx : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ζ a b : L), Formalism.TwoAdicCyclotomicDecomposition.IsLayer (2 + 2) 11 7 ζ a b :=
  Formalism.TwoAdicCyclotomicDecomposition.layerExists 4 11 7
def hostEx : Formalism.HC.HostAx Examples₂.R0.toFrame :=
  @Formalism.HC.D7.hostAx Examples₂.R0.toFrame Examples₂.exampleRanks_h_injective 11 7 hostHypEx le_rfl layerEx.choose layerEx.choose_spec.choose
    layerEx.choose_spec.choose_spec.choose _ _ _
    layerEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
def numEx : NumDatum where
  R := Examples₂.R0
  sc := { x := 2, eps := 1 / 100, one_lt_alt := by norm_num, eps_pos := by norm_num, eps_lt := by norm_num,
          J := 1, one_le_J := le_rfl }
  H := hostEx
  g := ![3697, 7393]
  g_prime := by
    intro i
    fin_cases i
    · show Nat.Prime 3697
      norm_num
    · show Nat.Prime 7393
      norm_num
  TT := {0}
  Del := 1
  h0 := 18
  hc := fun _ => Examples₂.hc0
end Formalism.L2.DIV
end


