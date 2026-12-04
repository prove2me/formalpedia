-- Prove2me | Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:35:26.981333+00:00
-- url     : https://prove2.me/theorems/1183565b-e2a9-59ad-b254-2a049b613fa1
-- title:
--   Norm Generator Iff Principal
-- statement:
--   Definitions and structural lemmas for Norm Generator Iff Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormGeneratorIffPrincipal.lean

import Mathlib
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SplitOfFactorisation
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NoCommonZeroCompare
section Quadratic
structure IsQuad {R : Type} [CommRing R] (c : R →+* R) (w : R) (k : ℤ) (d : ℕ) : Prop where
  prime : d.Prime
  four : 4 * k = 1 + d
  sq : w * w = w - k
  conj : c w = 1 - w
  span : ∀ x : R, ∃ a b : ℤ, x = a + b * w
  indep : ∀ a b : ℤ, (a : R) + b * w = 0 → a = 0 ∧ b = 0
variable {R : Type} [CommRing R] {c : R →+* R} {w : R} {k : ℤ} {d : ℕ}
end Quadratic
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators GlobalTheory.HostCompare
section Level
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end Level
section Points
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
end Points
section Record
variable {D : D7}
end Record
def LongOn (P : ∀ (D : D7) (T : Top D) (j : ℕ), WeightFamilies.Wt D j → ℕ → Prop) : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) (w : WeightFamilies.Wt D j) (α : 𝓞 D.host.E) (q : ℕ),
    P D T j w q → D.R.r ≤ w.n → IsJetLevel T.Q.l α q → 4 * WeightAlgebra.DF w + 4 ≤ q →
    ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ →
      NoCommonZero (T.Q.Xo j) T.Q.c σ (gens (T.Q.Xo j) T.Q.c (T.nab j) α (wtA w) w.n)
def IsFull (D : D7) (T : Top D) (j : ℕ) (w : WeightFamilies.Wt D j) (q : ℕ) : Prop :=
  q = T.Q.l.M ∧ LastPos (T.Q.Dw j) (wtA w)
def IsRest (D : D7) (T : Top D) (j : ℕ) (w : WeightFamilies.Wt D j) (q : ℕ) : Prop :=
  q = D.host.g 0 ∨ q = D.host.g 1 ∨ ¬ LastPos (T.Q.Dw j) (wtA w)
end GlobalTheory.NoCommonZeroCompare


