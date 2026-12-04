-- Prove2me | Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:27:31.54049+00:00
-- url     : https://prove2.me/theorems/e92503c8-85cf-51b1-9ea0-a8e5edc6cf42
-- title:
--   Is Class Fam
-- statement:
--   Definitions and structural lemmas for Is Class Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClassFam.lean

import Mathlib
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_ba.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateFieldBounds
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColumnNormCompare
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
@[reducible] def numDatumOfParameters (D : D7) (large₂ : SizeData₂ D) : NumDatum where
  R := D.R
  sc := large₂.sc
  H := D.host.toHostAx
  g := D.host.g
  g_prime := D.host.g_prime
  TT := D.host.TT
  Del := ⌊D.s.Del⌋₊
  h0 := ⌈LevelStarExponents.h0 large₂⌉₊
  hc := fun z => D.hc (tauPl D z)
def plRec (D : D7) : RPl D.R ≃ D.what₂.Tau := GlobalTheory.InertCompare.plEquiv D
def codeRec {D : D7} (large₂ : SizeData₂ D) (u : D.what₂.Word) : Code (numDatumOfParameters D large₂) := D.s.letter u
def PageRows {D : D7} (large₂ : SizeData₂ D) (EX : ErrX D) : Prop :=
  (∃ n : ℕ, D.s.Del = n) ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) ∧ (recPrimes EX).PiGCong
def IsClassFam {G K : Type} [Group G] (Xg : Finset (G → K)) : Prop := ∀ χ ∈ Xg, ∀ s t : G, χ (s * t) = χ (t * s)
section Rec
variable {D : D7} (large₂ : SizeData₂ D) {EX : ErrX D} (Ch : Chars (recFields D) (recPrimes EX) D.R.m)
  (mu0 : Fin D.R.m → Formalism.L2.Host.HChar D.host.E) (eta : Formalism.L2.Host.HChar D.host.E)
  (sel : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E))
def Common : Prop :=
  BadPrimesPeriodBound.HostTie EX ∧ BadPrimesPeriodBound.CharTie Ch mu0 eta sel ∧ ConjugateFieldBounds.ParamHyp large₂ EX 25 ∧ PageRows large₂ EX
end Rec
end GlobalTheory.ColumnNormCompare


