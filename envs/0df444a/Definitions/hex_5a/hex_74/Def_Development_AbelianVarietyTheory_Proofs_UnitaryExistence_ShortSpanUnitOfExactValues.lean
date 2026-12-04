-- Prove2me | Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T22:34:54.356864+00:00
-- url     : https://prove2.me/theorems/5a74d896-9421-55b7-9f66-f9c4ef83b4c6
-- title:
--   Short Span Unit Of Exact Values
-- statement:
--   Definitions and structural lemmas for Short Span Unit Of Exact Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ShortSpanUnitOfExactValues.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_StandardFourierShortSpan
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortSpanCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient GlobalTheory.IndefiniteRowSideFullHecke.StandardFourierShortSpan
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.RamifiedCoverPairIsomorphism hiding IsShortRule shortGen ShortInCusp
open GlobalTheory.GenusLatCompare GlobalTheory.LevelCoverCompare GlobalTheory.ShortDatumEq GlobalTheory.ShortValueCompare GlobalTheory.TransferCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
section Generators
variable {nab : NabV Xo c} (Δ : DeltaDatum Xo c nab)
variable {Δ}
end Generators
section Spans
variable {nab : NabV Xo c} (Δ : DeltaDatum Xo c nab) (hK : ReflexLe Dw c) (nV : ℕ)
def RamifiedExcluded (bad : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ ramPart E → p ∣ bad * Δ.a.l₂.M
def genAway (s : ℕ+) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Set (Rul Xo c) :=
  genOn Δ hK (reps Δ n s) (LevelSpanSeparation.Admissible nV) (harmLat Dw c a) a
variable {Δ}
end Spans
section Claims
variable {nab : NabV Xo c} (Δ : DeltaDatum Xo c nab) (hK : ReflexLe Dw c) (nV : ℕ)
  (cusp : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule c.F (Rul Xo c))
def SpanOn (Q : ((E →+* ℂ) × ℕ → ℕ) → Prop) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), SpanRange Dw l a n → Q a → cusp a n ≤ shortSpanK Δ hK nV a n
def NeZeroOn (Q : ((E →+* ℂ) × ℕ → ℕ) → Prop) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), SpanRange Dw l a n → Q a → cusp a n ≠ ⊥ →
    ∃ f ∈ RamifiedCoverPairIsomorphism.shortGen Δ hK nV a n, f ≠ 0
def SameSpans (bad : ℕ) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Even n →
    Submodule.span c.F (shortGen Xo c nab bad nV a n (toDat Δ n)) = shortSpanK Δ hK nV a n
variable {Δ hK nV}
end Claims
section Std
variable (Xo c) (nab : NabV Xo c)
def ValueLaw {n : ℕ} (N : ℕ) (β κ : c.F) (x0 : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (v : S) (w : (Fin n → LevQ Dw l) → S),
    ShortValAt Xo c nab (x0Dat c x0) ⟨stdLat E n⟩ β N P y v →
    (∀ q, ThValAt Xo c nab y (fun b => levRep (q b)) P (w q)) →
    v = algebraMap c.F S κ * algebraMap c.F S ((Nat.card (Fin n → LevQ Dw l) : c.F))⁻¹ *
      ∑ᶠ q : Fin n → LevQ Dw l, algebraMap c.F S (zetaM c ^ pairL (l := l) x0 fun b => levRep (q b)) * w q
def RuleLaw {n : ℕ} (N : ℕ) (β κ : c.F) (x₀ : Fin n → ConjCl Dw l) (a : (E →+* ℂ) × ℕ → ℕ)
    (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  (∃ w, IsTranslateFamily Xo c nab P w) ∧
    ∀ w, IsTranslateFamily Xo c nab P w → ∀ f : Rul Xo c,
      RamifiedCoverPairIsomorphism.IsShortRule (DeltaDatum.triv Xo c nab) (Lat.std E n) N β x₀ a P f ↔
        f = fun p y => algebraMap c.F p.R κ * fourierComb Xo c x₀ w p y
def WellDefined (V : ∀ (S : Type) [CommRing S] [Algebra c.F S], FrPt Xo c S → S → Prop) : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S), ∃! v, V S y v) ∧
    ∀ (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T) (y : FrPt Xo c S)
      (z : FrPt Xo c T), FrMap φ y z → ∀ v, V S y v → V T z (φ v)
def ValuesWellDefined : Prop :=
  ∀ (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmA c a n → ∀ x : Fin n → Dw.La,
    WellDefined Xo c (fun _ _ _ y v => ThValAt Xo c nab y x P v) ∧
    ∀ (N : ℕ) (β : c.F), (Lat.std E n).Admissible l.M N → β ≠ 0 →
      WellDefined Xo c fun _ _ _ y v => ShortValAt Xo c nab (x0Dat c x) ⟨stdLat E n⟩ β N P y v
variable {Xo c nab}
variable (Xo c nab)
def StdFourierEach : Prop :=
  ∀ (n N : ℕ) (β : c.F) (x₀ : Fin n → ConjCl Dw l) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F),
    IsSeriesData (DeltaDatum.triv Xo c nab) (Lat.std E n) N β a P →
    ∃ u : (𝓞 c.F)ˣ, RuleLaw Xo c nab N β ((u : 𝓞 c.F) : c.F) x₀ a P
def StdValuesExact : Prop :=
  ∀ (n N : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (x0 : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F),
    GenLat.LevOK (⟨stdLat E n⟩ : GenLat E n) N l.M → P ∈ harmA c a n →
    ValueLaw Xo c nab N (betaH (Dw := Dw) c ⟨stdLat E n⟩) (betaH (Dw := Dw) c ⟨stdLat E n⟩)⁻¹ x0 P
variable {Xo c nab}
end Std
end GlobalTheory.ShortSpanCompare


