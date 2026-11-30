-- Prove2me | Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:25.986568+00:00
-- url     : https://prove2.me/theorems/829fdb53-b8d9-4545-8495-6571131f8816
-- title:
--   Bridge Count E
-- statement:
--   Definitions and structural lemmas for Bridge Count E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCountE.lean

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_b0.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplitsCompletelyIff
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_a5.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_WeightedProjectionSumSelfAdjoint
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Theorems.hex_f5.hex_47.Thm_Formalism_DoubleCosetMeasures_P_GLRed_red_surj
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory
namespace AutInst
variable (I : AutInst)
open Classical in

def IsLevelCharIdem (μf : Measure I.Gf) (g₀ : ℕ) (e : I.Gf → ℂ) : Prop :=
  ∃ (K'' : Subgroup I.Gf) (χ : I.Gf → ℂ), IsOpen (K'' : Set I.Gf) ∧ IsCompact (K'' : Set I.Gf) ∧
    (K'' : Set I.Gf) ⊆ I.Kset ∧ (∀ k ∈ K'', I.UnipMod g₀ k) ∧
    (∀ k ∈ K'', ∀ k' ∈ K'', χ (k * k') = χ k * χ k') ∧ (∀ k ∈ K'', ‖χ k‖ = 1) ∧
    ∀ x, e x = if x ∈ K'' then (χ x)⁻¹ / ((μf (K'' : Set I.Gf)).toReal : ℂ) else 0
end AutInst
namespace CountE
open Formalism.MainNotions.PlaceDegreeData NumberField
variable (P : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop)
def CountIdempotentsClass (_D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C c cb : ℝ) : Prop :=
  ∀ (I : AutInst) (b : ℝ) (lam : InfinitePlace I.F → Fin I.n → ℝ) (g g₀ : ℕ) (e : I.Gf → ℂ)
    (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
    [∀ v, CompleteSpace (H v)] (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v)) (w : ∀ v, H v)
    (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs]
    (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs) (μf : Measure I.Gf) [SigmaFinite μf]
    (fund : Set I.GA) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
    (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund) (h : ℝ),
    HidaSetting I n₀ A b lam μf g g₀ e → P I μf g₀ e → CountData I lam σ w σs tens μf fund R e Re →
    (∀ v, Formalism.QuantumDeterminants.GapAtLeast (I.ε v) (lam v) h) →
    C * (I.n : ℝ) ^ 19 * (I.f : ℝ) ^ 5 * Real.log (b * I.rd) ≤ h →
    Real.log (I.f : ℝ) ≤ Real.sqrt (I.n : ℝ) →
    Real.log (Real.log b) ≤ cb * (I.n : ℝ) * (I.f : ℝ) * Real.log (I.n : ℝ) →
    |(I.Dcount σs μf fund R Re : ℝ) - I.Dstar (fdegAll I σ w) μf fund e| ≤
      Real.exp (-c * (I.n : ℝ) * (I.f : ℝ) * Real.log (I.n : ℝ)) * I.Dstar (fdegAll I σ w) μf fund e
def RowsTieP (D : Formalism.BasicNotions.D7) (X : RowsAut) : Prop := RowsTie D X ∧ P X.I X.μf X.g₀ X.e
def CountRowsClass (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C c cb : ℝ) : Prop :=
  ∀ (X : RowsAut) (b h : ℝ), RowsTieP P D X → HidaSetting X.I n₀ A b X.lam X.μf X.g X.g₀ X.e →
    (∀ v, Formalism.QuantumDeterminants.GapAtLeast (X.I.ε v) (X.lam v) h) →
    C * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * Real.log (b * D.host.rdE) ≤ h →
    Real.log (D.R.f : ℝ) ≤ Real.sqrt (D.R.r : ℝ) →
    Real.log (Real.log b) ≤ cb * (D.R.r : ℝ) * (D.R.f : ℝ) * Real.log (D.R.r : ℝ) →
    |(D.what₂.Dall : ℝ) - D.what₂.Dstar| ≤
      Real.exp (-(c * (D.R.r : ℝ) * (D.R.f : ℝ) * Real.log (D.R.r : ℝ))) * D.what₂.Dstar
def CountAllPointsClass {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (n₀ : ℕ) (A C c cb : ℝ) : Prop :=
  0 < c ∧ 0 < cb ∧ ∀ x (i : Fm.Ix x), CountIdempotentsClass P (Fm.D x i) n₀ A C c cb
def CountRowsClassFamily {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (n₀ : ℕ) (A C c cb : ℝ) : Prop :=
  0 < c ∧ 0 < cb ∧ ∀ x (i : Fm.Ix x), CountRowsClass P (Fm.D x i) n₀ A C c cb
def CountFamilyClassStatement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ) : Prop :=
  admF4 Fm ∧ admF5 Fm ∧ admF6 Fm ∧ admF7 Fm Cres ∧ admF8 Fm → FamilyDiscreteSeriesDecay Fm → ConclusionF2 Fm n₀ A Cb →
    CountAllPointsClass P Fm n₀ A C c cb
def ShareFamilyAtConstant {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ) : Prop :=
  AdmF Fm Cres →
    FamilyLowestKTypeFormula Fm ∧ FamilyDiscreteSeriesDecay Fm ∧ FamilyMatrixCoefficientL1 Fm ∧ FamilyAbstractProjectorEveryMember Fm ∧ FamilyLocalProjectorEveryMember Fm ∧ ConclusionF2 Fm n₀ A Cb ∧ CountAllPointsClass P Fm n₀ A C c cb
section Count
open Finset
variable {D : D7}
end Count
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Family
abbrev PLev : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop := fun I μf g₀ e => I.IsLevelCharIdem μf g₀ e
end CountE
open Classical in

def IsCharIdemFin {G : Type} [Group G] (f : MonoidAlgebra ℂ G) : Prop :=
  ∃ (U : Subgroup G) (χ : G → ℂ), (∀ a ∈ U, ∀ b ∈ U, χ (a * b) = χ a * χ b) ∧ (∀ a ∈ U, ‖χ a‖ = 1) ∧
    ∀ a, f.coeff a = if a ∈ U then (χ a)⁻¹ / (Nat.card U : ℂ) else 0
namespace AutInst
variable (I : AutInst)
structure RedDatum (g₁ g₂ : ℕ) : Type 1 where
  G₁ : Type
  G₂ : Type
  [grp₁ : Group G₁]
  [grp₂ : Group G₂]
  [fin₁ : Fintype G₁]
  [fin₂ : Fintype G₂]
  red : I.Gf → G₁ × G₂
  red_mul : ∀ x ∈ I.Kset, ∀ y ∈ I.Kset, red (x * y) = red x * red y
  red_surj : ∀ a : G₁ × G₂, ∃ x ∈ I.Kset, red x = a
  red_fib₁ : ∀ x ∈ I.Kset, ∀ y ∈ I.Kset, ((red x).1 = (red y).1 ↔ x⁻¹ * y ∈ I.Kg g₁)
  red_fib₂ : ∀ x ∈ I.Kset, ∀ y ∈ I.Kset, ((red x).2 = (red y).2 ↔ x⁻¹ * y ∈ I.Kg g₂)
attribute [instance] RedDatum.grp₁ RedDatum.grp₂ RedDatum.fin₁ RedDatum.fin₂
open Classical in

def IsCountIdem (μf : Measure I.Gf) (g₀ : ℕ) (e : I.Gf → ℂ) : Prop :=
  ∃ (a b p : ℕ) (R : I.RedDatum (g₀ ^ a) (p ^ b)) (f₀ : MonoidAlgebra ℂ R.G₁) (z ε₂ : MonoidAlgebra ℂ R.G₂),
    p.Prime ∧ p ≠ g₀ ∧ IsCharIdemFin f₀ ∧ (∀ x ∈ I.Kset, f₀.coeff (R.red x).1 ≠ 0 → I.UnipMod g₀ x) ∧
    IsCharIdemFin ε₂ ∧ z * z = z ∧ (∀ y : MonoidAlgebra ℂ R.G₂, z * y = y * z) ∧
    ∀ x, e x = if x ∈ I.Kset then
      f₀.coeff (R.red x).1 * (z * ε₂).coeff (R.red x).2 / ((μf (I.Kg (g₀ ^ a) ∩ I.Kg (p ^ b))).toReal : ℂ) else 0
end AutInst
namespace CountE
abbrev PCount : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop :=
  fun I μf g₀ e => I.IsLevelCharIdem μf g₀ e ∨ I.IsCountIdem μf g₀ e
end CountE
end Formalism.MainNotions.S


