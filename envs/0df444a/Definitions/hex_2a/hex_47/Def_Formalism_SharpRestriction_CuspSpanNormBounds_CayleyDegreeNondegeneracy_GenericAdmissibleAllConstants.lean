-- Prove2me | Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:17.206326+00:00
-- url     : https://prove2.me/theorems/2a47acab-9653-5cb5-8639-03b37562407e
-- title:
--   Generic Admissible All Constants
-- statement:
--   Definitions and structural lemmas for Generic Admissible All Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section SW
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
def localGramProduct (Z : GramM D) : ℝ :=
  (∏ τ, Cnt.Gz D (Tu D u) (Tu D u') Z τ) * ((gS D : ℝ)⁻¹) ^ (D.R.m * D.R.f)
def sublatticesOfDet (L0 : LatticeW D) (j : ℕ) (G : ℝ) : Set (LatticeW D) :=
  {P | P ≤ L0 ∧ latticeRank D P = j ∧ latticeDetW D P = G}
def classWeightAlt : ℝ :=
  (2 * (D.R.k : ℝ) * D.host.rdE ^ ((1 : ℝ) / 2)) ^ D.R.f * (classNumber D.host.E : ℝ) * 2 ^ D.R.f
def GenericThetaWeak (C' Cl Cg cb Cu cT CT C0 A C : ℝ) : Prop :=
  Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ Z : GramM D, RelZ D Z →
  ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' → IsGeneric Λ (gS D) (lf D F0) F' → ZEquiv (ZhatL (lf D F0) F') Z →
    latticeTraceOnW D (lf D F0) (Thp Λ (lf D F0) F') ≤ L0X D Λ (lf D F0) ∧
    latticeRank D (latticeTraceOnW D (lf D F0) (Thp Λ (lf D F0) F')) = D.R.k - 1 ∧
    latticeDetW D (latticeTraceOnW D (lf D F0) (Thp Λ (lf D F0) F')) = localGramProduct D u u' Z ∧
    1 ≤ localGramProduct D u u' Z ∧ localGramProduct D u u' Z ≤ HHZ D large₂.sc.b C Z
def SublatticeMeanBound (C' Cl Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
  ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
  ∀ what₂ : Finset (LatV D), IsRowReps D F0 what₂ → ∀ G HH : ℝ, 1 ≤ G → G ≤ HH → NT D u ≤ HH →
    MeanLe D F0 what₂ (fun Λ => (sublatticesOfDet D (L0X D Λ (lf D F0)) (D.R.k - 1) G).encard)
      (LatticeSumBounds.nTot D.R.k D.R.f D.host.v G (NT D u) * NT D u * G ^ (cF D.R.f) * G *
        (classWeightAlt D * HH ^ (11 + 3 * Real.logb 2 D.R.f)))
def SameTermEquivalence : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : LatV D),
    Equivalence (TEqv D Λ (lf D F0) : FlagU D u' → FlagU D u' → Prop)
end SW
section W0
variable (D : D7) (large₂ : SizeData₂ D)
end W0
section SWF
variable {eps : ℝ} (Fm : FamP eps)
def SublatticeMeanFamily (Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  OwnEv Fm fun C' Cl x i => ∀ u u', SublatticeMeanBound (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A
def GenericThetaWeakFamily (Cg cb Cu cT CT C0 A : ℝ) : Prop :=
  ∃ C₀ : ℝ, ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ u u',
    GenericThetaWeak (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A C
end SWF
end Formalism.MainNotions.BridgeLemma₂
end


