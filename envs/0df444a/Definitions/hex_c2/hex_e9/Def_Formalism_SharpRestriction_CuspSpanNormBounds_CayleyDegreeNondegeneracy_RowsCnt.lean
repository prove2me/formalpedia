-- Prove2me | Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:45:10.849264+00:00
-- url     : https://prove2.me/theorems/c2e9ec0d-7d7f-5870-afab-3a3b5f0d950b
-- title:
--   Rows Cnt
-- statement:
--   Definitions and structural lemmas for Rows Cnt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Count
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def pairToTriple (p : D.s.Pair u u') : Trip D ((Tu D u' : ℕ) : D.host.E) :=
  (X.fl' (D.s.pfst p), X.fl' (D.s.psnd p), X.beta p)
variable {X}
def wordSublatticeTripleBound (D : D7) (large₂ : SizeData₂ D) (u : D.what₂.Word) (C : ℝ) (Z' Z'' : GramM D) (s : ℕ) (De : ℝ) : ℝ :=
  (De / NT D u) ^ D.R.k * XiS D u (HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'') C s *
    (HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'') ^ (C * ((s : ℝ) + D.R.m) * D.R.m + C * cF D.R.f) *
    (C * s * D.R.f) ^ (6 * s * D.R.f)
end Count
section One
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
def rowsSingleFibre : Prop :=
  ∀ (Z'' : GramM D) (p₀ : D.s.Pair u u') (S : Finset (D.s.Pair u u')),
    (∀ p ∈ S, X.abelian₂ (D.s.pfst p) = X.abelian₂ (D.s.pfst p₀) ∧ D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      D.s.generic (D.s.pfst p) ∧ D.s.generic (D.s.psnd p) ∧ D.s.s0 p = 1 ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧
      TEqv D (X.abelian₂ (D.s.pfst p₀)) (lf D Y.F0) (X.fl' (D.s.pfst p₀)) (X.fl' (D.s.pfst p))) →
    ((S.card : ℕ) : ℕ∞) ≤ cntPartners D (X.abelian₂ (D.s.pfst p₀)) (lf D Y.F0) (X.fl' (D.s.pfst p₀)) Z''
variable {X}
def wordPairSwapBound (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C : ℝ) (Z : GramM D) : ℝ :=
  HHZ D large₂.sc.b C Z ^ (C * (D.R.rS : ℝ) ^ 2) * ∏ τ, nV D (Tu D u) (Tu D u') Z τ
def gramPairQuadrupleBound (D : D7) (large₂ : SizeData₂ D) (C : ℝ) (Z' Z'' : GramM D) : ℝ :=
  C ^ D.R.f * (HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'') ^ (C * (D.R.rS : ℝ) ^ 2)
def wordPairTermSingleFibre (X : TermTie D) (Y : LoopTie D large₂ X u u' C1) : Prop :=
  ∀ (Z' : GramM D) (p₀ : D.s.Pair u u') (S : Finset (D.s.Pair u u')),
    (∀ p ∈ S, X.abelian₂ (D.s.pfst p) = X.abelian₂ (D.s.pfst p₀) ∧ D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      D.s.generic (D.s.pfst p) ∧ D.s.generic (D.s.psnd p) ∧ D.s.s0 p = 1 ∧ ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧
      TEqv D (X.abelian₂ (D.s.pfst p₀)) (lf D Y.F0) (X.fl' (D.s.psnd p₀)) (X.fl' (D.s.psnd p))) →
    ((S.card : ℕ) : ℕ∞) ≤ cntPartners D (X.abelian₂ (D.s.pfst p₀)) (lf D Y.F0) (X.fl' (D.s.psnd p₀)) Z'
def wordPairTermInjective (X : TermTie D) (Y : LoopTie D large₂ X u u' C1) : Prop :=
  ∀ t t' : D.s.Term u u', X.abelian₂ t = X.abelian₂ t' → TEqv D (X.abelian₂ t) (lf D Y.F0) (X.fl' t) (X.fl' t') → t = t'
def wordPairBetaUnique (D : D7) (u u' : D.what₂.Word) : Prop :=
  ∀ p q : D.s.Pair u u', D.s.pfst p = D.s.pfst q → D.s.psnd p = D.s.psnd q → D.s.s0 p = 1 → D.s.s0 q = 1 →
    D.s.generic (D.s.pfst p) → D.s.generic (D.s.psnd p) → D.s.Gterm (D.s.pfst p) ≠ 0 → D.s.Gterm (D.s.psnd p) ≠ 0 → p = q
def wordPairSymmetric (X : TermTie D) (u u' : D.what₂.Word) : Prop :=
  ∀ p : D.s.Pair u u', D.s.Gterm (D.s.pfst p) ≠ 0 → D.s.Gterm (D.s.psnd p) ≠ 0 → D.s.s0 p = 1 → ∃ β,
    IsPair (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.fl' (D.s.pfst p)) β (gS D) ∧
      Lat.s0 (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.fl' (D.s.pfst p)) β D.R.k = 1
end One
section Det
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
end Det
section Det2
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}
def wordPairBetaLattice (D : D7) (u u' : D.what₂.Word) : Prop :=
  ∀ (Λ : UnitaryVolumeMass.Lt D) (F : UnitaryVolumeMass.Fl D (Tu D u)) (F' F'' : UnitaryVolumeMass.Fl D (Tu D u')) (β₁ β₂ : (hS D).V ≃ₗ[D.host.E] (hS D).V),
    FixedHyp D Λ F → IsTerm Λ (gS D) F F' → IsTerm Λ (gS D) F F'' → IsGeneric Λ (gS D) F F' → IsGeneric Λ (gS D) F F'' →
    IsPair Λ F F' F'' β₁ (gS D) → IsPair Λ F F' F'' β₂ (gS D) →
    Lat.s0 Λ F F' F'' β₁ D.R.k = 1 → Lat.s0 Λ F F' F'' β₂ D.R.k = 1 →
      ∀ x ∈ orth (hS D) (Xsp F'), β₂ x - β₁ x ∈ Xsp F''
end Det2
end Formalism.MainNotions.BridgeLemma₂
end


