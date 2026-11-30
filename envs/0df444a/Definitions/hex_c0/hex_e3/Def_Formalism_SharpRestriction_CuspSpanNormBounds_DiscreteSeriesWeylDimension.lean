-- Prove2me | Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:40:16.181082+00:00
-- url     : https://prove2.me/theorems/c0e31015-4270-489b-9690-ba2b68773699
-- title:
--   Discrete Series Weyl Dimension
-- statement:
--   Definitions and structural lemmas for Discrete Series Weyl Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def HasTypeU (k : ℕ) (u : Fin k → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)), IsHCTypeU k u π
def HighestWeightExists : Prop := ∀ (k : ℕ) (u : Fin k → ℝ), Formalism.QuantumDeterminants.IsHCParam u → HasTypeU k u
section Family
variable {eps : ℝ} (Fm : FamP eps)
end Family
section SmallRank
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end SmallRank
def DiscreteSeriesExists : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ
section FamilyDS
variable {eps : ℝ} (Fm : FamP eps)
end FamilyDS
def WeylForK : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (Λ : Fin N → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (S : Submodule ℂ H),
    IsURepOn (Formalism.REAL.Kset ε) σ → IsKTypeOf ε σ Λ S →
    (Module.finrank ℂ S : ℝ) =
      (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b ∧ ε a = ε b),
        ((Λ + Formalism.REAL.rhoC ε) a - (Λ + Formalism.REAL.rhoC ε) b)) /
      ((∏ i ∈ Finset.range (LocalBesselAndTopKernel.nPl ε), (i.factorial : ℝ)) * ∏ i ∈ Finset.range (LocalBesselAndTopKernel.nMi ε), (i.factorial : ℝ))
def LowKMultOne : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam → IsDS ε lam σ →
    ∀ S S' : Submodule ℂ H, IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S → IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S' → S = S'
section FamilyRk
variable {eps : ℝ} (Fm : FamP eps)
end FamilyRk
section FamilyExp
variable {eps : ℝ} (Fm : FamP eps)
end FamilyExp
def TermsSummable (D : D7) (X : TermTie D) : Prop :=
  ∀ u u' : D.what₂.Word, Summable (fun t : D.s.Term u u' => BridgeLemma.aT X t)
def PairFibres (D : D7) : Prop :=
  ∀ u u' : D.what₂.Word, ∃ M : ℕ, ∀ t t' : D.s.Term u u',
    {p : D.s.Pair u u' | D.s.pfst p = t ∧ D.s.psnd p = t'}.encard ≤ M
def PairMajorant (D : D7) (X : TermTie D) : Prop :=
  ∀ u u' : D.what₂.Word, Summable (fun p : D.s.Pair u u' => BridgeLemma.wP X p)
section FamilyExp2
variable {eps : ℝ} (Fm : FamP eps)
def ExpansionF : Prop := PX.Under Fm fun x i => ∀ u u' : (Fm.D x i).what₂.Word, KExpansion (Fm.D x i).s u u'
end FamilyExp2
def BetaRigid (D : D7) (X : TermTie D) : Prop :=
  ∀ (u u' : D.what₂.Word) (p q : D.s.Pair u u'), D.s.pfst p = D.s.pfst q → D.s.psnd p = D.s.psnd q →
    ∀ x ∈ Lat.orth (Lat.hS D) (Lat.Xsp (X.fl' (D.s.pfst q))),
      X.beta q x - X.beta p x ∈ Lat.Xsp (X.fl' (D.s.psnd q))
section FamilyRigid
variable {eps : ℝ} (Fm : FamP eps)
end FamilyRigid
section FiniteOrder
open Polynomial
end FiniteOrder
section FiniteOrderMat
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] {N : Type*} [Fintype N] [DecidableEq N]
structure UnramAt (ϖ : R) (p : ℕ) : Prop where
  prime : Prime ϖ
  sep : ∀ x : R, (∀ n : ℕ, ϖ ^ n ∣ x) → x = 0
  pPrime : p.Prime
  three_le : 3 ≤ p
  unram : ∃ u : R, ¬ ϖ ∣ u ∧ (p : R) = u * ϖ
  other : ∀ l : ℕ, l.Prime → l ≠ p → ¬ ϖ ∣ (l : R)
end FiniteOrderMat
end Formalism.MainNotions.DiscreteSeriesWeylDimension
end


