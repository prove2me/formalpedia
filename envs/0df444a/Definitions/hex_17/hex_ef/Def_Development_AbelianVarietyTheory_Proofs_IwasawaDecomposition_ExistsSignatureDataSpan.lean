-- Prove2me | Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSignatureDataSpan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSignatureDataSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:32:39.371492+00:00
-- url     : https://prove2.me/theorems/17efc929-f42c-5cfa-a9d5-ad4373c8118f
-- title:
--   Exists Signature Data Span
-- statement:
--   Definitions and structural lemmas for Exists Signature Data Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSignatureDataSpan.lean

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_c6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSupStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeInfLatticeEqSubspaceStatement
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.HeightCounting.FormsStep
section SigMake
variable (D : D7) (T : TwR D.LL0 D.nd) {S : RatDat D.ntw} (In : RatIn D S)
def sigVal (i : T.Tw) (k : ℕ) (P : PlE D.host) : Prop :=
  1 ≤ k ∧ k ≤ D.R.r ∧ IsSplitPl D.host P ∧ P ∉ T.S0 i
def sigLam (i : T.Tw) (j : ℕ) (b : Bool) (σ : D.what₂.FT) (k : ℕ) (P : PlE D.host) : FractionRing (T.O i) :=
  algebraMap (T.O i) (FractionRing (T.O i)) (cHkT D T i b P : T.O i) ^ k * readT D T i b (In.eig j σ k P)
def SigIdx (i : T.Tw) : Type :=
  {x : Fin (D.R.m + 1) × Bool × D.what₂.FT // 1 ≤ (x.1 : ℕ) ∧ D.what₂.isot (x.1 : ℕ) x.2.2 ≠ ⊥ ∧ D.nd.goodRow x.2.2 ∧
    ∀ k P, sigVal D T i k P → ∃ a : T.O i, algebraMap (T.O i) (FractionRing (T.O i)) a = sigLam D T In i x.1 x.2.1 x.2.2 k P}
instance finSigIdx (i : T.Tw) : Finite (SigIdx D T In i) := Subtype.finite
open Classical in

def sigEig (i : T.Tw) (x : SigIdx D T In i) (k : ℕ) (P : PlE D.host) : T.O i :=
  if h : sigVal D T i k P then (x.2.2.2.2 k P h).choose else 1
def sigSys (i : T.Tw) (x : SigIdx D T In i) : ℕ × Bool × (ℕ → PlE D.host → T.O i) :=
  ((x.1.1 : ℕ), x.1.2.1, sigEig D T In i x)
def sigDataOf : SigData D T where
  Sig i := ↥(Set.range (sigSys D T In i))
  fin i := @Fintype.ofFinite _ (Set.finite_range (sigSys D T In i)).to_subtype
  jS i s := s.1.1
  jS_range i s := by
    obtain ⟨x, hx⟩ := s.2
    rw [← hx]
    exact ⟨x.2.1, Nat.lt_succ_iff.mp x.1.1.2⟩
  side i s := s.1.2.1
  hEig i s := s.1.2.2
  rowS i s := s.2.choose.1.2.2
end SigMake
end GlobalTheory.HeightCounting.FormsStep


