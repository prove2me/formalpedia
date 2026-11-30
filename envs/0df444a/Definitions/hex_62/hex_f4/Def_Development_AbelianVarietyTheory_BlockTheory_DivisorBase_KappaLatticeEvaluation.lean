-- Prove2me | Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:57:54.359662+00:00
-- url     : https://prove2.me/theorems/62f4f004-487a-4750-8b9b-a15909caa01e
-- title:
--   Kappa Lattice Evaluation
-- statement:
--   Definitions and structural lemmas for Kappa Lattice Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
section Generic
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R]
def latIn (C : Submodule K R) (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal))
    (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) : Submodule (𝓞 K) R :=
  (latOf C Vs hV).map (C.subtype.restrictScalars (𝓞 K))
end Generic
variable {D : D7}
def IsKappa (D : D7) (j : ℕ) (w : WeightFamilies.Wt D j) : Prop :=
  (∀ τ (i : Fin (D.R.sigW j).1), ((w.aP τ i : ℕ) : ℚ) = DV.aPlusQ D j τ i) ∧
    (∀ τ (c : Fin (D.R.sigW j).2), ((w.aM τ (Fin.rev c) : ℕ) : ℚ) = DV.aMinusQ D j τ c) ∧
    w.n = D.R.nV
abbrev cuspW (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j) : Submodule T.Q.c.F (T.R j) := T.cuspA j (wtA w) w.n
def supLat (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j) : Submodule (𝓞 T.Q.c.F) (T.R j) :=
  latIn (cuspW T j w) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c)) isVal_valSet
def FullAt (T : Core D) (j : ℕ) (w : WeightFamilies.Wt D j) : Prop :=
  (supLat T j w).FG ∧ Submodule.span T.Q.c.F (supLat T j w : Set (T.R j)) = cuspW T j w
def FullKappa (T : Core D) : Prop :=
  ∀ j, InR D j → ∀ w : WeightFamilies.Wt D j, IsKappa D j w → FullAt T j w
structure Pinned (T : Core D) : Prop where
  pins : T.Q.Pins
  half : (∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (T.pb k).asIdeal) ∧
    T.Q.l.Mb = ∏ k, (T.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
  evalWD : ∀ j, InR D j →
    EvalWD (K := T.Q.c.F) (fun S _ _ => FrPt (T.Q.Xo j) T.Q.c S) (fun φ y z => FrMap φ y z)
  unf : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → IsUnf (T.U j σ)
  unTest : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∀ k x,
    FromTest (K := T.Q.c.F) (fun S _ _ => FrPt (T.Q.Xo j) T.Q.c S) (fun φ y z => FrMap φ y z) ((T.U j σ).un k x)
def SupLatticeFull : Prop := ∀ (D : D7) (T : Core D), Pinned T → FullKappa T
def SupLatticeFullLaws : Prop := ∀ (D : D7) (T : Core D), LawsM T → FullKappa T
end GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation


