-- Prove2me | Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:51:38.959142+00:00
-- url     : https://prove2.me/theorems/cbf4c52f-6826-5934-9b42-f8f693db52ff
-- title:
--   Cut ER
-- statement:
--   Definitions and structural lemmas for Cut ER, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_22.hex_65.Thm_Formalism_FourierDecayAlt_P_capelli_word_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
def capLw (k r : ℕ) (Y : ℂ) : List (ℂ × List (B.Mat k r)) :=
  Classical.choose (Formalism.FourierDecayAlt.P.capelli_word_sum k r Y)
def capTh (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (s Y : ℂ) : B.DiffOp k r Wp Wq :=
  TLB.capOp k r Wp Wq s (capLw k r Y)
def CapAdj : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y : ℂ)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F →
    ∀ g ∈ B.GV k r, B.opAdj (capTh k r Wp Wq s Y) F g = conj s • Q.CV k r (conj Y) F g
def CapThFacts : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (s Y : ℂ)
    (ε : ℝ) (m : ℕ),
    B.opOrder (capTh k r Wp Wq s Y) = 2 * r + k + 1 ∧ B.SmoothCoef (B.GPos D) (capTh k r Wp Wq s Y) ∧
      B.Commutes D (B.GPos D) (capTh k r Wp Wq s Y) ∧ B.PolyCoef D ε 0 m (capTh k r Wp Wq s Y) ∧
      ∀ F : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ((2 * r + k + 1 : ℕ) : ℕ∞) (B.GV k r) F →
        ∀ g ∈ B.GV k r, B.opApply (capTh k r Wp Wq s Y) F g = s • Q.CV k r Y F g
def CVSmooth : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y : ℂ)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F → B.CkOn ⊤ (B.GV k r) (s • Q.CV k r Y F)
def CVCC : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y : ℂ) (A : ℝ) (m : ℕ)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F → B.InCC A (m + (2 * r + k + 1)) F →
    B.InCC A m (s • Q.CV k r Y F)
def CVSupp : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (z z' : Fin (2 * r + k + 1) → ℂ)
    (c : ℝ) (s Y : ℂ) (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F →
    (∀ g ∈ B.GV k r, F g ≠ 0 → c ≤ Gf k r z z' g) →
    ∀ g ∈ B.GV k r, (s • Q.CV k r Y F) g ≠ 0 → c ≤ Gf k r z z' g
def CVCongr : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y : ℂ)
    (F F₁ : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F → B.CkOn ⊤ (B.GV k r) F₁ →
    (∀ g ∈ B.GV k r, F g = F₁ g) → ∀ g ∈ B.GV k r, (s • Q.CV k r Y F) g = (s • Q.CV k r Y F₁) g
def CVComm : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (s Y Y' : ℂ)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F →
    ∀ g ∈ B.GV k r, (s • Q.CV k r Y (s • Q.CV k r Y' F)) g = (s • Q.CV k r Y' (s • Q.CV k r Y F)) g
def BetaCongr : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (F F₁ F' F₁' : B.Mat k r → (Wq →L[ℂ] Wp)), (∀ g ∈ B.GV k r, F g = F₁ g) → (∀ g ∈ B.GV k r, F' g = F₁' g) →
    B.beta D F F' = B.beta D F₁ F₁'
section general
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end general
section assembly
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def opL (k r : ℕ) (s : ℂ) (x : Bool × ℝ) (H : B.Mat k r → (Wq →L[ℂ] Wp)) : B.Mat k r → (Wq →L[ℂ] Wp) :=
  s • Q.CV k r (x.2 : ℂ) H
def Good (D : B.RealPlaceData k r Wp Wq) (A : ℝ) (m : ℕ) (c : ℝ) (H : B.Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  B.CkOn ⊤ (B.GV k r) H ∧ B.InCC A m H ∧ ∀ g ∈ B.GV k r, H g ≠ 0 → c ≤ Gf k r D.z D.z' g
def EqG (H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)) : Prop := ∀ g ∈ B.GV k r, H₁ g = H₂ g
end assembly
end
end Formalism.FourierDecayAlt.P.CutMP.ER


