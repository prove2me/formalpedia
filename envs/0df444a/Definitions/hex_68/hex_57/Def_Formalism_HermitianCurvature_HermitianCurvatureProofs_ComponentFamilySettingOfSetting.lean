-- Prove2me | Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:57:45.069533+00:00
-- url     : https://prove2.me/theorems/68572a1b-e342-4890-afc1-ae74c174fde0
-- title:
--   Component Family Setting Of Setting
-- statement:
--   Definitions and structural lemmas for Component Family Setting Of Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section
end
end Formalism.FourierDecayAlt.P.Dx1.SN
open Finset
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
section alg
variable {X : Type} [AddCommGroup X] [Module ℂ X]
def Z0 (f : Op X) : Prop := ap f 0 = 0
variable {S : Type} [Fintype S] [DecidableEq S]
def Free (a : S) (M : Wd.SlopeTestRemainingChoices S (Op X)) : Prop := ∀ x y : Wd.Ix S, x a ≠ y a → M x y = 0
variable (QQ : ℂ → Wd.M2 (Op X))
variable {QQ}
end alg
section alg2
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
end alg2
section lev0
open Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end lev0
section analysis
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Tc (k r : ℕ) (s Y : ℂ) (f : Mx k r → E) : Mx k r → E := s • CV k r Y f
def foldT (k r : ℕ) (s : ℂ) (L : List C.Letter) (f : Mx k r → E) : Mx k r → E :=
  L.foldr (fun a H => Tc k r s (a.2 : ℂ) H) f
end analysis
section betaC
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end betaC
section tl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end tl
section main
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end main
end
end Formalism.FourierDecayAlt.P.Dx1.LZ
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
namespace Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
section modwd
variable {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {A : Type} [Ring A] [Algebra ℂ A]
  (K : Submodule ℂ X) (res : X →ₗ[ℂ] Y) (φ : A →ₐ[ℂ] Module.End ℂ Y)
def Corr (f : Op X) (a : A) : Prop := ∀ x ∈ K, ap f x ∈ K ∧ res (ap f x) = φ a (res x)
def CorrA {ι : Type} (M : Matrix ι ι (Op X)) (N : Matrix ι ι A) : Prop :=
  ∀ x y, Corr K res φ (M x y) (N x y)
variable {S : Type} [Fintype S] [DecidableEq S]
def CorrM (M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Op X))) (N : Wd.M2 (Wd.SlopeTestRemainingChoices S A)) : Prop :=
  ∀ i j, CorrA K res φ (M i j) (N i j)
variable [StarRing A]
end modwd
section pos
end pos
end
end Formalism.FourierDecayAlt.P.Dx1
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
section geo
variable {k r : ℕ}
def Fm (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i a => fvec k r z a i
def Bm (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i a => if h : i.val < r then (ρ *ᵥ fvec k r z a) ⟨i.val, by omega⟩ else if a.val = r then 1 else 0
end geo
end
end Formalism.FourierDecayAlt.P.Dx1.Rel
end
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


