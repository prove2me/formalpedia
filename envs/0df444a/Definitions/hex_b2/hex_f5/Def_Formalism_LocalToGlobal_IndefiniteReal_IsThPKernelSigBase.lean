-- Prove2me | Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:40:38.85488+00:00
-- url     : https://prove2.me/theorems/b2f56f4f-0fd3-5457-9215-d664fabdbeee
-- title:
--   Is Th PKernel Sig Base
-- statement:
--   Definitions and structural lemmas for Is Th PKernel Sig Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsThPKernelSigBase.lean

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
namespace Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D) in

def labLL (τ : D.what₂.Tau) : D.host.E →+* D.what₂.LL :=
  D.embE.comp (D.host.sigmaOf (D.eTau τ).1 : D.host.E →+* D.host.E)
def labE (σ : D.what₂.LL →+* ℂ) (τ : D.what₂.Tau) : D.host.E →+* ℂ := σ.comp (labLL D τ)
structure ArchLab (D : D7) where
  perm : D.what₂.Tau ≃ D.what₂.Tau
  side : Bool
def ArchLab.emb (A : ArchLab D) (τ : D.what₂.Tau) : D.host.E →+* ℂ :=
  if A.side then tauE D (A.perm τ) else (starRingEnd ℂ).comp (tauE D (A.perm τ))
def ArchLab.flip (A : ArchLab D) : ArchLab D := ⟨A.perm, !A.side⟩
def ArchLab.pos (A : ArchLab D) : ArchLab D := ⟨A.perm, true⟩
def IsLabOf (σ : D.what₂.LL →+* ℂ) (A : ArchLab D) : Prop := ∀ τ, labE σ τ = A.emb τ
variable (D) in

def baseLab : ArchLab D := ⟨Equiv.refl _, true⟩
variable (D) in

def LabExists : Prop := ∀ σ : D.what₂.LL →+* ℂ, ∃ A : ArchLab D, IsLabOf σ A
variable (D) in

def LabUnique : Prop :=
  ∀ (σ : D.what₂.LL →+* ℂ) (A A' : ArchLab D), IsLabOf σ A → IsLabOf σ A' → A = A'
open Classical in

def labOf (σ : D.what₂.LL →+* ℂ) : ArchLab D :=
  if h : ∃ A : ArchLab D, IsLabOf σ A then h.choose else baseLab D
def rl (A : ArchLab D) {X : Type*} (S : D.what₂.Tau → X) : D.what₂.Tau → X := fun ρ => S (A.perm.symm ρ)
def cv (σ : D.what₂.LL →+* ℂ) {X : Type*} (f : X → D.what₂.LL) : X → ℂ := fun x => σ (f x)
def levSig (σ : D.what₂.LL →+* ℂ) {n : ℕ} (L : Formalism.L2.DIV.LevDat D.host.E D.what₂.LL n) :
    Formalism.L2.DIV.LevDat D.host.E ℂ n where
  r := L.r
  hr := L.hr
  t := L.t
  s := L.s
  Pg := L.Pg
  Q := L.Q
  P := ⟨L.P.H, (Units.map σ.toMonoidHom).comp L.P.chi⟩
  cg := fun i PP => (Units.map σ.toMonoidHom).comp (L.cg i PP)
  xq := fun PP => (Units.map σ.toMonoidHom).comp (L.xq PP)
def eSig (σ : D.what₂.LL →+* ℂ) {G : Type*} (e : G →₀ D.what₂.LL) : G →₀ ℂ :=
  Finsupp.mapRange σ σ.map_zero e
def IsConjChar (σ : D.what₂.LL →+* ℂ) (χL : (AE D)ˣ →* D.what₂.LLˣ) (χ χσ : (AE D)ˣ →* Circle) : Prop :=
  IsHeckeChar D χσ ∧ ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 →
    ((χσ x : Circle) : ℂ) * D.what₂.embLL (χL x : D.what₂.LL) = ((χ x : Circle) : ℂ) * σ (χL x : D.what₂.LL)
def IsThPKernelSig (ψ : AddChar (AF D.host.F) ℂ) (σ : D.what₂.LL →+* ℂ)
    (μL : ℕ → (AE D)ˣ →* D.what₂.LLˣ) (ηL : (AE D)ˣ →* D.what₂.LLˣ) (μ : ℕ → (AE D)ˣ →* Circle)
    (η : (AE D)ˣ →* Circle) (j : ℕ) (Vj Wj : HSp D)
    (th : GA D Wj → GA D Vj → (Datum.WO Vj Wj → ℂ) → ℂ) : Prop :=
  ∃ (μσ : ℕ → (AE D)ˣ →* Circle) (ησ : (AE D)ˣ →* Circle),
    (∀ k, IsConjChar σ (μL k) (μ k) (μσ k)) ∧ IsConjChar σ ηL η ησ ∧
      Lift.IsThPKernel ψ μσ ησ j Vj Wj th
def IsStepKernelSig (ψ : AddChar (AF D.host.F) ℂ) (σ : D.what₂.LL →+* ℂ)
    (μL : ℕ → (AE D)ˣ →* D.what₂.LLˣ) (ηL : (AE D)ˣ →* D.what₂.LLˣ) (μ : ℕ → (AE D)ˣ →* Circle)
    (η : (AE D)ˣ →* Circle) (j : ℕ) (V W : HSp D) (th : GA D V → GA D W → (Datum.WO V W → ℂ) → ℂ) : Prop :=
  ∃ (μσ : ℕ → (AE D)ˣ →* Circle) (ησ : (AE D)ˣ →* Circle),
    (∀ k, IsConjChar σ (μL k) (μ k) (μσ k)) ∧ IsConjChar σ ηL η ησ ∧
      Lift.IsStepKernel ψ μσ ησ j V W th
def IsChainKernelSig (ψ : AddChar (AF D.host.F) ℂ) (σ : D.what₂.LL →+* ℂ)
    (μL : ℕ → (AE D)ˣ →* D.what₂.LLˣ) (ηL : (AE D)ˣ →* D.what₂.LLˣ) (μ : ℕ → (AE D)ˣ →* Circle)
    (η : (AE D)ˣ →* Circle) (m : ℕ) (Y : ℕ → HSp D)
    (th : ∀ k, GA D (Y k) → GA D (Y (k + 1)) → (Datum.WO (Y k) (Y (k + 1)) → ℂ) → ℂ) : Prop :=
  ∃ (μσ : ℕ → (AE D)ˣ →* Circle) (ησ : (AE D)ˣ →* Circle),
    (∀ k, IsConjChar σ (μL k) (μ k) (μσ k)) ∧ IsConjChar σ ηL η ησ ∧
      Lift.IsChainKernel ψ μσ ησ m Y th
def deltaSig (A : ArchLab D) {m n : ℕ} (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) :
    MvPolynomial (Datum.FVar D m n) ℂ :=
  Datum.delta p q (rl A ap) (rl A am)
def IsThetaPSig (ψ : AddChar (AF D.host.F) ℂ) (σ : D.what₂.LL →+* ℂ)
    (μL : ℕ → (AE D)ˣ →* D.what₂.LLˣ) (ηL : (AE D)ˣ →* D.what₂.LLˣ) (μ : ℕ → (AE D)ˣ →* Circle)
    (η : (AE D)ˣ →* Circle) (j : ℕ) (Vj Wj : HSp D) {Sinf TK Tau : Type*} [AddCommGroup Sinf] [Module ℂ Sinf]
    [AddCommGroup TK] [Module ℂ TK] [AddCommGroup Tau] [Module ℂ Tau] [MeasurableSpace (GA D Vj)]
    (ν : Measure (GA D Vj)) (𝓕 : Set (GA D Vj)) (pt : Sinf → (Datum.WO Vj Wj → ℂ))
    (io : TK →ₗ[ℂ] Tau →ₗ[ℂ] Sinf) (A : Submodule ℂ (GA D Vj → Tau))
    (thP : A →ₗ[ℂ] (TK →ₗ[ℂ] (GA D Wj → ℂ))) : Prop :=
  ∃ th, IsThPKernelSig ψ σ μL ηL μ η j Vj Wj th ∧ Lift.IsThetaP ν 𝓕 th pt io A thP
variable (D) in

def ConjCharUnique : Prop :=
  ∀ χ₁ χ₂ : (AE D)ˣ →* Circle, IsHeckeChar D χ₁ → IsHeckeChar D χ₂ →
    (∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → χ₁ x = χ₂ x) → χ₁ = χ₂
end Formalism.IndefR.Conj
end


