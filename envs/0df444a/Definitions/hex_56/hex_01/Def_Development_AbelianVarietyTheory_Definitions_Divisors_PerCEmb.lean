-- Prove2me | Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:42:21.915218+00:00
-- url     : https://prove2.me/theorems/560155d9-a6b8-516f-81de-87a1d28b3ecb
-- title:
--   Per CEmb
-- statement:
--   Definitions and structural lemmas for Per CEmb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PerCEmb.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical
namespace GlobalTheory.AdTh
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {r g : ℕ}
structure IsMod (W : HSp D) (hr : W.rank = r) (X : Data D.host.E r) : Prop where
  model : Formalism.L2.Pj.ModelW W hr X
  psi : ∀ τ : D.host.E →+* ℂ, τ ∈ X.Ψ ↔ ∃ ρ, τ = tauE D ρ
  kap : X.κ0 = -(2 * D.host.xi0)
def realM (θ : InfFam D) {m n : ℕ} (w : Mx D m n) (τ : D.host.E →+* ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  if h : ∃ ρ, τ = tauE D ρ then compAt θ h.choose w else 0
def perC {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E r) (x : Frame X.Ψ r) (u : X.Ψ → Fin r → ℂ) :
    X.Ψ × Fin r → ℂ := fun p =>
  if (p.2 : ℕ) < X.p0 then hermC p.1.1 X.Gm (FD.col (mat x p.1) p.2) (u p.1) else ((mat x p.1)⁻¹ *ᵥ u p.1) p.2
def zOf (θ : InfFam D) (V W : HSp D) (hr : W.rank = r) (X : Data D.host.E r) (idx : Fin g ≃ X.Ψ × Fin r)
    (x : Frame X.Ψ r) (w : WO V W) : Fin V.rank → Fin g → ℂ := fun b j =>
  perC X x (fun τ a => realM θ w τ.1 (Fin.cast hr.symm a) b) (idx j)
def Reads (θ : InfFam D) (V W : HSp D) (hr : W.rank = r) (X : Data D.host.E r)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (f : WO V W → ℂ) (φ : TF V.rank g)
    (x : Frame X.Ψ r) : Prop :=
  GlobalTheory.SW.IsSB φ ∧ ∀ w : WO V W, w.map (finPart D) = 0 →
    f w = cexp (-(Real.pi / 2 : ℂ) * ∑ b, hx X bas idx x (zOf θ V W hr X idx x w b) (zOf θ V W hr X idx x w b)) *
      thA X bas idx φ x (zOf θ V W hr X idx x w)
def colsR {E : Type} {m n : ℕ} (hr : m = r) (γ : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin r) E :=
  fun b a => γ (Fin.cast hr.symm a) b
def IsFinOf (V W : HSp D) (γ : Matrix (Fin W.rank) (Fin V.rank) D.host.E) (u : WO V W) : Prop :=
  u.map (infPart D) = 0 ∧ u.map (finPart D) = (ratW W V γ).map (finPart D)
def IsONFr {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E r) (x : Frame X.Ψ r) : Prop :=
  ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X
def IsInvOf (W : HSp D) (hr : W.rank = r) (X : Data D.host.E r) (x : Frame X.Ψ r)
    (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) : Prop :=
  ∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ →
    Matrix.reindex (finCongr hr) (finCongr hr) (s ρ) * mat x τ = -(mat x τ * sgnM X)
def frMove (θ : InfFam D) (W : HSp D) (hr : W.rank = r) (X : Data D.host.E r) (h : GA D W) (x : Frame X.Ψ r) :
    Frame X.Ψ r := fun τ =>
  (Matrix.reindex (finCongr hr) (finCongr hr) (realM θ (Formalism.L2.Theta.mt W h) τ.1) * mat x τ : Matrix (Fin r) (Fin r) ℂ)
def latR {E : Type} [Field E] [NumberField E] {m : ℕ} (hr : m = r) (L : Submodule (𝓞 E) (Fin m → E)) : Lt E r :=
  L.map (LinearMap.funLeft (𝓞 E) E (Fin.cast hr.symm))
structure IsLatOf (V W : HSp D) (hr : W.rank = r) (Λ : AddSubgroup (WO V W))
    (A : AddSubgroup (Matrix (Fin V.rank) (Fin r) D.host.E)) : Prop where
  fin : ∀ u ∈ Λ, u.map (infPart D) = 0
  opn : ∃ U : Set (WO V W), IsOpen U ∧ ∀ u : WO V W, u.map (infPart D) = 0 → (u ∈ Λ ↔ u ∈ U)
  rat : ∀ γ u, IsFinOf V W γ u → (u ∈ Λ ↔ colsR hr γ ∈ A)
def IsVarOf (V W : HSp D) (X : Data D.host.E r) (q0 : ℕ)
    (vr : Harm.Var X.Ψ q0 X.p0 (Fin V.rank) ≃ FVar D W.rank V.rank) : Prop :=
  ∀ l, l.1.1 = tauE D (vr l).1 ∧ (vr l).2.2 = l.2.2 ∧
    ((vr l).2.1 : ℕ) = Sum.elim (fun i : Fin q0 => (i : ℕ)) (fun i : Fin X.p0 => q0 + (i : ℕ)) l.2.1
def IsBasOf (W : HSp D) (hr : W.rank = r) (X : Data D.host.E r) {q0 : ℕ} (hq : X.p0 + q0 = r) (x : Frame X.Ψ r)
    (B : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) : Prop :=
  ∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ (k : Fin q0 ⊕ Fin X.p0) (i a : Fin W.rank),
    (i : ℕ) = Sum.elim (fun i : Fin q0 => (i : ℕ)) (fun i : Fin X.p0 => q0 + (i : ℕ)) k →
      B ρ a i = x τ (Fin.cast hr a) (rowIdx hq k)
end
end GlobalTheory.AdTh


