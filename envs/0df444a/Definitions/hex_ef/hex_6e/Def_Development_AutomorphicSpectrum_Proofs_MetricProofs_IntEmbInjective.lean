-- Prove2me | Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T17:26:39.790545+00:00
-- url     : https://prove2.me/theorems/ef6e180e-835a-5e50-9a86-8ee9928ea1d8
-- title:
--   Int Emb Injective
-- statement:
--   Definitions and structural lemmas for Int Emb Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntEmbInjective.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Automorphic GroundTheory.Heights₂.Heights.FiniteCovolume
section Pure
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
abbrev Sg (j j' : ℕ) : Type := Fin j ⊕ Fin j'
def sgI (j j' : ℕ) : Matrix (Sg j j') (Sg j j') ℂ := fromBlocks 1 0 0 (-1)
def IsSgU (u : Matrix (Sg j j') (Sg j j') ℂ) : Prop := uᴴ * sgI j j' * u = sgI j j'
def moebW (u : Matrix (Sg j j') (Sg j j') ℂ) (W : Matrix (Fin j') (Fin j) ℂ) : Matrix (Fin j') (Fin j) ℂ :=
  (u.toBlocks₂₁ + u.toBlocks₂₂ * W) * (u.toBlocks₁₁ + u.toBlocks₁₂ * W)⁻¹
def ballPt (q : Ψ × Fin j × Fin j' ≃ Fin n) (W : Ψ → Matrix (Fin j') (Fin j) ℂ) : Fin n → ℂ :=
  fun k => W (q.symm k).1 (q.symm k).2.2 (q.symm k).2.1
def moebBall (q : Ψ × Fin j × Fin j' ≃ Fin n) (u : Ψ → Matrix (Sg j j') (Sg j j') ℂ) (t : Fin n → ℂ) : Fin n → ℂ :=
  ballPt q fun τ => moebW (u τ) (ballMat q t τ)ᵀ
end Pure
section Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
omit [IsCMField E] in

theorem intEmb_injective (s : 𝓞 E →+* ℂ) : Function.Injective s := by
  have hc : (RingHom.ker s).comap (algebraMap ℤ (𝓞 E)) = ⊥ := by
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int _)
  exact (RingHom.injective_iff_ker_eq_bot s).2 (Ideal.eq_bot_of_comap_eq_bot hc)
def embOf (s : 𝓞 E →+* ℂ) : E →+* ℂ := IsFractionRing.lift (intEmb_injective s)
structure LatEmb (F : UnivFam E Ψ j j' n g Λ) where

  h : HermitianForm (maximalRealSubfield E) E (Fin (j + j') → E)

  e : Λ →+ (Fin (j + j') → E)
  e_inj : Function.Injective e
  e_smul : ∀ (a : 𝓞 E) x, e (a • x) = (a : E) • e x

  Dn : ℕ
  integral : IsDIntegral h Dn e.range
  orth : ∀ x y, h.toSesq (e x) (e y) = 0 ↔ ∀ a : 𝓞 E, F.form (a • x) y = 0

  xi : E

  c : ℝ
  c_pos : 0 < c

  eps : Ψ → ℝ
  eps_sq : ∀ τ, eps τ ^ 2 = 1
  xi_eq : ∀ τ, embOf (F.σ τ) xi = Complex.I * ((c * eps τ : ℝ) : ℂ)
  form_eq : ∀ x y, ((F.form x y : ℤ) : ℚ) = Algebra.trace ℚ E (xi * h.toSesq (e y) (e x))

  lam : Module.Basis (Fin (2 * g)) ℤ Λ

  bas : Module.Basis (Fin (2 * g)) ℝ (Ψ → Fin (j + j') → ℂ)
  bas_eq : ∀ k τ i, bas k τ i = embOf (F.σ τ) (e (lam k) i)
def plc (F : UnivFam E Ψ j j' n g Λ) (τ : Ψ) : InfinitePlace E := InfinitePlace.mk (embOf (F.σ τ))
open Classical in

def tauMat (F : UnivFam E Ψ j j' n g Λ) (a : InfinitePlace E → GL (Fin (j + j')) ℂ) (τ : Ψ) :
    Matrix (Fin (j + j')) (Fin (j + j')) ℂ :=
  if (plc F τ).embedding = embOf (F.σ τ) then (a (plc F τ) : Matrix (Fin (j + j')) (Fin (j + j')) ℂ)
  else (a (plc F τ) : Matrix (Fin (j + j')) (Fin (j + j')) ℂ).map (starRingEnd ℂ)
namespace LatEmb
variable {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)
def vec (x : Λ) : Ψ → Fin (j + j') → ℂ := fun τ i => embOf (F.σ τ) (C.e x i)
def gr (τ : Ψ) : Matrix (Fin (j + j')) (Fin (j + j')) ℂ :=
  (gram C.h.toSesq (Pi.basisFun E (Fin (j + j')))).map (embOf (F.σ τ))
def sgr (τ : Ψ) : Matrix (Fin (j + j')) (Fin (j + j')) ℂ := ((C.eps τ : ℝ) : ℂ) • C.gr τ
def Fm (y y' : Ψ → Fin (j + j') → ℂ) : ℝ :=
  ∑ τ, 2 * (embOf (F.σ τ) C.xi * (star (y' τ) ⬝ᵥ (C.gr τ *ᵥ y τ))).re
def cinv (A : Matrix (Fin (j + j')) (Sg j j') ℂ) (τ : Ψ) : Matrix (Sg j j') (Fin (j + j')) ℂ :=
  sgI j j' * Aᴴ * C.sgr τ
def perExt (R : RiemLat E g Λ) : (Ψ → Fin (j + j') → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
  C.bas.constr ℝ fun k => R.P (C.lam k)
open Classical in

def pPart (R : RiemLat E g Λ) (τ : Ψ) (y : Fin (j + j') → ℂ) : Fin g → ℂ :=
  (1 / 2 : ℂ) • (C.perExt R (Pi.single τ y) - Complex.I • C.perExt R (Pi.single τ (Complex.I • y)))
open Classical in

def pBar (R : RiemLat E g Λ) (τ : Ψ) (y : Fin (j + j') → ℂ) : Fin g → ℂ :=
  (1 / 2 : ℂ) • (C.perExt R (Pi.single τ y) + Complex.I • C.perExt R (Pi.single τ (Complex.I • y)))
structure IsAdapted (R : RiemLat E g Λ) (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) : Prop where
  unit : ∀ τ, (A τ)ᴴ * C.sgr τ * A τ = sgI j j'
  ker : ∀ τ (v : Fin j → ℂ), C.pPart R τ (A τ *ᵥ Sum.elim v 0) = 0
  kerBar : ∀ τ (v : Fin j' → ℂ), C.pBar R τ (A τ *ᵥ Sum.elim 0 v) = 0
abbrev Arch : Subgroup (InfinitePlace E → GL (Fin (j + j')) ℂ) := archUnitary C.h (Pi.basisFun E (Fin (j + j')))
def tm (a : C.Arch) (τ : Ψ) : Matrix (Fin (j + j')) (Fin (j + j')) ℂ :=
  tauMat F (a : InfinitePlace E → GL (Fin (j + j')) ℂ) τ
end LatEmb
end Arch
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict


