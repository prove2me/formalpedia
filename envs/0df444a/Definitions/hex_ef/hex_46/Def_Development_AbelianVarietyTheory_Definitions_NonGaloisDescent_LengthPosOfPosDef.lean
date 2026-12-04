-- Prove2me | Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:42:53.519494+00:00
-- url     : https://prove2.me/theorems/ef4604eb-446c-5655-9bf2-856ab9e1247a
-- title:
--   Length Pos Of Pos Def
-- statement:
--   Definitions and structural lemmas for Length Pos Of Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LengthPosOfPosDef.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfChar
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
structure Laws (R : RealDat D A Ks) (F : Face D A) : Prop where
  lev : R.toLevCh.Is A.μ0
  grp : R.IsGrp F
  fam : R.IsFam
  models : R.IsModels
  thP : R.IsThP
def ThOnto (R : RealDat D A Ks) : Prop :=
  ∀ i, (Submodule.span ℂ (Set.range (R.jV i A.μ0))).map (R.thF i A.μ0) = R.Wall i (sg0 D A)
def RatSpan (R : RealDat D A Ks) : Prop :=
  ∀ i t, Submodule.span ℂ (Set.range (R.jV i t)) = ⊤
def IsRaw (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (th : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H) : Prop :=
  ∀ x, (R.HW i (sg0 D A)).e (th x) = R.thF i t x
def UpInj (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : Prop :=
  ∀ th, IsRaw R i t th → Function.Injective (LinearMap.adjoint th)
def part (R : RealDat D A Ks) (i : Fin D.R.m) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (c : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ) : Submodule ℂ (R.HW i (sg0 D A)).H :=
  (partFull R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i R.triv)) (levChi _ (R.βW i) (R.datWp i R.triv)) S c).comap
    (R.HW i (sg0 D A)).e
def PartsSpan (R : RealDat D A Ks) (i : Fin D.R.m) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) : Prop :=
  ⨆ c, part R i S c = ⊤
def InnerPos (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) : Prop :=
  ∀ th, IsRaw R i t th → ∀ c, ∃ l : ℝ, 0 < l ∧ ∀ x ∈ part R i S c, ∀ y,
    ⟪LinearMap.adjoint th x, LinearMap.adjoint th y⟫_ℂ = (l : ℂ) * ⟪x, y⟫_ℂ
def InnerNe (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) : Prop :=
  ∀ th, IsRaw R i t th → ∀ c, ∃ l : ℂ, l ≠ 0 ∧ ∀ x ∈ part R i S c, ∀ y,
    ⟪LinearMap.adjoint th x, LinearMap.adjoint th y⟫_ℂ = l * ⟪x, y⟫_ℂ
def thetaIP {S T' : HSp D} (μ : Measure (WO S T')) (𝓕 : Set (WO S T')) (f f' : WO S T' → ℂ) : ℂ :=
  ∫ w in 𝓕, star (f w) * f' w ∂μ
def upLift {V W : HSp D} (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ν : Measure (GA D W)) (𝓖 : Set (GA D W))
    (f : WO V W → ℂ) (φ : GA D W → ℂ) : GA D V → ℂ :=
  fun h => ∫ g in 𝓖, star (thetaKO om h g f) * φ g ∂ν
def RallisConv (D : D7) : Prop :=
  ∀ (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle)
    (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsInfFam θ → IsWeilDatumO ψ V W χV χW om → V.SigOK → V.IsPosDef →
    2 * W.rank < V.rank →
    ∀ (νV : Measure (GA D V)) (𝓗 : Set (GA D V)) (νW : Measure (GA D W)) (𝓖 : Set (GA D W))
      (μ : Measure (WO V W)) (𝓕 : Set (WO V W)),
      νV.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓗 νV → νW.IsHaarMeasure → IsFundamentalDomain (GQ W) 𝓖 νW →
      μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 μ → μ 𝓕 = 1 →
      ∀ (f₁ f₂ : WO V W → ℂ) (φ₁ φ₂ : GA D W → ℂ), IsThetaFunO ψ V W f₁ → IsThetaFunO ψ V W f₂ →
        IsAutFunSm θ W φ₁ → IsCuspFun W φ₁ → IsAutFunSm θ W φ₂ → IsCuspFun W φ₂ →
        (∀ h, IntegrableOn (fun g => star (thetaKO om h g f₁) * φ₁ g) 𝓖 νW) ∧
        IntegrableOn (fun h => star (upLift om νW 𝓖 f₁ φ₁ h) * upLift om νW 𝓖 f₂ φ₂ h) 𝓗 νV ∧
        Integrable (fun g => thetaIP μ 𝓕 (om (1, g) f₂) f₁ * ∫ x in 𝓖, star (φ₁ x) * φ₂ (x * g) ∂νW) νW ∧
        ∫ h in 𝓗, star (upLift om νW 𝓖 f₁ φ₁ h) * upLift om νW 𝓖 f₂ φ₂ h ∂νV =
          ((νV 𝓗).toReal : ℂ) * ∫ g, thetaIP μ 𝓕 (om (1, g) f₂) f₁ * (∫ x in 𝓖, star (φ₁ x) * φ₂ (x * g) ∂νW) ∂νW
end GlobalTheory.RawLift
end


