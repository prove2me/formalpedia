-- Prove2me | Definitions.hex_7d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondAtOfFirstAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondAtOfFirstAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:40.325692+00:00
-- url     : https://prove2.me/theorems/7d82c722-9b5d-599a-a019-a376e24b0c9b
-- title:
--   Second At Of First At
-- statement:
--   Definitions and structural lemmas for Second At Of First At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondAtOfFirstAt.lean

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdelesStatement
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookProductPosLogEq
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_cc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsHilbertModuleExists
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open Formalism.L2.Host (HChar ordF atFin IsUnitAt)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.AdelicLiftCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Places
variable {T : Type} {L : LevCh D T} {μ0 : T} (hL : L.Is μ0)
include hL
end Places
section Generic
variable {G H W : Type} [Group G] [Group H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : G →* H) (ρ : G →* Module.End ℂ W)
end Generic
section Forms
variable {V : HSp D} (c : CoefA V) (hc : c.Is) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
include hc
end Forms
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
def IsResidual (i : Fin D.R.m) (t : T) (s : ℂ →+* ℂ) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) : Prop :=
  (∀ PP ∈ R.Pg, m PP = (LiftFormsMainTerm.conjRes s (R.chi ((i : ℕ) + 1)) PP)⁻¹) ∧ ∀ PP ∈ R.Q t, m PP = LiftFormsMainTerm.conjRes s (R.xiR t) PP
variable {R}
section Residual
variable {i : Fin D.R.m} {t : T} {s : ℂ →+* ℂ} {m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} (hm : IsResidual R i t s m)
  (P : LevelP R.Pg D.R.r ℂ)
include hm
end Residual
section Concl
variable {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ}
def FirstConcl (b : ℝ) (t : T) (P : LevelP R.Pg D.R.r ℂ)
    (ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (Datum.WO (Vc D i) (Wc D i) → ℂ))
    (pt : PolF D (Wc D i).rank (Vc D i).rank → (Datum.WO (Vc D i) (Wc D i) → ℂ)) (c : CoefA (Vc D i))
    (io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank)
    (ν : Measure (GA D (Vc D i))) (𝓕 : Set (GA D (Vc D i))) (HV : HMod (Bridge.Gf (Vc D i) → c.W)) : Prop :=
  (∃ th, TwistedLevelValues.IsLift R i σ ω pt c io ν 𝓕 HV th) ∧
    ∀ th, TwistedLevelValues.IsLift R i σ ω pt c io ν 𝓕 HV th →
      ∀ ev : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ, TwistedLevelValues.typePart R i σ t P ev ≠ ⊥ →
        ∃ l : ℝ, 0 < l ∧ (∀ x ∈ TwistedLevelValues.typePart R i σ t P ev, th (TwistedLevelValues.adjLev P th x) = (l : ℂ) • x) ∧
          TwistedLevelValues.mainTerm D i σ - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * TwistedLevelValues.Lp D b ≤ Real.log l
def SecondConcl (b : ℝ) (t : T) (s : ℂ →+* ℂ) (P : LevelP R.Pg D.R.r ℂ) (X : LiftFormsMainTerm.LiftInput R i σ) : Prop :=
  (∃ th : X.src t s P →ₗ[ℂ] (R.HW i σ).H, X.IsLift th) ∧
    ∀ th : X.src t s P →ₗ[ℂ] (R.HW i σ).H, X.IsLift th →
      ∀ c, LiftFormsMainTerm.typePart R i σ t P c ≠ ⊥ →
        ∃ l : ℝ, X.ActsBy th (LiftFormsMainTerm.typePart R i σ t P c) l ∧ 0 < l ∧
          LiftFormsMainTerm.mainTerm i σ - 8 * ((D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * LiftFormsMainTerm.Lpr D b) ≤ Real.log l
variable {t : T} {s : ℂ →+* ℂ} {P : LevelP R.Pg D.R.r ℂ} (X : LiftFormsMainTerm.LiftInput R i σ)
  (HV : HMod (Bridge.Gf (Vc D i) → X.coef.W)) (φ : HV.H ≃ₗ[ℂ] X.src t s P)
  (hφ : ∀ x, (φ x : GA D (Vc D i) → X.coef.W) = X.coef.ext (HV.e x))
  (hip : ∀ x y, IntegrableOn (fun h => ⟪X.coef.ext (HV.e x) h, X.coef.ext (HV.e y) h⟫_ℂ) X.fd X.ν ∧
    ∫ h in X.fd, ⟪X.coef.ext (HV.e x) h, X.coef.ext (HV.e y) h⟫_ℂ ∂X.ν = ⟪x, y⟫_ℂ)
end Concl
variable (R)
def FirstAt (i : Fin D.R.m) (b : ℝ) : Prop :=
  ∀ t : T, TwistedLevelValues.PrimeToHost R t →
  ∀ (σ : D.what₂.LL →+* ℂ) (s : ℂ ≃+* ℂ), TwistedLevelValues.IsEmbOverK D σ s →
  ∀ P : LevelP R.Pg D.R.r ℂ, TwistedLevelValues.IsLocalLevel P →
  ∀ (cμ cη : (AE D)ˣ →* Circle) (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ), TwistedLevelValues.IsConjChars R i t s cμ cη m →
  ∀ ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (Datum.WO (Vc D i) (Wc D i) → ℂ),
    Datum.IsWeilDatumO R.ψ (Vc D i) (Wc D i) cμ (cμ * cη⁻¹) ω →
  ∀ BW : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ,
    (∀ ρ, Datum.IsONBasis (gramAt D (Wc D i) ρ) (cart (R.MW i σ) ρ) (BW ρ) (TwistedLevelValues.pW D i ρ)) →
  ∀ f₀ f : Datum.WO (Vc D i) (Wc D i) → ℂ,
    TwistedLevelValues.IsLevelVec R.ψ R.θ (Vc D i) (Wc D i) (cart (R.MW i σ)) (R.ΛV i) (R.ΛW i) (R.βV i) (R.βW i) (R.datWp i P) (R.Q t) m
      f₀ f →
    Lift.PtTheta R.ψ (Vc D i) (Wc D i) (TwistedLevelValues.ptAt R i σ BW f) →
  ∀ c : CoefA (Vc D i), c.Is →
  ∀ io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank,
    IsIoW R.θ (R.MW i σ) c ω (TwistedLevelValues.ptAt R i σ BW f) (TwistedLevelValues.deltaAtEmb D i σ) io →
  ∀ (ν : Measure (GA D (Vc D i))) (𝓕 : Set (GA D (Vc D i))),
    IsMeasDef (Vc D i) (lev D.sp.cm (Vc D i).gram (R.βV i) (TwistedLevelValues.datV i R.Pg (R.Q t) P m)) ν 𝓕 →
  ∀ (I : Type) [Fintype I] (y : I → Bridge.Gf (Vc D i)),
    Bridge.IsReps (Bridge.ratF (Vc D i)) (TwistedLevelValues.grpOf (Vc D i) (R.βV i) (TwistedLevelValues.datV i R.Pg (R.Q t) P m)) y →
  ∀ HV : HMod (Bridge.Gf (Vc D i) → c.W),
    HV.Is (Bridge.AdForms (Bridge.ratF (Vc D i)) c.coef.ρ (TwistedLevelValues.grpOf (Vc D i) (R.βV i) (TwistedLevelValues.datV i R.Pg (R.Q t) P m))
        (TwistedLevelValues.chrOf (Vc D i) (R.βV i) (TwistedLevelValues.datV i R.Pg (R.Q t) P m)))
      (Bridge.adInner (Bridge.ratF (Vc D i)) (TwistedLevelValues.grpOf (Vc D i) (R.βV i) (TwistedLevelValues.datV i R.Pg (R.Q t) P m)) y) →
    FirstConcl b t P ω (TwistedLevelValues.ptAt R i σ BW f) c io ν 𝓕 HV
def SecondAt (i : Fin D.R.m) (b : ℝ) : Prop :=
  ∀ (σ : D.what₂.LL →+* ℂ) (s : ℂ ≃+* ℂ) (t : T), LiftFormsMainTerm.SameOnK σ → (s : ℂ →+* ℂ).comp D.what₂.embLL = σ →
    LiftFormsMainTerm.GoodPlaces R t → ∀ (P : LevelP R.Pg D.R.r ℂ) (X : LiftFormsMainTerm.LiftInput R i σ), X.Is t (s : ℂ →+* ℂ) P →
      TwistedLevelValues.IsLocalLevel P → X.BV = R.BV i → Lift.PtTheta R.ψ (Vc D i) (Wc D i) X.pt → SecondConcl b t (s : ℂ →+* ℂ) P X
variable {R} {F : Face D A}
end GlobalTheory.AdelicLiftCompare
end


