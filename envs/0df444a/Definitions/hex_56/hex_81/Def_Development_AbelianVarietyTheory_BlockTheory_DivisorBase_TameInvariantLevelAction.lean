-- Prove2me | Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:37:46.967152+00:00
-- url     : https://prove2.me/theorems/56811109-efdb-467e-9f01-55cbbb711dc6
-- title:
--   Tame Invariant Level Action
-- statement:
--   Definitions and structural lemmas for Tame Invariant Level Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TameInvariantLevelAction.lean

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev OAf (D : D7) : Subring (EAf D) := Formalism.L2.Herm.intAf D.host.F D.host.E
def finR (V : HSp D) {r : ℕ} (hr : V.rank = r) : GA D V →* GL (Fin r) (EAf D) :=
  (Units.map (Matrix.reindexRingEquiv (EAf D) (finCongr hr)).toRingHom.toMonoidHom).comp (finE V)
def IsLatBasis (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (EAf D)) : Prop :=
  ∀ z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E, z ∈ latHat V ↔
    ∀ i, (Units.val (β⁻¹ : GL (Fin r) (EAf D))).mulVec
      (fun a => swapAE D (z (Fin.cast hr.symm a))) i ∈ OAf D
def IsLift (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
    (g : Formalism.L2.DIV.G0 Pg r) (κ : GA D V) : Prop :=
  κ ∈ GfC V ∧ ∃ h : finR V hr κ ∈ Formalism.L2.DIV.St β, ∀ w : ↥Pg, Formalism.L2.DIV.redAt β w.1 ⟨finR V hr κ, h⟩ = g w
def chiDetG0 {E : Type} [Field E] [NumberField E] {K : Type} [Field K] (Pg : Finset (Formalism.L2.DIV.Pl E)) (r : ℕ)
    (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ) : Formalism.L2.DIV.G0 Pg r →* Kˣ :=
  ∏ w : ↥Pg, (χ w).comp (Matrix.GeneralLinearGroup.det.comp
    (Pi.evalMonoidHom (fun w : ↥Pg => GL (Fin r) (Formalism.L2.DIV.kP w.1)) w))
def IsInvTame {K : Type} [Field K] (σ₀ : K →+* ℂ) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (μ : (AE D)ˣ →* Circle)
    (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ) : Prop :=
  ∀ (x : (AE D)ˣ) (u ub : (OAf D)ˣ), infPart D (x : AE D) = 1 →
    ((u : OAf D) : EAf D) = swapAE D (finPart D (x : AE D)) →
    ((ub : OAf D) : EAf D) = swapAE D (finPart D (cA D (x : AE D))) →
    ((μ x : Circle) : ℂ) =
      ∏ w : ↥Pg, (σ₀ ((χ w (Units.map (Formalism.L2.DIV.resS D.host.F w.1).toMonoidHom u) : Kˣ) : K))⁻¹ *
        σ₀ ((χ w (Units.map (Formalism.L2.DIV.resS D.host.F w.1).toMonoidHom ub) : Kˣ) : K)
def Induces {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : Datum H) (l : Level H) (V : HSp D) {r : ℕ} (hr : V.rank = r)
    (ι₀ : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)) (β : GL (Fin r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
    (g : Formalism.L2.DIV.G0 Pg r) (γ : Dw.La →ₗ[𝓞 D.host.E] Dw.La) : Prop :=
  ∀ κ, IsLift V hr β Pg g κ →
    ∀ a ∈ l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) Dw.La),
      ∃ w ∈ latGHat V 1,
        (finHom V κ).1.mulVec (finVec V (ι₀ a ∘ Fin.cast hr)) - finVec V (ι₀ (γ a) ∘ Fin.cast hr) = (l.M : ℕ) • w
def readAd (T : Core D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (c : (T.U j σ).Comp → ℂ) (a : (D.host.E →+* ℂ) × ℕ → ℕ)
    (f : T.R j) (h : GA D (T.V j σ)) : ℂ :=
  (lieFac (T.Q.Dw j) (xiR D) a : ℂ) * (c (T.dict j σ h).1 * T.mu j σ h *
    rdU (T.U j σ) f (T.dict j σ h).1 (T.dict j σ h).2)
def levOf {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {G : Type} (γ : G → Dw.La →ₗ[𝓞 D.host.E] Dw.La) (g : G) :
    (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La) :=
  (γ g, LinearMap.id)
def geoAct (T : Core D) (j : ℕ) {G : Type} [Group G] (γ : G → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) (g : G) :
    T.R j →ₗ[T.Q.c.F] T.R j :=
  actLev (Xo := T.Q.Xo j) T.Q.c (levOf γ) g
def IntegralAt (T : Core D) (j : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (f : T.R j) : Prop :=
  ∀ y : T.PtM j la, T.nrmM j la y f ≤ 1
structure LevelActionLaws (T : CoreJ D) (j : ℕ) (β : GL (Fin D.R.r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
    (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ)
    (γ : Formalism.L2.DIV.G0 Pg D.R.r → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) : Prop where

  act : ActLev (Xo := T.Q.Xo j) T.Q.c (levOf γ)

  cusp : ∀ a n, Dom a n → ∀ g, ∀ f ∈ T.toCore.cuspA j a n, geoAct T.toCore j γ g f ∈ T.toCore.cuspA j a n

  lift : ∀ σ, GoodEmb T.Q.c σ → ∀ (hr : (T.V j σ).rank = D.R.r) g, ∃ κ, IsLift (T.V j σ) hr β Pg g κ

  read : ∀ σ, GoodEmb T.Q.c σ → ∀ (hr : (T.V j σ).rank = D.R.r) (n : ℕ), Even n →
    ∃ c : (T.U j σ).Comp → ℂ, CUnit c ∧ ∀ a, Dom a n → ∀ g κ, IsLift (T.V j σ) hr β Pg g κ →
      ∀ f ∈ T.toCore.cuspA j a n, ∀ h : GA D (T.V j σ),
        readAd T.toCore j σ c a (geoAct T.toCore j γ g f) h =
          σ ((chiDetG0 Pg D.R.r χ g : (T.Q.c.F)ˣ) : T.Q.c.F) * readAd T.toCore j σ c a f (h * κ)

  integral : ∀ a n, Dom a n → ∀ g, ∀ f ∈ T.toCore.cuspA j a n, ∀ la,
    IntegralAt T.toCore j la f → IntegralAt T.toCore j la (geoAct T.toCore j γ g f)
def GeoLevelAction : Prop :=
  ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, InR D j →
    ∀ (hr : (D.sp.W j).rank = D.R.r) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)),
      (∀ w, w ∈ Pg ↔ T.Q.l.Mb ≤ w.asIdeal) →
    ∀ β : GL (Fin D.R.r) (EAf D), IsLatBasis (D.sp.W j) hr β →
    ∀ χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ,
      IsInvTame T.toCore.σ₀ Pg (T.chiW j T.toCore.σ₀) χ →
      (∀ g, ∃ γ₀, Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g γ₀) ∧
      ∀ γ : Formalism.L2.DIV.G0 Pg D.R.r → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La,
        (∀ g, Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g (γ g)) → LevelActionLaws T j β Pg χ γ
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts


