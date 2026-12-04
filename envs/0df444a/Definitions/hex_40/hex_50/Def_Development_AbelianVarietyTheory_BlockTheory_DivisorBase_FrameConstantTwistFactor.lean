-- Prove2me | Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:44:15.067613+00:00
-- url     : https://prove2.me/theorems/40508799-3496-571e-8b5d-3f000af8682e
-- title:
--   Frame Constant Twist Factor
-- statement:
--   Definitions and structural lemmas for Frame Constant Twist Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FrameConstantTwistFactor.lean

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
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
open NumberField
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.FD (Frame)
section Frame
variable {D : D7} {S T : HSp D}
def frameVec (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (vac : WO S T → ℂ) (g : GA D T) : WO S T → ℂ :=
  om (1, g) vac
def IsFrameConst (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (vac : WO S T → ℂ) (g : GA D T)
    (th : WO S T → ℂ) (c : ℂ) : Prop :=
  th ≠ 0 ∧ frameVec om vac g = c • th
end Frame
section Cover
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c' : Coeff l} {n r : ℕ}
def cXi (W : HSp D) (σ' : c'.F →+* ℂ) (d : DeltaDat Xo c' n)
    (U₂ : Unf d.Xo₂ d.c₂ (σ'.comp (d.eF.symm : d.c₂.F →+* c'.F)) r)
    (dict₂ : GA D W → Σ k, Frame (U₂.X k).Ψ r) (g : GA D W) : ℂ :=
  rdU U₂ d.cδ (dict₂ g).1 (dict₂ g).2
end Cover
section Row
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
def ConstTwist (t : T0) (z : ℂ) (cx : GA D (Wc D i) → ℂ) : Prop :=
  ∀ (g : GA D (Wc D i)) (th : WO (Vc D i) (Wc D i) → ℂ) (c : ℂ),
    IsFrameConst (R.ωP i A.μ0) (R.vacP i) g th c → IsFrameConst (R.ωP i t) (R.vacP i) g th (z * c * cx g)
def WeilTwist (t : T0) : Prop :=
  ∀ (h : GA D (Vc D i)) (g : GA D (Wc D i)) (y x : (AE D)ˣ), IsDetRoot (Vc D i) h y → IsDetRoot (Wc D i) g x →
    ∀ f, IsThetaFunO R.ψ (Vc D i) (Wc D i) f →
      R.ωP i t (h, g) f = (((R.xi t x * (R.xi t y)⁻¹ : Circle) : ℂ)) • R.ωP i A.μ0 (h, g) f
end Row
def TwistFactor : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (i : Fin D.R.m)
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c' : Coeff l)
    (σ' : c'.F →+* ℂ) (jL : D.what₂.LL →+* c'.F) (r : ℕ) (hr : (Wc D i).rank = r)
    (dδ : T0 → DeltaDat Xo c' (Vc D i).rank)
    (U₂ : ∀ t, Unf (dδ t).Xo₂ (dδ t).c₂ (σ'.comp ((dδ t).eF.symm : (dδ t).c₂.F →+* c'.F)) r)
    (dict₂ : ∀ t, GA D (Wc D i) → Σ k, Frame ((U₂ t).X k).Ψ r)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (xi : T0 → (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ),
    R.Char F →
    σ'.comp jL = D.what₂.embLL →
    CovPin Xo c' dδ → LatEmb (Wc D i) ι → LatIsom (Wc D i) Dw.EF ι →
    (∀ t, XiIs R i t (xi t)) →
    CXiVal (Wc D i) hr σ' dδ U₂ dict₂ ι x₀ xi →
    (∀ t g, ∃ a : D.what₂.LL, cXi (Wc D i) σ' (dδ t) (U₂ t) (dict₂ t) g = D.what₂.embLL a) →
    ∀ t : T0, ∃ ζ : D.what₂.LL, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) ∧
      ConstTwist R i t (D.what₂.embLL ζ) (cXi (Wc D i) σ' (dδ t) (U₂ t) (dict₂ t))
def TwistFactorFree : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (i : Fin D.R.m)
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c' : Coeff l)
    (σ' : c'.F →+* ℂ) (r : ℕ) (hr : (Wc D i).rank = r)
    (dδ : T0 → DeltaDat Xo c' (Vc D i).rank)
    (U₂ : ∀ t, Unf (dδ t).Xo₂ (dδ t).c₂ (σ'.comp ((dδ t).eF.symm : (dδ t).c₂.F →+* c'.F)) r)
    (dict₂ : ∀ t, GA D (Wc D i) → Σ k, Frame ((U₂ t).X k).Ψ r)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (xi : T0 → (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ),
    R.Char F →
    (∀ t, XiIs R i t (xi t)) →
    CXiVal (Wc D i) hr σ' dδ U₂ dict₂ ι x₀ xi →
    ∃ κ : ℂ, (∃ m : ℕ, 0 < m ∧ κ ^ m = 1) ∧
      ∀ t : T0, ConstTwist R i t κ (cXi (Wc D i) σ' (dδ t) (U₂ t) (dict₂ t))
end GlobalTheory.IndefiniteRowSideFullHecke.FrameConstantVectors
end


