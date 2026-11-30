-- Prove2me | Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:40:50.593448+00:00
-- url     : https://prove2.me/theorems/b8ec5e13-df17-5061-b3a9-ecd72407bd44
-- title:
--   Is Cusp Hom
-- statement:
--   Definitions and structural lemmas for Is Cusp Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsCuspHom.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RowLev
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
abbrev ModInst (D : D7) (V : HSp D) {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (pl : InfinitePlace D.host.F ≃ D.what₂.Tau) : Type :=
  InstData D.sp.cm V (fun v => M.ε (pl v)) (fun v => tauE D (pl v))
def IsSwitch {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
    {pl : InfinitePlace D.host.F ≃ D.what₂.Tau} (X : ModInst D V M pl)
    (θ : D.what₂.Tau → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (T : GA D V ≃* X.inst.GA) : Prop :=
  (letI : TopologicalSpace X.inst.Gf := X.inst.topf; Continuous T ∧ Continuous T.symm) ∧
    (∀ h, h ∈ GQ V ↔ T h ∈ X.inst.GFset) ∧
    (∀ h, X.inst.fmat (T h).2 =
      (Formalism.MainNotions.StandardLattice.finMat D.sp.cm.sig V.gram h).map (Algebra.TensorProduct.comm D.host.F _ _)) ∧
    ∀ v h, uMat ((T h).1 v) = M.fr (pl v) * Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ (pl v)) h * (M.fr (pl v))⁻¹
def levHom (I : AutInst) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    (σs : I.Ginf → (Hs →L[ℂ] Hs)) (μf : Measure I.Gf) [SigmaFinite μf] (fund : Set I.GA)
    (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)) (J : Set I.Gf) (χ : I.Gf → ℂ) :
    Set (Hs →L[ℂ] I.L2 μf fund) :=
  {A | A ∈ I.HomS σs μf fund R ∧ ∀ k ∈ J, (R (1, k)).comp A = χ k • A}
def IsCuspHom (I : AutInst) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
    {μf : Measure I.Gf} [SigmaFinite μf] {fund : Set I.GA} (A : Hs →L[ℂ] I.L2 μf fund) : Prop :=
  ∀ u, I.IsCuspFn (I.muA μf) (I.ext (A u))
def Represents {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
    {pl : InfinitePlace D.host.F ≃ D.what₂.Tau} {X : ModInst D V M pl} (T : GA D V ≃* X.inst.GA)
    {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] (tens : (∀ v, M.H (pl v)) → Hs)
    (μf : @Measure X.inst.Gf X.inst.instMeasurableSpaceGf) [@SigmaFinite _ X.inst.instMeasurableSpaceGf μf] {fund : Set X.inst.GA}
    (A : Hs →L[ℂ] X.inst.L2 μf fund) (Φ : MMap M) : Prop :=
  ∀ u : M.Vec, ∀ᵐ x ∂(X.inst.muA μf), Φ u (T.symm x) = X.inst.ext (A (tens fun v => (u (pl v) : M.H (pl v)))) x
end GlobalTheory.RowLev


