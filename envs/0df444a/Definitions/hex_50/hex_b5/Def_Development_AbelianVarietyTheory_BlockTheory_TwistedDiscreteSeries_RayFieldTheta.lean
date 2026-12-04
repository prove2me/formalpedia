-- Prove2me | Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RayFieldTheta
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:36:12.548888+00:00
-- url     : https://prove2.me/theorems/50b5571e-ca80-520d-b817-3f803761af43
-- title:
--   Ray Field Theta
-- statement:
--   Definitions and structural lemmas for Ray Field Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RayFieldTheta.lean

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ContainsRayField {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (M : ℕ) : Prop :=
  ∀ 𝔓 : HeightOneSpectrum (𝓞 L), ((M : ℕ) : 𝓞 L) ∉ 𝔓.asIdeal →
    ∃ (f : ℕ) (α : 𝓞 K),
      Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm (𝔓.asIdeal.comap (RingOfIntegers.mapRingHom φ)) ^ f ∧
      (𝔓.asIdeal.comap (RingOfIntegers.mapRingHom φ)) ^ f = Ideal.span {α} ∧ ((M : ℕ) : 𝓞 K) ∣ α - 1
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Tuple
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable (D) in

def embK : D.host.K →+* D.what₂.LL := D.embE.comp (algebraMap D.host.K D.host.E)
def tupLevel (t : T0) : ℕ :=
  D.host.g 0 * D.host.g 1 * ∏ q ∈ (R.Q t).image (fun PP => Nat.card (kP PP)), q
structure FieldHyp (t : T0) : Prop where
  xi : ∀ x, ((R.xi t x : Circle) : ℂ) ∈ D.what₂.embLL.fieldRange
  eta : ∀ P, Formalism.L2.Host.etaAlg D.host R.C.eta P ∈ D.what₂.embLL.fieldRange
  roots : ∀ PP ∈ R.Q t, ∃ z : D.what₂.LL, IsPrimitiveRoot z (Nat.card (kP PP))
  comp : ContainsRayField (embK D) (tupLevel R t)
def RatAt (i : Fin D.R.m) (ph : ℂ) (t : T0) : Prop :=
  ∀ x₀ : A.fam.amb.FL i t, ∃ y : Fin (R.nW i) → D.what₂.LL,
    (R.HW i (sg0 D A)).e ((R.FW i).j (sg0 D A) y) = ph • R.thF i t (R.jV i t x₀) ∧
    ph • R.thG i t (R.jV i t x₀) =
      (R.FW i).j (sg0 D A) ((R.FW i).eOp (fun g => (idemOf A.X).coeff g) y)
end Tuple
def RatThetaAt (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
    (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
    (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ) (i : Fin D.R.m) : Prop :=
  R.Char F → Nonempty (FWTie T R κ v₀) → RhoTie R → OMPins T R κ v₀ O i → PhaseTie T R κ v₀ O ph i → QGuard R →
    ∀ t : T0, FieldHyp R t → RatAt R i (ph i) t
def RatTheta : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
    (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
    (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ) (i : Fin D.R.m),
    RatThetaAt T R F κ v₀ O ph i
end GlobalTheory.IndefiniteRowSideFullHecke.RayFieldTheta


