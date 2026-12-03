-- Prove2me | Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:31.402284+00:00
-- url     : https://prove2.me/theorems/aef98bb5-b45c-5f65-9df8-6f16d059e3b3
-- title:
--   Is Int Ov
-- statement:
--   Definitions and structural lemmas for Is Int Ov, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntOv.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitHecke
section Pure
variable (O : Type) [CommRing O] {K : Type} [Field K] [Algebra O K]
def IsInt (x : K) : Prop := ∃ o : O, algebraMap O K o = x
def IntM {m n : ℕ} (x : Matrix (Fin m) (Fin n) K) : Prop := ∀ i j, IsInt O (x i j)
def GInt {n : ℕ} (x : GL (Fin n) K) : Prop := IntM O x.1 ∧ IntM O (x⁻¹).1
def Hk (p : O) (j : ℕ) {n : ℕ} (x : GL (Fin n) K) : Prop :=
  IntM O x.1 ∧ IntM O (algebraMap O K p • (x⁻¹).1) ∧ ∃ u : Oˣ, x.1.det = algebraMap O K (p ^ j * u)
def Reps {n : ℕ} {ι : Type} (x : GL (Fin n) K) (R : Finset ι) (ρ : ι → GL (Fin n) K) : Prop :=
  (∀ γ ∈ R, ∃ k₁ k₂, GInt O k₁ ∧ GInt O k₂ ∧ ρ γ = k₁ * x * k₂) ∧
    ∀ k₁ k₂, GInt O k₁ → GInt O k₂ → ∃! γ, γ ∈ R ∧ GInt O ((ρ γ)⁻¹ * (k₁ * x * k₂))
variable {O}
end Pure
variable {D : D7}
abbrev Ov (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : Type := v.adicCompletionIntegers D.host.F
def Chart (e : AE D) (v : HeightOneSpectrum (𝓞 D.host.F)) (π : AE D →+* Fv D.host.F v) : Prop :=
  Function.Surjective π ∧ (∀ a, π a = 0 ↔ e * a = 0) ∧
    (∀ y : AF D.host.F, π (algebraMap (AF D.host.F) (AE D) y) = evalV D.host.F v (sndA D.host.F y)) ∧
    ∀ a, finPart D (e * a) ∈ intAE D ↔ IsInt (Ov D v) (π a)
def Frame (V : HSp D) (e : AE D) {v : HeightOneSpectrum (𝓞 D.host.F)} (π : AE D →+* Fv D.host.F v)
    (β : GL (Fin V.rank) (Fv D.host.F v)) : Prop :=
  ∀ y : Fin V.rank → AE D, (fun i => finPart D (e * y i)) ∈ LamHat V ↔
    ∀ i, IsInt (Ov D v) (((β⁻¹).1 *ᵥ fun k => π (y k)) i)
def rho (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)} (π : AE D →+* Fv D.host.F v)
    (β : GL (Fin V.rank) (Fv D.host.F v)) : GA D V →* GL (Fin V.rank) (Fv D.host.F v) :=
  (MulAut.conj β⁻¹).toMonoidHom.comp ((Matrix.GeneralLinearGroup.map π).comp (matHom V))
end GlobalTheory.SplitHecke
end


