-- Prove2me | Definitions.hex_1d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesConjOfAdm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesConjOfAdm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:48:03.280068+00:00
-- url     : https://prove2.me/theorems/1d560574-7b60-539a-bf02-88c2368dd6d5
-- title:
--   Series Conj Of Adm
-- statement:
--   Definitions and structural lemmas for Series Conj Of Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesConjOfAdm.lean

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodTypes
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.PrimeDegreeVariant
open scoped Classical
section Local
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]
def ConjIn (ρ : Representation ℂ G V) (W : Submodule ℂ V) (j : Gn g n →* G)
    (π : Representation ℂ (GL (Fin n) ℚ_[g]) U) : Prop :=
  ∀ y ∈ W, y ≠ 0 → ∃ Λ : V →ₛₗ[starRingEnd ℂ] U, Λ y ≠ 0 ∧
    ∀ z ∈ W, Λ z ∈ fixK1 π ∧ ∀ h, Λ (ρ (j h) z) = π (lift g n h) (Λ z)
def typeSpan {ι T : Type} (ρ : Representation ℂ G V) (b : ι → V) (ty : ι → T) (π : T) : Submodule ℂ V :=
  Submodule.span ℂ {z | ∃ (x : G) (σ : ι), ty σ = π ∧ z = ρ x (b σ)}
end Local
local instance factPrime (D : D7) (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroPrime (D : D7) (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def facHom (D : D7) (k : Fin 2) (v : D.nd.PlG k) : Gn (D.host.g k) D.R.r →* G0g D.nd :=
  MonoidHom.mulSingle (fun kv : (Σ k : Fin 2, D.nd.PlG k) => GL (Fin D.R.r) (ZMod (D.host.g kv.1))) ⟨k, v⟩
abbrev LocRep (D : D7) (k : Fin 2) : Type 1 := Rep.{0} ℂ (GL (Fin D.R.r) ℚ_[D.host.g k])
abbrev Corr (D : D7) : Type 1 := ∀ (k : Fin 2) (v : D.nd.PlG k), LocRep D k → D.naut.LP (D.naut.plGw k v)
abbrev Comp (D : D7) : Type 1 := D.what₂.FT → ∀ k : Fin 2, D.nd.PlG k → LocRep D k
def SeriesTame (D : D7) (rc : Corr D) : Prop :=
  ∀ (k : Fin 2) (v : D.nd.PlG k) (π : LocRep D k), IsIrrRep π.ρ → GlobalTheory.SplitWeil.IsSmoothRep π.ρ →
    D.naut.lpDim (rc k v π) = D.R.r ∧
    ∀ f, (∃ u ∈ fixK1 π.ρ, actK π.ρ (D.ntypes.eSer k f) u ≠ 0) →
      D.naut.inePol (rc k v π) (D.ntypes.tg k v) =
        ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (D.ntypes.teichC k x)).prod
def ParamTie (D : D7) (i : D.nd.Loc) (rc : Corr D) (cp : Comp D) : Prop :=
  ∀ (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k), IsIrrRep (cp σ k v).ρ ∧ GlobalTheory.SplitWeil.IsSmoothRep (cp σ k v).ρ ∧
    D.naut.locW i σ (D.naut.plGw k v) = rc k v (cp σ k v)
def SeriesConj (D : D7) : Prop :=
  ∀ (k : Fin 2) (f : (ZMod (D.host.g k))[X]), IsLabel D k f →
    (D.ntypes.eSer k f).coeff.mapRange (starRingAut : ℂ ≃+* ℂ) (map_zero _) =
      (D.ntypes.eSer k (labAct D starRingAut k f)).coeff
variable {D : D7} {X : BaseLevelRowSide D}
def TypeTie (Y : Prov D X) (cp : Comp D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
    [FiniteDimensional ℂ EE] (S : RowSide D EE) (P : Pair D.what₂.LL (G0g D.nd))
    (j : S.RR.V →ₗ[D.what₂.LL] Y.sK.RR.V) {ι : Type} (b : ι → EE) (ty : ι → D.what₂.FT) : Prop :=
  ∃ (aE : EE →ₗ[ℂ] Y.EEK) (aA : ∀ μ, S.Amb μ →ₗ[ℂ] Y.sK.Amb μ), IsLevelIn Y S P j aE aA ∧
    ∀ σ k v, ConjIn Y.actEE (typeSpan Y.actEE (fun s => aE (b s)) ty σ) (facHom D k v) (cp σ k v).ρ
end GlobalTheory.GoodTypes


