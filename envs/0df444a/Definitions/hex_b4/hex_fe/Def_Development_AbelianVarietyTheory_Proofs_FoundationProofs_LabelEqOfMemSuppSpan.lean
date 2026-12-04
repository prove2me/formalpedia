-- Prove2me | Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfMemSuppSpan
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfMemSuppSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:42.178671+00:00
-- url     : https://prove2.me/theorems/b4fe6505-84b0-5f83-bba1-0cd7856f923b
-- title:
--   Label Eq Of Mem Supp Span
-- statement:
--   Definitions and structural lemmas for Label Eq Of Mem Supp Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LabelEqOfMemSuppSpan.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SeriesSupport
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.MainNotions.ArithmeticCylinders Formalism.BasicNotions Formalism.CyclotomicNorms
open scoped Classical
section Dual
variable {g : ℕ} [Fact g.Prime]
def conjAlg {G : Type} (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff (a.coeff.mapRange (starRingEnd ℂ) (map_zero _))
def suppSpan {n r : ℕ} (Ω : Rep.{0} ℂ (GL (Fin n) ℚ_[g])) (σ : Rep.{0} ℂ (GL (Fin r) ℚ_[g])) (t : ℕ) {s : ℕ}
    (χ : Fin s → (ZMod g)ˣ →* ℂˣ) : Submodule ℂ Ω :=
  Submodule.span ℂ {w | ∃ (π : Rep.{0} ℂ (GL (Fin n) ℚ_[g])) (φ : π ⟶ Ω) (u : π),
    SuppAdds ⟨r, σ⟩ ⟨n, π⟩ t χ ∧ u ∈ chainVecs π.ρ r t χ ∧ w = φ.hom u}
end Dual
local instance factTypePrime (D : D7) (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
abbrev LocRep (D : D7) (k : Fin 2) (n : ℕ) : Type 1 := Rep.{0} ℂ (GL (Fin n) ℚ_[D.host.g k])
variable (D : D7)
  (σ : D.ntypes.Par → ∀ k, D.nd.PlG k → LocRep D k D.R.r)
  (ΩV : D.what₂.Tup → ℕ → ∀ k, D.nd.PlG k → LocRep D k D.R.nV)
  (ιV : ∀ μ j k v, D.what₂.Mt μ j →ₗ[ℂ] ΩV μ j k v)
  (ΩX : D.what₂.Tup → ∀ k, D.nd.PlG k → LocRep D k D.R.rankX')
  (ιX : ∀ μ k v, D.what₂.Amb μ →ₛₗ[starRingEnd ℂ] ΩX μ k v)
def LabelTie : Prop :=
  ∀ σ' k v, ∃ u ∈ fixK1 (σ σ' k v).ρ, actK (σ σ' k v).ρ (D.ntypes.eSer k (D.ntypes.labPar k σ' v)) u ≠ 0
def ActionTieV : Prop :=
  ∀ μ j, 1 ≤ j → j ≤ D.R.m → ∀ k v, Function.Injective (ιV μ j k v) ∧
    ∀ a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Gn (D.host.g k) D.R.r)), ∀ F,
      ιV μ j k v (D.ntypes.onMt μ j (atPlace D k v a) F) = actTop (ΩV μ j k v).ρ D.R.r D.R.t a (ιV μ j k v F)
def ActionTieX : Prop :=
  ∀ μ k v, Function.Injective (ιX μ k v) ∧
    ∀ a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Gn (D.host.g k) D.R.r)), ∀ F,
      ιX μ k v (D.ntypes.onAmb μ (atPlace D k v a) F) =
        actTop (ΩX μ k v).ρ D.R.r (D.R.m * D.R.t) (conjAlg a) (ιX μ k v F)
def SupportV : Prop :=
  ∀ μ j, 1 ≤ j → j ≤ D.R.m → ∀ k v, ∃ χ : (ZMod (D.host.g k))ˣ →* ℂˣ, ∀ σ', ∀ F ∈ D.ntypes.MtPar μ j σ',
    ιV μ j k v F ∈ suppSpan (ΩV μ j k v) (σ σ' k v) D.R.t (fun _ : Fin 1 => χ)
def SupportX : Prop :=
  ∀ μ k v, ∃ χ : Fin D.R.m → (ZMod (D.host.g k))ˣ →* ℂˣ, ∀ σ', ∀ F ∈ D.ntypes.AmbPar μ σ',
    ιX μ k v F ∈ suppSpan (ΩX μ k v) (σ σ' k v) D.R.t χ
end GlobalTheory.SeriesSupport


