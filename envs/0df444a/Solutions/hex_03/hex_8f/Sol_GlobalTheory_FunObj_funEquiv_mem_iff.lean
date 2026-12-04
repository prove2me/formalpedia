-- Prove2me | solution 1 for GlobalTheory.FunObj.funEquiv_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:49.965029+00:00
-- url     : https://prove2.me/submissions/1df5ff19-5277-4992-b494-ce3321d25c18

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_cd.hex_6d.Thm_GlobalTheory_FunObj_funEquiv_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
namespace GlobalTheory.FunObj
theorem _root_.solution {O : Type} [CommRing O] [Algebra O K] (M M' : ι → Submodule O (MP K n))
    (hle : ∀ x ∈ tensorLat O K M, x ∈ VV K σ)
    (hf : ∀ τ, ∀ f ∈ M τ, ∃ g ∈ M' τ, (genM K n).det ^ funExp (σ τ) * g = cofAct K n f)
    (hr : ∀ τ, ∀ g ∈ M' τ, ∃ f ∈ M τ, (genM K n).det ^ funExp (σ τ) * g = cofAct K n f) (F : VV K σ) :
    F.1 ∈ tensorLat O K M ↔ (funEquiv σ F).1 ∈ tensorLat O K M' := by
  constructor
  · intro h
    obtain ⟨G, hG, e⟩ := funRel_exists M M' _ hf F.1 h
    rwa [funRel_unique (funEquiv_rel σ F) e]
  · intro h
    obtain ⟨F', hF', e⟩ := funRel_exists_rev M M' _ hr _ h
    have h1 : funEquiv σ ⟨F', hle _ hF'⟩ = funEquiv σ F :=
      Subtype.ext (funRel_unique (funEquiv_rel σ ⟨F', hle _ hF'⟩) e)
    have h2 := (funEquiv σ).injective h1
    rwa [← h2]
end GlobalTheory.FunObj
