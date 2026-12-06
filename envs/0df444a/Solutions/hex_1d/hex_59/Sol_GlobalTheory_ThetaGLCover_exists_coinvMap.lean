-- Prove2me | solution 1 for GlobalTheory.ThetaGLCover.exists_coinvMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:04:58.145431+00:00
-- url     : https://prove2.me/submissions/aff9fb54-2759-4f77-9346-132a489df19d

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingTopEmb
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatSweepSmoothlyInduced
import Definitions.hex_e4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankFiltrationExists
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_28.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfFiniteDimensional
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_SmGL_FinitenessModel_hasFiniteLength_of_finiteDimensional
import Theorems.hex_81.hex_16.Thm_GlobalTheory_ThetaGLCover_coinvMk_surjective
import Theorems.hex_97.hex_93.Thm_GlobalTheory_ThetaGLCover_exists_indEquiv
import Theorems.hex_ad.hex_af.Thm_GlobalTheory_ThetaGLCover_exists_indLower_coinv
import Theorems.hex_49.hex_b0.Thm_GlobalTheory_ThetaGLCover_finiteDimensional_coinv
import Theorems.hex_c1.hex_85.Thm_GlobalTheory_ThetaGLCover_isSmooth_coinvRep
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_ThetaGLCover_isSmooth_levRep
import Theorems.hex_d0.hex_62.Thm_GlobalTheory_ThetaGLCover_leftOp_apply
import Theorems.hex_f1.hex_69.Thm_GlobalTheory_ThetaGLCover_mem_rel_of_coinvMk
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {k}
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
namespace GlobalTheory.ThetaGLCover
section Strata
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
end Strata
end GlobalTheory.ThetaGLCover
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open GlobalTheory GlobalTheory.ThetaGLCover
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
theorem solution (e : c ⊕ d ≃ a) {κ : ℕ} (hκ : κ = Fintype.card c) {ψ : GL b k →* ℂˣ}
    (hψ : IsSmoothChar ψ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ (Levi k (Two c d)) W),
      IsSmooth τ ∧ HasFiniteLength τ ∧
    ∃ q : SB (RankIn k a b {κ}) →ₗ[ℂ] IndSpLower (two e) τ, Function.Surjective q ∧
      (∀ g (Φ Φ' : SB (RankIn k a b {κ})), (∀ x, Φ'.1 x = (rChar k a b g : ℂ) * Φ.1 (rAct _ x g)) →
        q Φ' = parIndLower (two e) τ g (q Φ)) ∧
      ∀ Φ, q Φ = 0 → Φ ∈ Submodule.span ℂ {w : SB (RankIn k a b {κ}) | ∃ (h : GL b k)
        (Ψ : SB (RankIn k a b {κ})), ∀ x, w.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) - Ψ.1 x} := by
  haveI := finiteDimensional_coinv e hκ hψ
  refine ⟨_, _, _, coinvRep e {κ} ψ, isSmooth_coinvRep _ _ _,
    FinitenessModel.hasFiniteLength_of_finiteDimensional _, ?_⟩
  refine (exists_indEquiv (k := k) (b := b) e hκ).elim fun E hE => ?_
  refine (exists_indLower_coinv e (isSmooth_levRep (k := k) (b := b) e {κ})
    (coinvMk e {κ} ψ) (leftOp e {κ} ψ) (coinvMk_surjective e {κ} ψ) (mem_rel_of_coinvMk e {κ} ψ)).elim
    fun q hh => ?_
  have h1 := hh.1
  have hq := hh.2.1
  have h2 := hh.2.2
  refine ⟨q ∘ₗ E.toLinearMap, h1.comp E.surjective, fun g Φ Φ' h => ?_, fun Φ hΦ => ?_⟩
  · have : E Φ' = parIndLower (two e) (levRep k b e {κ}) g (E Φ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        rw [parIndLower_apply, hE, hE, h, map_mul, rAct_mul, Units.val_mul, mul_assoc])))
    exact (congrArg q this).trans (hq _ _)
  · have h3 := h2 (E Φ) hΦ
    rw [← E.symm_apply_apply Φ]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ h3 : E Φ ∈ Submodule.comap E.symm.toLinearMap _)
    rintro w ⟨h, z, hw⟩
    obtain ⟨Ψ, rfl⟩ := E.surjective z
    let Ψ' : SB (RankIn k a b {κ}) := twist (sbRep (lAct {κ}) (lAct_one _) (lAct_mul _)
      (continuous_slice (lAct {κ}) (continuous_lAct _))) ψ h Ψ
    have hΨ' : ∀ x, Ψ'.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) := fun _ => rfl
    clear_value Ψ'
    have : w = E (Ψ' - Ψ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        have h4 : rAct _ (colL e {κ} y h).1 x = lAct _ (rAct _ y.1 x) h := Subtype.ext (by
          show (rAct _ (lAct _ y.1 h) _).1 = _
          rw [rAct_val, lAct_val, lAct_val, rAct_val, Matrix.mul_assoc])
        rw [hw, Submodule.coe_sub, Pi.sub_apply, leftOp_apply, hE, hE, hE, Submodule.coe_sub, Pi.sub_apply,
          hΨ', h4]
        ring)))
    refine Submodule.subset_span ⟨h, Ψ, fun x => ?_⟩
    rw [this, LinearEquiv.coe_coe, E.symm_apply_apply, Submodule.coe_sub, Pi.sub_apply, hΨ']
