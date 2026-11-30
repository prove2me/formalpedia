-- Prove2me | solution 1 for GlobalTheory.AntiLAdic.isFrob_conjHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:32.742291+00:00
-- url     : https://prove2.me/submissions/3ed2f1d8-8307-43ca-a78e-c886aee4be00

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Theorems.hex_9a.hex_86.Thm_GlobalTheory_AntiLAdic_conjHom_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal
import Theorems.hex_71.hex_ff.Thm_GlobalTheory_AntiRamConj_moveVal_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiLAdic
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (cc : Ω ≃+* Ω)
  (hc : ∀ x : E, ∃ y : E, cc.symm (algebraMap E Ω x) = algebraMap E Ω y)
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (cc : Ω ≃+* Ω)
  (hc : ∀ x : E, ∃ y : E, cc.symm (algebraMap E Ω x) = algebraMap E Ω y)
namespace GlobalTheory.AntiLAdic
namespace _root_.GlobalTheory.AntiLAdic
theorem _root_.solution [NumberField E] {B : ValuationSubring Ω} {q : ℕ} {σ : _root_.Formalism.ConjugateSelfDual.G E Ω} (hσ : _root_.Formalism.ConjugateSelfDual.IsFrob (F := E) B q σ) :
    _root_.Formalism.ConjugateSelfDual.IsFrob (F := E) (_root_.GlobalTheory.AntiRamConj.moveVal cc B) q (_root_.GlobalTheory.AntiLAdic.conjHom cc hc σ) := by
  obtain ⟨hdec, hval⟩ := hσ
  refine ⟨?_, ?_⟩
  · rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff] at hdec ⊢
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, _root_.GlobalTheory.AntiRamConj.mem_moveVal,
      ← map_inv, AlgEquiv.smul_def, _root_.GlobalTheory.AntiLAdic.conjHom_apply,
      RingEquiv.symm_apply_apply, _root_.GlobalTheory.AntiRamConj.mem_moveVal]
    conv_rhs => rw [← hdec]
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  · intro x hx
    rw [ValuationSubring.valuation_le_one_iff, _root_.GlobalTheory.AntiRamConj.mem_moveVal] at hx
    rw [_root_.GlobalTheory.AntiRamConj.moveVal_lt_one, map_sub, map_pow,
      _root_.GlobalTheory.AntiLAdic.conjHom_apply, RingEquiv.symm_apply_apply]
    exact hval _ ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)
end _root_.GlobalTheory.AntiLAdic
end GlobalTheory.AntiLAdic
