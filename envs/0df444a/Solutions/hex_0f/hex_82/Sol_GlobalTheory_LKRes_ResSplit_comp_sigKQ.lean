-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.comp_sigKQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:47:01.558217+00:00
-- url     : https://prove2.me/submissions/f7c65582-819c-48b5-836b-d9be894e70e0

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_07.hex_70.Thm_GlobalTheory_LKRes_ResSplit_coe_frobQ
import Theorems.hex_b6.hex_79.Thm_GlobalTheory_LKRes_ResSplit_comp_tmul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (x : KQ p K r) :
    comp p K hq r i (sigKQ p K r x) = comp p K hq r (i + 1) x := by
  have h : ∀ y : K ⊗[ℚ_[p]] Qr p r, comp p K hq r i (sigKQ p K r y) = comp p K hq r (i + 1) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)
    | tmul a b =>
      have h1 : sigKQ p K r (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) = (a ⊗ₜ[ℚ_[p]] frobQ p r b : K ⊗[ℚ_[p]] Qr p r) :=
        Algebra.TensorProduct.map_tmul _ _ a b
      rw [h1]
      apply Subtype.ext
      rw [comp_tmul, comp_tmul, coe_frobQ, pow_succ, AlgEquiv.mul_apply]
    | add y z hy hz =>
      have e1 : sigKQ p K r (y + z) = sigKQ p K r y + sigKQ p K r z := map_add _ _ _
      have e2 : comp p K hq r (i + 1) (y + z) = comp p K hq r (i + 1) y + comp p K hq r (i + 1) z := map_add _ _ _
      rw [e1, map_add, e2, hy, hz]
  exact h x
end GlobalTheory.LKRes.ResSplit
