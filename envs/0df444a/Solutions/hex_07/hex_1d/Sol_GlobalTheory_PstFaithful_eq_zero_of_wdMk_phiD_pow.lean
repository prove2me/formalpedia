-- Prove2me | solution 1 for GlobalTheory.PstFaithful.eq_zero_of_wdMk_phiD_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:20.938491+00:00
-- url     : https://prove2.me/submissions/fea10b4a-4aff-41c3-8a69-e27a3c0e1ac3

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_c5.hex_dc.Thm_GlobalTheory_PstFaithful_exists_idem
import Theorems.hex_3a.hex_3d.Thm_GlobalTheory_PstFaithful_exists_translate
import Theorems.hex_51.hex_3c.Thm_GlobalTheory_PstFaithful_exists_action
import Theorems.hex_ea.hex_97.Thm_GlobalTheory_PstFaithful_eq_zero_of_translate
import Theorems.hex_fa.hex_71.Thm_GlobalTheory_PstFaithful_isSemisimpleRing_tensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_8d.Thm_GlobalTheory_Pst_phiD_injective
import Theorems.hex_64.hex_68.Thm_GlobalTheory_Pst_phiD_pow_mulD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful
variable {l : ℕ} [hl : Fact l.Prime] (LL : FinExt l)
namespace GlobalTheory.PstFaithful
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) (K LL : FinExt l)
    (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
    (ρ : Representation ↥LL.1 ↥(GK K) V) (x : ↥(Dpst P ρ))
    (hx : ∀ n : ℕ, wdMk P ι ρ ((phiD P ρ ^ n) x) = 0) : x = 0 := by
  have := isSemisimpleRing_tensor LL
  obtain ⟨α, hα⟩ := exists_action (k := ℚ_[l]) (mulD P ρ) fun c =>
    LinearMap.ext fun y => Subtype.ext (by
      have : mulV P ↥LL.1 V (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) c) =
          algebraMap ↥LL.1 _ (algebraMap ℚ_[l] ↥LL.1 c) :=
        end_ext P fun v b => by
          rw [mulV_tmul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, tmul_smul,
            Module.algebraMap_end_apply, algebraMap_smul]
      exact LinearMap.congr_fun this y.1)
  let π₀ := Algebra.TensorProduct.productMap (MaximalUnramifiedExtension l).val LL.1.val
  have hπ₀ : ∀ (c : ↥(MaximalUnramifiedExtension l)) (a : ↥LL.1), π₀ (c ⊗ₜ a) = (c : Om l) * a := fun _ _ => rfl
  let := algC ι LL
  obtain ⟨e, he, hk⟩ := exists_idem (mulD P ρ) ℂ (urC ι) α (ι.toRingHom.comp π₀.toRingHom)
    (fun a => 1 ⊗ₜ a) (fun c => c ⊗ₜ 1) (fun a => (hα 1 a).trans (by rw [map_one, one_mul]))
    (fun c => (hα c 1).trans (by rw [map_one, mul_one]))
    (fun a => congrArg ι ((hπ₀ 1 a).trans (one_mul (a : Om l))))
    (fun c => congrArg ι ((hπ₀ c 1).trans (mul_one (c : Om l))))
  have he0 : π₀ e ≠ 0 := fun h => by
    have h' : ι (π₀ e) = 1 := he
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  refine eq_zero_of_translate α hα (fun n => frobUr l ^ n) (fun n => phiD P ρ ^ n) (fun n => ?_)
    (phiD_pow_mulD P ρ) e x (fun n => hk _ (hx n)) fun I hI => exists_translate LL I hI e he0
  rw [End.coe_pow]
  exact (phiD_injective P ρ).iterate n
end GlobalTheory.PstFaithful
