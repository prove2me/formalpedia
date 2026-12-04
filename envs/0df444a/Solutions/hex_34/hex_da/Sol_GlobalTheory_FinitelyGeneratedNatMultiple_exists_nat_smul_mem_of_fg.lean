-- Prove2me | solution 1 for GlobalTheory.FinitelyGeneratedNatMultiple.exists_nat_smul_mem_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:33:39.415479+00:00
-- url     : https://prove2.me/submissions/14648f2d-3c9f-4f1f-abec-6538c6ad36fa

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_0a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatSmulMemOfFg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinitelyGeneratedNatMultiple
namespace GlobalTheory.FinitelyGeneratedNatMultiple
theorem _root_.solution {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W]
    [Module (NumberField.RingOfIntegers E) W]
    {M N : Submodule (NumberField.RingOfIntegers E) W}
    (hM : GlobalTheory.ThetaMove.Full M) (hN : Submodule.FG N) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ N, (m : NumberField.RingOfIntegers E) • x ∈ M := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have hM' : ∀ x : W, ∃ n : ℕ, 0 < n ∧ (n : NumberField.RingOfIntegers E) • x ∈ M := hM
  choose n hn0 hn using hM'
  refine ⟨∏ y ∈ s, n y, Finset.prod_pos fun y _ => hn0 y, fun x hx => ?_⟩
  have hle : Submodule.span (NumberField.RingOfIntegers E) (s : Set W) ≤
      M.comap (LinearMap.lsmul (NumberField.RingOfIntegers E) W
        ((∏ y ∈ s, n y : ℕ) : NumberField.RingOfIntegers E)) := by
    rw [Submodule.span_le]
    intro y hy
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_coe.mp hy)
    show ((∏ y ∈ s, n y : ℕ) : NumberField.RingOfIntegers E) • y ∈ M
    rw [hk, mul_comm, Nat.cast_mul, mul_smul]
    exact M.smul_mem _ (hn y)
  exact hle hx
end GlobalTheory.FinitelyGeneratedNatMultiple
