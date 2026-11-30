-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.exists_g_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:14:00.825959+00:00
-- url     : https://prove2.me/submissions/f23687ee-2256-4f43-958a-8eedd4ba1519

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Theorems.hex_7b.hex_dd.Thm_DiscreteGroups_sglob_Stick_exists_pow_eq_one_add
import Theorems.hex_f6.hex_3d.Thm_DiscreteGroups_sglob_Stick_GSDatum_sum_inv_val_add_one_mem
import Theorems.hex_ab.hex_b0.Thm_DiscreteGroups_sglob_Stick_psi_apply
import Theorems.hex_cb.hex_7e.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___pow_ne_one_820a0b40ca5f
import Theorems.hex_fa.hex_f0.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution (h : 1 < p ^ f - 1) :
    ∃ y ∈ Q.asIdeal, D.g 1 = (D.ζ - 1) * (-1 + y) := by
  choose r hr using fun x : k => exists_pow_eq_one_add D.ζ (Algebra.trace (ZMod p) k x).val
  have hne : D.ω⁻¹ ≠ 1 := by
    intro h1
    apply D.ω_pow_ne_one one_pos h
    rw [pow_one]
    exact inv_eq_one.mp h1
  have hs : ∑ x : k, (D.ω⁻¹) x = 0 := MulChar.sum_eq_zero_of_ne_one hne
  refine ⟨((∑ x : k, (D.ω⁻¹) x * ((Algebra.trace (ZMod p) k x).val : A)) + 1) +
    (D.ζ - 1) * ∑ x : k, (D.ω⁻¹) x * r x, ?_, ?_⟩
  · exact Q.asIdeal.add_mem D.sum_inv_val_add_one_mem
      (Q.asIdeal.mul_mem_right _ D.ζ_sub_one_mem)
  · have hg : D.g 1 = ∑ x : k, ((D.ω⁻¹) x +
        (D.ζ - 1) * ((D.ω⁻¹) x * ((Algebra.trace (ZMod p) k x).val : A)) +
        (D.ζ - 1) * ((D.ζ - 1) * ((D.ω⁻¹) x * r x))) := by
      unfold GSDatum.g gaussSum
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_one]
      change _ * psi p k D.ζ D.prim.pow_eq_one x = _
      rw [psi_apply, hr x]
      ring
    rw [hg, Finset.sum_add_distrib, Finset.sum_add_distrib, hs, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
end DiscreteGroups.sglob.Stick.GSDatum
