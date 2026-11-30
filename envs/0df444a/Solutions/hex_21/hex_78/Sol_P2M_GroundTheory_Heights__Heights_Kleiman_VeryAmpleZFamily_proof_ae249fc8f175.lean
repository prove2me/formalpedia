-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:08:34.90991+00:00
-- url     : https://prove2.me/submissions/86945fad-cf89-4f54-92bb-327b2d1437a0

import Mathlib
import Definitions.hex_45.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZFamilySt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Theorems.hex_34.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_smul_mem_twist_pow_5ff4c39bbc0c
import Theorems.hex_af.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_mem_sub_of_mem_secs_be506333ccd2
import Theorems.hex_33.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_prod_pow_mem_3b44bad7dd98
import Theorems.hex_e5.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_mem_secsOnZChart_911075d7a669
import Theorems.hex_81.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_exists_mul_xProd_pow_mem_fd9a69082dcf
import Theorems.hex_f2.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6
import Theorems.hex_fd.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_chartRatio_mem_da6fc1cf715f
import Theorems.hex_ca.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_chartRatio_mul_chartRatio_21e198efb704
import Theorems.hex_e7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_xProd_ne_zero_5c3b01ddff8c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  {r : ℕ} {h : Fin (r + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
theorem _root_.solution : VeryAmpleZFamily.Statement := by
  intro S _ Ω _ _ N x E _ _ _ _ F H r h hv
  have hh : ∀ I l, h l ∈ H.toSubSystem.sub I := fun I l => mem_sub_of_mem_secs (hv.mem_secs l) I
  have mem : ∀ (J : Chart h) (e : E), e ∈ secsOnZ F.toSubSystem H.toSubSystem h J ↔
      ∀ I, ∃ n : ℕ, xProd J ^ n • e ∈
        (F.toSubSystem.twist (H.toSubSystem.pow (J.1.card * n))).sub I := by
    intro J e
    rw [secsOnZ, Submodule.mem_iInf]
    exact forall_congr' fun I => mem_secsOnZChart F.toSubSystem H.toSubSystem I (hh I) J e
  have smul : ∀ (J : Chart h) (a : chartRing S h J) (e : E),
      e ∈ secsOnZ F.toSubSystem H.toSubSystem h J → (a : Ω) • e ∈ secsOnZ F.toSubSystem H.toSubSystem h J := by
    intro J a e he
    rw [mem] at he ⊢
    intro I
    obtain ⟨n, hn⟩ := he I
    obtain ⟨k, hk⟩ := exists_mul_xProd_pow_mem H.toSubSystem I (hh I) J a.2
    refine ⟨n + k, ?_⟩
    have e1 : xProd J ^ (n + k) • (a : Ω) • e = ((a : Ω) * xProd J ^ k) • (xProd J ^ n • e) := by
      rw [smul_smul, smul_smul]; ring_nf
    rw [e1, Nat.mul_add]
    exact smul_mem_twist_pow F.toSubSystem H.toSubSystem I hn hk
  have mono : ∀ J J' : Chart h, J.1 ⊆ J'.1 → ∀ e, e ∈ secsOnZ F.toSubSystem H.toSubSystem h J →
      e ∈ secsOnZ F.toSubSystem H.toSubSystem h J' := by
    intro J J' hJ e he
    rw [secsOnZ, Submodule.mem_iInf] at he ⊢
    exact fun I => secsOnZChart_mono F.toSubSystem H.toSubSystem I (hh I) hJ (he I)
  let sub : ∀ J : Chart h, Submodule (chartRing S h J) E := fun J =>
    { carrier := secsOnZ F.toSubSystem H.toSubSystem h J
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a e he => smul J a e he }
  refine ⟨{ sub := sub, mono := fun J J' hJ e he => mono J J' hJ e he, mem_iff := ?_ }, fun J => ?_⟩
  · intro J J' hJ y
    constructor
    · intro hy
      change y ∈ secsOnZ F.toSubSystem H.toSubSystem h J' at hy
      rw [mem] at hy
      choose n hn using hy
      obtain ⟨M, hM⟩ := Finite.bddAbove_range n
      have hM' : ∀ I, n I ≤ M := fun I => hM ⟨I, rfl⟩
      refine ⟨⟨AmpleAffineGen.chartRatio J J' ^ M, pow_mem (AmpleAffineGen.chartRatio_mem J J') M⟩, ?_, ?_⟩
      · refine IsUnit.of_mul_eq_one
          ⟨AmpleAffineGen.chartRatio J' J ^ M, pow_mem (AmpleAffineGen.chartRatio_mem J' J) M⟩
          (Subtype.ext ?_)
        change AmpleAffineGen.chartRatio J J' ^ M * AmpleAffineGen.chartRatio J' J ^ M = 1
        rw [← mul_pow, AmpleAffineGen.chartRatio_mul_chartRatio, one_pow]
      · change AmpleAffineGen.chartRatio J J' ^ M • y ∈ secsOnZ F.toSubSystem H.toSubSystem h J
        rw [mem]
        intro I
        refine ⟨J'.1.card * M, ?_⟩
        have hJpos : 0 < J.1.card := Finset.card_pos.mpr J.2.1
        have hnK : n I ≤ J.1.card * M := (hM' I).trans (Nat.le_mul_of_pos_left M hJpos)
        have e1 : xProd J ^ (J'.1.card * M) • (AmpleAffineGen.chartRatio J J' ^ M • y) =
            xProd J' ^ (J.1.card * M - n I) • (xProd J' ^ n I • y) := by
          rw [smul_smul, smul_smul, ← pow_add, Nat.sub_add_cancel hnK, AmpleAffineGen.chartRatio, div_pow,
            ← pow_mul, ← pow_mul, ← mul_div_assoc,
            mul_div_cancel_left₀ _ (pow_ne_zero _ (AmpleAffineGen.xProd_ne_zero J))]
        rw [e1]
        have := smul_mem_twist_pow F.toSubSystem H.toSubSystem I (hn I)
          (prod_pow_mem H.toSubSystem I (hh I) J'.1 (J.1.card * M - n I))
        have e2 : J'.1.card * n I + J'.1.card * (J.1.card * M - n I) = J.1.card * (J'.1.card * M) := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' hnK]; ring
        rw [e2] at this
        exact this
    · rintro ⟨a, ha, hay⟩
      change y ∈ secsOnZ F.toSubSystem H.toSubSystem h J'
      have h1 : (a : Ω) • y ∈ secsOnZ F.toSubSystem H.toSubSystem h J' := mono J J' hJ _ hay
      obtain ⟨u, hu⟩ := ha
      have h2 := smul J' (↑u⁻¹) _ h1
      have hinv : ((↑u⁻¹ : chartRing S h J') : Ω) * (a : Ω) = 1 := by
        have := congrArg Subtype.val u.inv_mul
        rw [hu] at this
        exact this
      rwa [smul_smul, hinv, one_smul] at h2
  · ext e
    exact Iff.rfl
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
