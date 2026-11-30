-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freePiece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:15:54.6796+00:00
-- url     : https://prove2.me/submissions/b5df8fe9-525b-48b2-99b8-44f6fe7db312

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Theorems.hex_fe.hex_71.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeAlg
import Theorems.hex_b9.hex_36.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_htpoly
import Theorems.hex_ce.hex_1c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_rVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatFreePiece := by
  intro ℓ _ w m hm h2 hw U i A P H0A cup ⟨hS, ⟨hI1, hI2⟩, hT4, ⟨_, hT3⟩, htf, hHT⟩ hlog y
  have hkill : aeval P.gm ((X - 1) * Rpoly ℓ w U i) = 0 := by
    obtain ⟨q, hq⟩ := (htpoly ℓ w U i).1
    rw [hq, map_mul, hHT, zero_mul]
  obtain ⟨hne, hval⟩ := rVal ℓ w m hm h2 hw U i
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[ℓ]ˣ, (Rpoly ℓ w U i).eval 1 = (c : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i) := by
    have h := PadicInt.unitCoeff_spec hne
    rw [hval] at h
    exact ⟨_, h⟩
  obtain ⟨a, x, hax⟩ := (hI1 ((ℓ : ℤ_[ℓ]) • P.lam y)).1 (by rw [map_smul]; exact hT4 _)
  obtain ⟨hfix, y', hy'⟩ := freeAlg ℓ w U i P.Wm P.gm hkill a
  generalize aeval P.gm (Rpoly ℓ w U i) a = a0 at hfix hy'
  have h1 : P.infm a0 = ((Rpoly ℓ w U i).eval 1) • P.infm a := by
    have h := (hI2 (a0 - ((Rpoly ℓ w U i).eval 1) • a) 0).2
      ⟨⟨y', hy'⟩, 0, by rw [map_zero, sub_zero]⟩
    rw [map_zero, add_zero, map_sub, map_smul] at h
    exact sub_eq_zero.1 h
  have hfix' : P.gm (((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a0) = ((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a0 := by
    rw [map_smul, hfix]
  obtain ⟨z, hz⟩ := hlog _ hfix'
  have h3 : ((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i)) • P.infm a = P.infm (((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a0) := by
    rw [map_smul, h1, hc, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨x'', hx''⟩ := hT3 x
  have h4 : (ℓ : ℤ_[ℓ]) • P.infX x = 0 := by
    have h := (hI2 0 ((ℓ : ℤ_[ℓ]) • x)).2 ⟨⟨0, by rw [map_zero, sub_zero]⟩, x'', hx''⟩
    rw [map_zero, zero_add, map_smul] at h
    exact h
  refine ⟨z, 1, ?_⟩
  have h5 : ((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i + m + 2)) • y
      = cup z + ((ℓ : ℤ_[ℓ]) ^ m) • (((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i)) • P.io (P.infX x)) := by
    calc ((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i + m + 2)) • y
        = ((ℓ : ℤ_[ℓ]) ^ m) • (((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i)) • P.io ((ℓ : ℤ_[ℓ]) • P.lam y)) := by
          rw [map_smul, hS, smul_smul, smul_smul, smul_smul]
          congr 1
          ring
      _ = ((ℓ : ℤ_[ℓ]) ^ m) • (P.io (((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i)) • P.infm a) + ((ℓ : ℤ_[ℓ]) ^ (rI ℓ m U i)) • P.io (P.infX x)) := by
          rw [hax, map_add, smul_add, map_smul]
      _ = _ := by rw [h3, smul_add, hz]
  rw [h5, add_sub_cancel_left, pow_one, smul_comm, smul_comm (ℓ : ℤ_[ℓ]), ← map_smul, h4, map_zero, smul_zero,
    smul_zero]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
