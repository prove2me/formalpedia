-- Prove2me | solution 1 for Formalism.L2.G.Model.cartanDomain_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:53:35.861059+00:00
-- url     : https://prove2.me/submissions/69f32a8b-8879-47ad-aa39-0f079e2ff279

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_e8.Thm_Formalism_GradedWeylDivisibility_dualWeylSat
import Theorems.hex_ed.hex_68.Thm_Formalism_GradedWeylDivisibility_nablaLTwMem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.flipOneThree.CartanDomain := by
  intro O Kf _ _ _ _ _ _ w hw m lam mu Λ hΛ hl hm F hF G hG hX
  obtain ⟨g, hg, rfl⟩ := hΛ
  obtain ⟨X, hX, hFG⟩ := hX
  have hinj : Function.Injective (algebraMap O Kf) := IsFractionRing.injective O Kf
  have hI := LatticeSystems.la_indep hinj
  have hlm : Antitone (lam + mu) := hl.add hm
  have eL := LatticeSystems.H0_eq_twisted_nabla hI m lam hl g hg
  have eM := LatticeSystems.H0_eq_twisted_nabla hI m mu hm g hg
  have eLM := LatticeSystems.H0_eq_twisted_nabla hI m (lam + mu) hlm g hg
  rw [eL] at hF
  rw [eM] at hG
  rw [eLM] at hX
  rw [eL, eM]
  have hc : algebraMap O Kf w ≠ 0 := by
    intro h0
    exact hw.ne_zero (hinj (by rw [h0, map_zero]))
  have hmap : ∀ f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O,
      (mapAlgHom (Algebra.ofId O Kf)).toLinearMap f = map (algebraMap O Kf) f := fun f => rfl
  have hF' := (nablaLTwMem O Kf m lam g hg F).1 hF
  have hG' := (nablaLTwMem O Kf m mu g hg G).1 hG
  have hX' := (nablaLTwMem O Kf m (lam + mu) g hg X).1 hX
  obtain ⟨f, hf, hfe⟩ := hF'
  obtain ⟨f', hf', hfe'⟩ := hG'
  obtain ⟨x, hx, hxe⟩ := hX'
  rw [hmap] at hfe hfe' hxe
  have hprod : f * f' = C w * x := by
    apply map_injective _ hinj
    rw [map_mul, hfe, hfe', ← smul_eq_C_mul, map_smul', hxe, smul_mul_smul_comm, ← map_mul, hFG,
      ← algebraMap_smul Kf w X, map_smul, smul_smul, smul_smul, Pi.add_apply, zpow_add₀ hg.ne_zero]
    congr 1
    ring
  have hprime : Prime (C w : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O) := (prime_C_iff _).2 hw.prime
  have key : ∀ (la : Fin (m + 1) → ℤ) (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
      (q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O),
      q ∈ dualWeyl O (m + 1) (m + 1) (fun t => (la t - la (Fin.last m)).toNat) →
      map (algebraMap O Kf) q = g.det ^ (la (Fin.last m)) • rowAct Kf g P → C w ∣ q →
      ∃ P' ∈ nablaLTw O Kf m la g, P = w • P' := by
    intro la P q hq hqe hdvd
    obtain ⟨q1, rfl⟩ := hdvd
    rw [← smul_eq_C_mul] at hq hqe
    have hq1 := dualWeylSat O _ _ _ w q1 hw.ne_zero hq
    refine ⟨(algebraMap O Kf w)⁻¹ • P, ?_, ?_⟩
    · rw [nablaLTwMem O Kf m la g hg]
      refine ⟨q1, hq1, ?_⟩
      rw [hmap, map_smul, smul_comm, ← hqe, map_smul', smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rw [← algebraMap_smul Kf w, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rcases hprime.dvd_or_dvd ⟨x, hprod⟩ with h | h
  · exact Or.inl (key lam F f hf hfe h)
  · exact Or.inr (key mu G f' hf' hfe' h)
end Formalism.L2.G.Model
