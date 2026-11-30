-- Prove2me | solution 1 for UpperTheory.V.Fr.alg_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:00:04.07734+00:00
-- url     : https://prove2.me/submissions/e7333c9f-3672-4ae4-a1d1-2ec2d49d3168

import Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasicOpenEqZeroOfMemIInfPowSmul
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgClosed
import Theorems.hex_e3.hex_f4.Thm_GlobalTheory_exists_le_maximalIdeal_pow_of_iInf_eq_bot
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] {D : Type} [CommRing D] [Algebra C D] (𝔪 : Ideal D), IsVertexRing C 𝔪 → ∀ c : ℕ → C, (∀ N, algebraMap C D (c (N + 1) - c N) ∈ 𝔪 ^ (N + 1)) → ∃ x : C, ∀ N, algebraMap C D (x - c N) ∈ 𝔪 ^ (N + 1) := by
  intro C _ _ _ _ D _ _ 𝔪 h c hc
  let J : ℕ → Ideal C := fun n => (𝔪 ^ n).comap (algebraMap C D)
  have hJ : Antitone J := fun _ _ hab => Ideal.comap_mono (Ideal.pow_le_pow_right hab)
  have h0 : ⨅ n, J n = ⊥ := by
    simp only [J]
    rw [← Ideal.comap_iInf, h.sep, ← RingHom.ker_eq_comap_bot, ← RingHom.injective_iff_ker_eq_bot]
    exact h.inj
  choose s hs using GlobalTheory.exists_le_maximalIdeal_pow_of_iInf_eq_bot J hJ h0
  have hd : ∀ N d, c (N + d) - c N ∈ J (N + 1) := fun N d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : c (N + d + 1) - c (N + d) ∈ J (N + 1) := hJ (show N + 1 ≤ N + d + 1 by omega) (hc (N + d))
      have := (J (N + 1)).add_mem h1 ih
      rwa [sub_add_sub_cancel] at this
  have hle : ∀ {a b}, a ≤ b → c b - c a ∈ J (a + 1) := fun {a b} hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hd a d
  let t : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), s i
  have ht : ∀ k, s k ≤ t k := fun k => by
    simp only [t, Finset.sum_range_succ]
    omega
  have ht' : ∀ k, k ≤ t k := fun k => Nat.le_add_right _ _
  have htm : Monotone t := fun a b hab =>
    Nat.add_le_add hab (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal C) (fun k => c (t k)) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    exact hs m (hJ (by have := ht m; omega) (hle (htm hmn)))
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hL
  refine ⟨L, fun N => ?_⟩
  have h1 : c (t (N + 1)) - L ∈ J (N + 1) := by
    have := hL (N + 1)
    rw [← h.comap] at this
    exact Ideal.le_comap_pow _ (N + 1) this
  have h2 : c (t (N + 1)) - c N ∈ J (N + 1) := hle (by have := ht' (N + 1); omega)
  have h3 := (J (N + 1)).sub_mem h2 h1
  rwa [sub_sub_sub_cancel_left] at h3
end UpperTheory.V.Fr
