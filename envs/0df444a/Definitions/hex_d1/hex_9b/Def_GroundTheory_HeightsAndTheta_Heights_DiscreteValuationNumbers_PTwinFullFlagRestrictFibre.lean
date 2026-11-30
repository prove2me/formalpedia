-- Prove2me | Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:27.027973+00:00
-- url     : https://prove2.me/theorems/d19bde9f-17bf-5375-b1df-a57f635cc68c
-- title:
--   PTwin Full Flag Restrict Fibre
-- statement:
--   Definitions and structural lemmas for PTwin Full Flag Restrict Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictFibre.lean

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d2.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
import Theorems.hex_a1.hex_22.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_inv_mem_of_rs_ne_zero_5a3a4857fc33
import Theorems.hex_36.hex_27.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_ne_zero_of_rs_ne_zero_51d60ec994b7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
namespace FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
theorem isLocFrac_one : IsLocFrac O Q (1 : MRingOver O ι) 1 := by
  simpa using isLocFrac_C (Q := Q) (1 : O)
theorem smul_mem_stalk (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {a : Ω} (ha : a ∈ locAlg x Q) {m : V}
    (hm : m ∈ stalk O x Q B) : a • m ∈ stalk O x Q B := by
  induction hm using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨F, G, hFG, s, hs, e, he, rfl⟩ := hv
    have h2 : a * (aeval x F / aeval x G) ∈ locAlg x Q := mul_mem ha (mem_locAlg hPQ hFG)
    obtain ⟨F', G', h', _, he'⟩ := mem_locAlg_iff.1 h2
    refine AddSubgroup.subset_closure ⟨F', G', h', s, hs, e, he, ?_⟩
    rw [smul_smul, he']
  | zero => rw [smul_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
  | neg u _ hu => rw [smul_neg]; exact neg_mem hu
theorem lat_le_stalk {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {e : V} (he : e ∈ B.lat s) :
    e ∈ stalk O x Q B :=
  AddSubgroup.subset_closure ⟨1, 1, isLocFrac_one, s, hs, e, he, by simp⟩
section Frame
variable (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f : Ω}
  (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) {b : Fin N → V}
  (hlat : ∀ e, (∃ n : ℕ, f ^ n • e ∈ B.lat s) ↔ ∃ a : Fin N → Ω,
    (∀ q, ∃ n : ℕ, f ^ n * a q ∈ chartRing O (mseg x) s) ∧ e = ∑ q, a q • b q)
include hPQ hs hf hf0 in
theorem inv_mem_locAlg : f⁻¹ ∈ locAlg x Q :=
  (inv_mem_of_rs_ne_zero hPQ (chartRing_sub hPQ hs hf).1 hf0).1
include hlat in
theorem frame_pow_mem (q : Fin N) : ∃ n : ℕ, f ^ n • b q ∈ B.lat s := by
  refine (hlat (b q)).2 ⟨Pi.single q 1, fun q' => ⟨0, ?_⟩, ?_⟩
  · rw [pow_zero, one_mul, Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · simp [Pi.single_apply]
include hPQ hs hf hf0 hlat in

theorem frame_mem_stalk (q : Fin N) : b q ∈ stalk O x Q B := by
  obtain ⟨n, hn⟩ := frame_pow_mem hlat q
  have hf' : f ≠ 0 := ne_zero_of_rs_ne_zero hPQ hf0
  have e : b q = f⁻¹ ^ n • (f ^ n • b q) := by
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hf', one_pow, one_smul]
  rw [e]
  exact smul_mem_stalk hPQ (pow_mem (inv_mem_locAlg hPQ hs hf hf0) n) (lat_le_stalk hs hn)
end Frame
end FlagRestrict
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles


