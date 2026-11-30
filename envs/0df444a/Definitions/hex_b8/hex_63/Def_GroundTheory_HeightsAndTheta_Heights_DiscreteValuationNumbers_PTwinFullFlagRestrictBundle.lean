-- Prove2me | Definitions.hex_b8.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:17.59828+00:00
-- url     : https://prove2.me/theorems/b863a5ee-bfd2-5ba5-bf44-df8c5d301cc8
-- title:
--   PTwin Full Flag Restrict Bundle
-- statement:
--   Definitions and structural lemmas for PTwin Full Flag Restrict Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictBundle.lean

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d2.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
import Theorems.hex_88.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_basis_5149b2cdfb22
import Theorems.hex_8a.hex_62.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_lat_b3b23e68835f
import Theorems.hex_7d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mseg_ne_zero_a629a2409ed5
import Theorems.hex_c7.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resLat_overlap_0ef49dfed13a
import Theorems.hex_07.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resLat_smul_mem_5bcb31ee3807
import Theorems.hex_2c.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_one_4b03c195606b
import Theorems.hex_18.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_sum_936b07e99add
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
theorem frame_zero {s : ∀ k, ι k} {b : Fin N → resFibre O x Q B}
    (hsp : Submodule.span (FractionRing (MRingOver (kap O) ι ⧸ Q)) (Set.range b) = ⊤) (e : resFibre O x Q B) :
    (∃ n : ℕ, (0 : FractionRing (MRingOver (kap O) ι ⧸ Q)) ^ n • e ∈ resLat O x Q B s) ↔
      ∃ a : Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q),
        (∀ q, ∃ n : ℕ, (0 : FractionRing (MRingOver (kap O) ι ⧸ Q)) ^ n * a q ∈
          chartRing (kap O) (mseg (genPt (kap O) Q)) s) ∧ e = ∑ q, a q • b q := by
  constructor
  · intro _
    have he : e ∈ Submodule.span (FractionRing (MRingOver (kap O) ι ⧸ Q)) (Set.range b) := hsp ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
    exact ⟨a, fun q => ⟨1, by simp⟩, ha.symm⟩
  · intro _
    exact ⟨1, by simp⟩
theorem cover_rs (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0)
    {k : ℕ} {f c : Fin k → Ω} (hf : ∀ l, f l ∈ chartRing O (mseg x) s) (hc : ∀ l, c l ∈ chartRing O (mseg x) s)
    (hsum : ∑ l, c l * f l = 1) : ∑ l, rs x Q (c l) * rs x Q (f l) = 1 ∧ ∃ l, rs x Q (f l) ≠ 0 := by
  have h : rs x Q (∑ l, c l * f l) = ∑ l, rs x Q (c l) * rs x Q (f l) := by
    rw [rs_sum hPQ _ _ fun l _ => mul_mem (chartRing_sub hPQ hs (hc l)).1 (chartRing_sub hPQ hs (hf l)).1]
    exact Finset.sum_congr rfl fun l _ =>
      rs_mul hPQ (chartRing_sub hPQ hs (hc l)).1 (chartRing_sub hPQ hs (hf l)).1
  rw [hsum, rs_one hPQ] at h
  refine ⟨h.symm, ?_⟩
  by_contra hne
  push_neg at hne
  simp [hne] at h
variable (B) in

def resBundle (hPQ : redIdeal O (mcIdeal O x) ≤ Q) :
    ChartBundle (kap O) (mseg (genPt (kap O) Q)) N (resFibre O x Q B) where
  lat := resLat O x Q B
  stable := fun s _ ha _ he => resLat_smul_mem hPQ s ha he
  frame := by
    intro s hs
    obtain ⟨k, f, c, hf, hc, hsum, hl⟩ := B.frame s (mseg_ne_zero hPQ hs)
    obtain ⟨hsum', l₀, hl₀⟩ := cover_rs hPQ hs hf hc hsum
    obtain ⟨b₀, hb₀, hsp₀, hlat₀⟩ := hl l₀
    have h₀ := frame_res_basis hPQ hs (hf l₀) hl₀ hlat₀ hb₀ hsp₀
    refine ⟨k, fun l => rs x Q (f l), fun l => rs x Q (c l), fun l => (chartRing_sub hPQ hs (hf l)).2,
      fun l => (chartRing_sub hPQ hs (hc l)).2, hsum', fun l => ?_⟩
    beta_reduce
    by_cases h0 : rs x Q (f l) = 0
    · refine ⟨_, h₀.1, h₀.2, fun e => ?_⟩
      rw [h0]
      exact frame_zero h₀.2 e
    · obtain ⟨b, hb, hsp, hlat⟩ := hl l
      have h := frame_res_basis hPQ hs (hf l) h0 hlat hb hsp
      exact ⟨_, h.1, h.2, frame_res_lat hPQ hs (hf l) h0 hlat⟩
  overlap := fun _ _ hs ht _ he => resLat_overlap hPQ hs ht he
def lowSet (j : Fin (N + 1)) : Set (Fin N) := {q | (q : ℕ) < j}
end FlagRestrict
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles


