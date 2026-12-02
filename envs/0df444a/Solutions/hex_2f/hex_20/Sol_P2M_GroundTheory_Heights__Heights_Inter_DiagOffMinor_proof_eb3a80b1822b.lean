-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOffMinor_proof_eb3a80b1822b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:14.482765+00:00
-- url     : https://prove2.me/submissions/9c2b3223-5866-4ff1-b01f-f6173c26b1d2

import Mathlib
import Definitions.hex_0b.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagOffPair
import Definitions.hex_fc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagForms
import Definitions.hex_82.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOffMinor
import Theorems.hex_3f.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffMinor_diag_le_of_prop_35f1667a3ed2
import Theorems.hex_d8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffMinor_frame_rel_a432b4a776a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalOffMinor
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOffMinor
theorem _root_.solution : DiagOffMinor.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hsec _ hdet _ a _ W hWp hrel hW i l k k' hfr hQ
  obtain ⟨hXi, -, N, F, hF, hFv, hFW⟩ := hfr
  classical
  have hi : x i ≠ 0 := by
    intro h0
    apply hXi
    apply hW
    rw [T.wwIdeal, RingHom.mem_ker]
    simp [T.multiConeMap, T.wwCoord, h0]
  have hrel' : ∀ p : κ, ∃ u α β : MRing (T.wwIdx ι ν κ), u ∉ W ∧
      u * X ⟨.line0, p⟩ - α * X ⟨.line0, k⟩ - β * X ⟨.line0, k'⟩ ∈ W ∧
      u * X ⟨.line1, p⟩ - α * X ⟨.line1, k⟩ - β * X ⟨.line1, k'⟩ ∈ W := fun p => by
    obtain ⟨n, α, β, h0, h1⟩ := frame_rel x δ e φ B hsec hdet (a 0) (a 1) i hi l k k' N F hF hFv p
    refine ⟨X ⟨T.WBlk.base, i⟩ ^ n * F, α, β, ?_, ?_, ?_⟩
    · intro h
      rcases hWp.mem_or_mem h with h' | h'
      · have hXn : ∀ m : ℕ, (X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ m ∉ W := by
          intro m
          induction m with
          | zero => rw [pow_zero]; exact (Ideal.ne_top_iff_one W).1 hWp.ne_top
          | succ m ihm => rw [pow_succ]; exact fun hm => (hWp.mem_or_mem hm).elim ihm hXi
        exact hXn n h'
      · exact hFW h'
    · exact hW h0
    · exact hW h1
  have hQ' : (X ⟨.line0, k⟩ * X ⟨.line1, k'⟩ - X ⟨.line0, k'⟩ * X ⟨.line1, k⟩ : MRing (T.wwIdx ι ν κ)) ∈ W := hQ
  obtain ⟨p, hp⟩ := hrel T.WBlk.line0
  by_cases hk : (X ⟨.line0, k⟩ : MRing (T.wwIdx ι ν κ)) ∈ W
  · have hk' : (X ⟨.line0, k'⟩ : MRing (T.wwIdx ι ν κ)) ∉ W := by
      intro hk'
      obtain ⟨u, α, β, hu, h0, -⟩ := hrel' p
      have h := add_mem (add_mem h0 (W.mul_mem_left α hk)) (W.mul_mem_left β hk')
      rw [show u * X ⟨.line0, p⟩ - α * X ⟨.line0, k⟩ - β * X ⟨.line0, k'⟩ + α * X ⟨.line0, k⟩ +
        β * X ⟨.line0, k'⟩ = u * (X ⟨.line0, p⟩ : MRing (T.wwIdx ι ν κ)) by ring] at h
      exact (hWp.mem_or_mem h).elim hu hp
    have := hWp
    refine diag_le_of_prop x δ e φ (a 0) (a 1) W hW k' hk' fun q => ?_
    obtain ⟨u, α, β, hu, h0, h1⟩ := hrel' q
    refine (hWp.mem_or_mem ?_).resolve_left hu
    rw [show u * (X ⟨.line0, k'⟩ * X ⟨.line1, q⟩ - X ⟨.line1, k'⟩ * X ⟨.line0, q⟩) =
      X ⟨.line0, k'⟩ * (u * X ⟨.line1, q⟩ - α * X ⟨.line1, k⟩ - β * X ⟨.line1, k'⟩) -
        X ⟨.line1, k'⟩ * (u * X ⟨.line0, q⟩ - α * X ⟨.line0, k⟩ - β * X ⟨.line0, k'⟩) -
        α * (X ⟨.line0, k⟩ * X ⟨.line1, k'⟩ - X ⟨.line0, k'⟩ * X ⟨.line1, k⟩) by ring]
    exact sub_mem (sub_mem (W.mul_mem_left _ h1) (W.mul_mem_left _ h0)) (W.mul_mem_left _ hQ')
  · have := hWp
    refine diag_le_of_prop x δ e φ (a 0) (a 1) W hW k hk fun q => ?_
    obtain ⟨u, α, β, hu, h0, h1⟩ := hrel' q
    refine (hWp.mem_or_mem ?_).resolve_left hu
    rw [show u * (X ⟨.line0, k⟩ * X ⟨.line1, q⟩ - X ⟨.line1, k⟩ * X ⟨.line0, q⟩) =
      X ⟨.line0, k⟩ * (u * X ⟨.line1, q⟩ - α * X ⟨.line1, k⟩ - β * X ⟨.line1, k'⟩) -
        X ⟨.line1, k⟩ * (u * X ⟨.line0, q⟩ - α * X ⟨.line0, k⟩ - β * X ⟨.line0, k'⟩) +
        β * (X ⟨.line0, k⟩ * X ⟨.line1, k'⟩ - X ⟨.line0, k'⟩ * X ⟨.line1, k⟩) by ring]
    exact add_mem (sub_mem (W.mul_mem_left _ h1) (W.mul_mem_left _ h0)) (W.mul_mem_left _ hQ')
end DiagOffMinor
end GroundTheory.Heights₂.Heights.Inter
