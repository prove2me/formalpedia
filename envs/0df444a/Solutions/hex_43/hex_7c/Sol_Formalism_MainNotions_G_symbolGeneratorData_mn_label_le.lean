-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.mn_label_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:18.101305+00:00
-- url     : https://prove2.me/submissions/8c0cf88d-4bed-45fd-9598-3bd1f78a378f

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_da.hex_6a.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_cover
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_4e.hex_a9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_natCast_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (mon : Fin n' × Fin (r + K) →₀ ℕ) (hmon : IsLabel p X.Fr mon) (s : Fin n') (hs : s ∈ X.Fr.TT)
    (c : Fin (r + K)) : mon (s, c) ≤ X.Q := by
  have hr : 1 ≤ r := by have := X.hH.2.1; omega
  obtain ⟨j, hx, hW⟩ := mn_cover X.Fr X.L₁ X.N₁ X.hV hr (s.val : ℤ) (by rw [posOf_natCast_self]; exact hs)
  have h1 := hmon j (s.val : ℤ) hx hW c
  rw [posOf_natCast_self] at h1
  have h2 : X.Fr.dist j (s.val : ℤ) ≤ X.G' := by
    unfold Frames.letters at hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    have h3 := X.hG j
    unfold zF at h3
    unfold Frames.dist
    omega
  have h4 : p ^ X.Fr.dist j (s.val : ℤ) ≤ p ^ X.G' := Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2
  unfold Ctx.Q
  omega
end Formalism.MainNotions.G.symbolGeneratorData
