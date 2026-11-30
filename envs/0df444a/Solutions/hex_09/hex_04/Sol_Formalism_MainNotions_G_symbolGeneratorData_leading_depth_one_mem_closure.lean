-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.leading_depth_one_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:24.755081+00:00
-- url     : https://prove2.me/submissions/74fe5342-7728-4925-aaa5-d4765d8d93c0

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d2.hex_3f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_of_isKey
import Theorems.hex_d1.hex_f3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_statement_holds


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (v : TV n' (r + K)) (hN : IsNormal r v) (hs : v.1 ∈ X.Fr.TT) :
    C (algebraMap O (KK O) X.S.w) * MvPolynomial.X v * X.Ds v.1 ∈
      AddSubmonoid.closure (bc_agen X.S.w X.Fr X.Q X.g 1 0) := by
  obtain ⟨s, b⟩ := v
  obtain ⟨n, ka, ka0, H, hc, heq⟩ := segment_statement_holds D p n' r (r + K) O X.S X.hO X.hH X.Fr X.L₁ X.N₁ X.hV X.Q X.hT X.g X.hg
    s hs b hN
  have hwne : algebraMap O (KK O) X.S.w ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).2 X.S.w_irr.ne_zero
  have hw1 : (C (algebraMap O (KK O) X.S.w) : PP) * C (wInv X.S.w) = 1 := by
    rw [← C_mul, wInv, mul_inv_cancel₀ hwne, C_1]
  have hsum : C (algebraMap O (KK O) X.S.w) * MvPolynomial.X (s, b) * X.Ds s =
      ∑ i, ka0 i * MvPolynomial.map (algebraMap O (KK O)) (H i) := by
    have e1 : C (algebraMap O (KK O) X.S.w) * MvPolynomial.X (s, b) * X.Ds s =
        C (algebraMap O (KK O) X.S.w) * (MvPolynomial.X (s, b) * X.Ds s) := by ring
    rw [e1]
    unfold Ctx.Ds Ctx.sb
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (MvPolynomial.map (algebraMap O (KK O)) (H i) * ka0 i) * hw1
  show C (algebraMap O (KK O) X.S.w) * MvPolynomial.X (s, b) * X.Ds s ∈ _
  rw [hsum]
  refine sum_mem fun i _ => AddSubmonoid.subset_closure ⟨ka0 i, _,
    isKeyProduct_of_isKey X.S.w X.Fr X.Q X.g (hc i).1 (hc i).2.2.1 (hc i).2.2.2.1,
    ⟨H i, fun v hv => ?_, (hc i).2.2.2.2, rfl⟩, rfl⟩
  have h1 := (hc i).2.1 v hv
  unfold IsNormal
  rw [if_pos h1.1]
  have := h1.2
  omega
end Formalism.MainNotions.G.symbolGeneratorData
