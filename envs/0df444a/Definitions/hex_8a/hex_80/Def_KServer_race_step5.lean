-- Prove2me | Definitions.hex_8a.hex_80.Def_KServer_race_step5
-- name    : KServer_race_step5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-01T22:34:22.874372+00:00
-- url     : https://prove2.me/theorems/8a809493-f555-46e7-b9a0-d9e4326ee52a
-- title:
--   BCR level step on the sturdy race total
-- statement:
--   The BCR level step assembled on the theta gluing with the sturdy race total: the produced level-(w+1) system has expected total 3T + G/2 minus the two sides' depth-kappa L1 drawdowns and explicit lower-order losses (kappa*epsilon/2 and 2c_B), with no variance loss. The variance conjunct is carried loosely via the block-independence bound for downstream Chebyshev use, and the exact chunk count is recorded.
-- source:
--   Bansal-Cohen-Ravi style randomized k-server lower bound

import Mathlib
import Definitions.hex_d7.hex_a2.Def_KServer_evader
import Definitions.hex_d4.hex_05.Def_KServer_evader_bail
import Definitions.hex_37.hex_01.Def_KServer_chunk_system_b
import Definitions.hex_38.hex_b7.Def_KServer_chunk_cond
import Definitions.hex_a4.hex_84.Def_KServer_chunk_stopping
import Definitions.hex_d7.hex_94.Def_KServer_bail_append
import Definitions.hex_8f.hex_29.Def_KServer_shadow
import Definitions.hex_79.hex_72.Def_KServer_park_shadow
import Definitions.hex_5c.hex_88.Def_KServer_shadow2
import Definitions.hex_57.hex_84.Def_KServer_race_sched
import Definitions.hex_ca.hex_a8.Def_KServer_race_coin
import Definitions.hex_25.hex_d4.Def_KServer_race_core
import Definitions.hex_c9.hex_34.Def_KServer_race_hist
import Definitions.hex_63.hex_5e.Def_KServer_absorb
import Definitions.hex_b6.hex_b4.Def_KServer_race_opt
import Definitions.hex_93.hex_c7.Def_KServer_race_cost1
import Definitions.hex_47.hex_b5.Def_KServer_race_cost2
import Definitions.hex_68.hex_60.Def_KServer_race_assemble
import Definitions.hex_e8.hex_2c.Def_KServer_race_fix
import Definitions.hex_9f.hex_13.Def_KServer_race_fix2
import Definitions.hex_c0.hex_9f.Def_KServer_race_var3
import Definitions.hex_51.hex_f7.Def_KServer_sturdy
import Definitions.hex_7f.hex_9d.Def_KServer_race_sel
import Definitions.hex_d7.hex_51.Def_KServer_race_total
import Definitions.hex_29.hex_72.Def_KServer_race_exp
import Definitions.hex_83.hex_1f.Def_KServer_glue2
import Definitions.hex_5c.hex_7f.Def_KServer_theta_dists
import Definitions.hex_31.hex_8a.Def_KServer_fold
import Definitions.hex_cf.hex_b2.Def_KServer_race_geo

set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3200000

namespace KServer

namespace Race

open ThetaChain

/-- **The BCR level step, sturdy form**: the produced system's total is
`3T + G/2` minus the sides' depth-κ L¹ drawdowns and explicit
lower-order losses — no variance loss.  The variance conjunct is carried
loosely (via the block-independence bound) for downstream Chebyshev use.
Exact chunk count is recorded. -/
theorem race_step5 {X : Type*} [MetricSpace X] {s t : X} (hst : s ≠ t)
    {cB T pe : ℝ} {mL : ℕ}
    (A BL BR CC : ChunkSystemB X s t 0 cB T pe mL)
    (κ : ℕ) (ε : ℝ) (hε : 0 < ε) (hκL : κ ≤ BL.m) (hκR : κ ≤ BR.m)
    (hcB : 0 ≤ cB) (hpe0 : 0 ≤ pe) {p' : ℝ} (hpe : pe ≤ p')
    (hpeD : dist s t + pe ≤ 2 * dist s t)
    (htaut : ∀ x : X, dist s x + dist x t = dist s t)
    (hmean : ∑ l : BL.Ω, BL.P l * ∑ i, BL.size l i
      = ∑ r : BR.Ω, BR.P r * ∑ i, BR.size r i)
    {DL DR : ℝ}
    (hL1 : ∑ l : BL.Ω, BL.P l
      * max (BL.expTotal - BL.condExp BL.totalSize κ l) 0 ≤ DL)
    (hR1 : ∑ r : BR.Ω, BR.P r
      * max (BR.expTotal - BR.condExp BR.totalSize κ r) 0 ≤ DR)
    (h0A : ∀ a b : A.Ω, A.hist 0 a = A.hist 0 b)
    (h0L : ∀ a b : BL.Ω, BL.hist 0 a = BL.hist 0 b)
    (h0R : ∀ a b : BR.Ω, BR.hist 0 a = BR.hist 0 b)
    (hchA : ∀ (ωa : A.Ω) (i : Fin A.m), A.chunk ωa i ≠ [])
    (hchL : ∀ (ωl : BL.Ω) (i : Fin BL.m), BL.chunk ωl i ≠ [])
    (hchR : ∀ (ωr : BR.Ω) (i : Fin BR.m), BR.chunk ωr i ≠ [])
    (hchC : ∀ (ωc : CC.Ω) (i : Fin CC.m), CC.chunk ωc i ≠ [])
    {V G : ℝ} (hV0 : 0 ≤ V)
    (hVarA : ∑ a : A.Ω, A.P a * ((∑ i, A.size a i)
        - ∑ a' : A.Ω, A.P a' * ∑ i, A.size a' i) ^ 2 ≤ V)
    (hVarL : ∑ l : BL.Ω, BL.P l * ((∑ i, BL.size l i)
        - ∑ l' : BL.Ω, BL.P l' * ∑ i, BL.size l' i) ^ 2 ≤ V)
    (hVarR : ∑ r : BR.Ω, BR.P r * ((∑ i, BR.size r i)
        - ∑ r' : BR.Ω, BR.P r' * ∑ i, BR.size r' i) ^ 2 ≤ V)
    (hVarC : ∑ cc : CC.Ω, CC.P cc * ((∑ i, CC.size cc i)
        - ∑ cc' : CC.Ω, CC.P cc' * ∑ i, CC.size cc' i) ^ 2 ≤ V)
    (hG : G ≤ ∑ ω : RΩ A BL BR CC κ, RP A BL BR CC κ ε ω
        * |sumL A BL BR CC κ ω - sumR A BL BR CC κ ω|)
    {mLo' : ℕ} (hmLo : mLo' ≤ mrace A BL BR CC κ) :
    letI := stepMetric s t hst
    ∃ C' : ChunkSystemB (Step s t hst) (stepS s t hst) (stepT s t hst)
        0 cB (3 * T + G / 2 - DL - DR - (κ : ℝ) * ε / 2
          - 2 * cB) p' mLo',
      C'.m = mrace A BL BR CC κ ∧
      (∀ ω₁ ω₂ : C'.Ω, C'.hist 0 ω₁ = C'.hist 0 ω₂) ∧
      (∑ ω, C'.P ω * ((∑ i, C'.size ω i)
          - ∑ ω', C'.P ω' * (∑ i, C'.size ω' i)) ^ 2
        ≤ V + (2 * V + 2 * (((κ : ℝ) + 1) * cB) * Real.sqrt (2 * V)
            + (((κ : ℝ) + 1) * cB) ^ 2)
          + (2 * V + 2 * cB ^ 2)) ∧
      (∀ (ω : C'.Ω) (i : Fin C'.m), C'.chunk ω i ≠ []) := by
  letI := chain3Metric X s t hst
  letI := stepMetric s t hst
  refine race_system3 A BL BR CC (GA' s t hst) (GL' s t hst)
    (GR' s t hst) (GTL' s t hst) (GTR' s t hst) (stepT s t hst) κ ε
    hε hκL hκR
    (stepRet0 s t hst) (stepRet1 s t hst) (stepRet1 s t hst)
    (stepRet2 s t hst) (stepRet2 s t hst)
    (gL0 s t hst) (gR0 s t hst) (gL1 s t hst) (gR1 s t hst)
    (gL2 s t hst) (gR2 s t hst)
    (stepRet0_lipschitz s t hst) (stepRet1_lipschitz s t hst)
    (stepRet1_lipschitz s t hst) (stepRet2_lipschitz s t hst)
    (stepRet2_lipschitz s t hst)
    (hGA_ret s t hst) (hGL_ret s t hst) (hGR_ret s t hst)
    (hGTL_ret s t hst) (hGTR_ret s t hst)
    (hGA_ne s t hst) (hGL_ne s t hst) (hGR_ne s t hst)
    (hGTL_ne s t hst) (hGTR_ne s t hst)
    (gL0_nonexp s t hst) (gR0_nonexp s t hst) (gL1_nonexp s t hst)
    (gR1_nonexp s t hst) (gL2_nonexp s t hst) (gR2_nonexp s t hst)
    (hGAL_sub s t hst) (hGAR_sub s t hst)
    (fun S => Set.Subset.rfl) (fun S => Set.Subset.rfl)
    (fun S => Set.Subset.rfl) (fun S => Set.Subset.rfl)
    (gJ0 s t hst) (gJ1L s t hst) (gJ1R s t hst) (gJ2L s t hst)
    (gJ2R s t hst) (gJ3L s t hst) (gJ3R s t hst)
    (GTL'_t s t hst) (GTR'_t s t hst)
    hchA hchL hchR hchC
    (sep := 2 * dist s t) (J := dist s t) (p' := p')
    hpe0 hpe (by
      have := dist_pos.mpr hst
      linarith)
    (fun x₁ x₂ => taut_diam s t htaut x₁ x₂) hpeD
    (hsepLR_geo s t hst) (hdicho_geo s t hst)
    h0A h0L h0R hcB
    (hd3_geo s t hst)
    hmLo
    (race_total3 A BL BR CC κ ε hε hκL hκR hcB hL1 hR1 hG)
    (race_var3 A BL BR CC κ ε hε hκL hκR hcB hmean hVarA hVarL
      hVarR hVarC)

end Race

end KServer


