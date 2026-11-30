-- Prove2me | solution 1 for ThreeSumFuture.colored_kernel_1920279408184
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:28:55.045705+00:00
-- url     : https://prove2.me/submissions/8599d31d-3142-47eb-9399-f3df05f1bf24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f9.hex_80.Thm_ThreeSumFuture_buffered_colored_frontend_1920279408184
import Theorems.hex_85.hex_b7.Thm_ThreeSumFuture_buffered_moment_report_sound
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

open ThreeSum Light StageBounds
open ThreeSum.LightWeightedGlobalFastProgramProof (Receipt scanFree)

theorem solution :
    ∀ κ : ℕ,
      ∃ (m b p K cutoff entry : ℕ) (color : Program)
        (colorNeed : ℕ → ℕ → Need) (colorTime : ℕ → ℕ) (a : ℝ),
        0 < m ∧ 1 < WeightedGlobalCoverScale.outputSize m ∧
        1 < b ∧ p.Prime ∧ PolyNeed colorNeed ∧
        0 ≤ a ∧ a < ((1.920279408184 : ℚ) : ℝ) ∧ PowerBound colorTime a ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff ≤ n → 0 < n → src + n ≤ free →
          Seg mem src (List.ofFn x) → (∀ i, |x i| ≤ ((n ^ κ : ℕ) : ℤ)) →
          ∀ c < p ^ (LightWeightedGlobalDimensions.dim M b p K n (n ^ κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i < ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          Kept initialized input (scanFree M b p K κ n free) →
          Seg input (scanFree M b p K κ n free)
            (ColorParameters.fields (ColorParameters.parameter hi)) →
          ∀ depth, (colorNeed n (n ^ κ)).Ok lim (scanFree M b p K κ n free + 6) depth →
          Meets lim color entry depth
            [src, n, LightWeightedGlobalGlobalPrelude.params free, scanFree M b p K κ n free,
              scanFree M b p K κ n free + 6] input (colorTime n)
            (fun verdict out =>
              (verdict = 0 ∨ verdict = 1) ∧
              (verdict = 1 ↔ ColorClassLists.witness (ColorParameters.parameter hi) x) ∧
              Kept input out (scanFree M b p K κ n free)) := by
  intro κ
  obtain ⟨m,b,p,K,cutoff,entry,cap,color,need,time,exceptions,a,hm,hM,hb,hp,hneed,ha,hmargin,htime,_,h⟩ :=
    ThreeSumFuture.buffered_colored_frontend_1920279408184 κ
  refine ⟨m,b,p,K,cutoff,entry,color,need,time,a,hm,hM,hb,hp,hneed,ha,hmargin,htime,?_⟩
  dsimp only
  intro inst lim n src free x mem hcut hn hs hseg hx c hc initial hrec i hi input hkeep hfields depth hok
  have run := h x mem hcut hn hs hseg hx c hc initial hrec i hi input hkeep hfields depth hok
  apply Light.Meets.mono run le_rfl
  intro bit out result
  obtain ⟨cert,keep⟩ := result
  obtain ⟨isBit,verdict⟩ := ThreeSumFuture.buffered_moment_report_sound _ _ _ _ _ _ _ out bit cert
  refine ⟨isBit,verdict.trans ?_,keep⟩
  constructor
  · rintro ⟨z,hz,u,hu,v,hv,he⟩
    exact ⟨u,hu,v,hv,z,hz,he⟩
  · rintro ⟨u,hu,v,hv,z,hz,he⟩
    exact ⟨z,hz,u,hu,v,hv,he⟩
