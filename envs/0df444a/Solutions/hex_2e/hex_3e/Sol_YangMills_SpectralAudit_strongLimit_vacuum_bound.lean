-- Prove2me | solution 1 for YangMills.SpectralAudit.strongLimit_vacuum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:10:41.873185+00:00
-- url     : https://prove2.me/submissions/5d2793e8-1e4b-44fd-9834-61522406dd7c

import Mathlib
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem solution
    {ι : Type*} {l : Filter ι} [NeBot l]
    (S Q : ι → H →L[ℂ] H) (Sinf Qinf : H →L[ℂ] H) {r : ℝ}
    (hScontract : ∀ j x, ‖S j x‖ ≤ ‖x‖)
    (hS : ∀ x, Tendsto (fun j => S j x) l (𝓝 (Sinf x)))
    (hQ : ∀ x, Tendsto (fun j => Q j x) l (𝓝 (Qinf x)))
    (hgap : ∀ j x, ‖S j (Q j x)‖ ≤ r * ‖Q j x‖) (x : H) :
    ‖Sinf (Qinf x)‖ ≤ r * ‖Qinf x‖ := by
  let R : ι → H := fun j => S j (Q j x - Qinf x)
  have hR : Tendsto R l (𝓝 0) := by
    apply squeeze_zero_norm (fun j => hScontract j _)
    simpa [R] using ((hQ x).sub_const (Qinf x)).norm
  have hprod : Tendsto (fun j => S j (Q j x)) l (𝓝 (Sinf (Qinf x))) := by
    have hsum : Tendsto (fun j => R j + S j (Qinf x)) l (𝓝 (Sinf (Qinf x))) := by
      simpa only [zero_add] using hR.add (hS (Qinf x))
    apply hsum.congr'
    filter_upwards [] with j
    simp only [R, map_sub]
    abel
  have hrhs : Tendsto (fun j => r * ‖Q j x‖) l (𝓝 (r * ‖Qinf x‖)) :=
    tendsto_const_nhds.mul (hQ x).norm
  exact le_of_tendsto_of_tendsto hprod.norm hrhs
    (Eventually.of_forall (fun j => hgap j x))
