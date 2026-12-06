-- Prove2me | Definitions.hex_b1.hex_2e.Def_SscTourLogRoom
-- name    : SscTourLogRoom
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:55.415265+00:00
-- url     : https://prove2.me/theorems/b12ea9be-f340-5d37-9f9f-cb9e5bc758dd
-- title:
--   Group size for large graphs
-- statement:
--   Show that the number of vertex groups eventually dominates the twentieth power of four times the binary precision.

import Definitions.hex_60.hex_22.Def_SscCoverGrowth

namespace Ssc.TourGeometry

open CoverGrowth

theorem room {N : ℕ} (hn : 2≤N) (large : 4096≤H N) :
    (4*CoverGuess.precision N)^20≤CoverParameters.groups N := by
  let P := CoverGuess.precision N
  have sq := Real.sq_sqrt (logNonneg hn)
  change H N^2=L N at sq
  obtain ⟨lo,hi⟩ := precision hn
  change (P:ℝ)≤L N+2 at hi
  change L N≤(P:ℝ) at lo
  have hp : (0:ℝ)<P := by nlinarith [sq_nonneg (H N-1)]
  have pos : 0<3*H N := by linarith
  have small : 4*(P:ℝ)≤(3*H N)^2 := by nlinarith [sq_nonneg (H N-2)]
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0<4*(P:ℝ)) small
  rw [Real.logb_pow] at log
  have base := logLinear pos
  have up : Real.logb 2 ((4*(P:ℝ))^20)≤300*H N := by rw [Real.logb_pow];push_cast at *;linarith
  have end_ := ((Real.logb_le_iff_le_rpow (by norm_num) (by positivity : 0<(4*(P:ℝ))^20)).1 up).trans (CoverGrowth.room hn large)
  exact_mod_cast end_

end Ssc.TourGeometry


