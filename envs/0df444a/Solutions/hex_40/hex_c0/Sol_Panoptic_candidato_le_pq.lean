-- Prove2me | solution 1 for Panoptic.candidato_le_pq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:26.881774+00:00
-- url     : https://prove2.me/submissions/c61f6510-e502-4225-9f91-5f4c1581d0d1

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
import Theorems.hex_ff.hex_c6.Thm_Panoptic_pq_candidato_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (h : p * j ≤ pq s n fp fn / 2) : pqCandidato s p j n fp fn ≤ pq s n fp fn := by
  rw [← not_lt]
  intro hc
  exact absurd ((pq_candidato_iff s p j n fp fn hd).mp hc) (not_lt.mpr h)
end Panoptic
