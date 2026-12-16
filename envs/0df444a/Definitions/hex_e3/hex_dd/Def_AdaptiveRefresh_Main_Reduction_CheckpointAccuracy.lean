-- Prove2me | Definitions.hex_e3.hex_dd.Def_AdaptiveRefresh_Main_Reduction_CheckpointAccuracy
-- name    : AdaptiveRefresh_Main_Reduction_CheckpointAccuracy
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:25:44.148339+00:00
-- url     : https://prove2.me/theorems/e3dd67ab-7589-540c-8ffe-2509bc7d0951
-- title:
--   Centering a potential on active vertices at a checkpoint
-- statement:
--   Subtract the center on active vertices and give isolated labels zero potential.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_8f.hex_32.Def_AdaptiveRefresh_Main_Reduction_ContractionEnergy

set_option autoImplicit false
open Matrix SpectralSparsify.Sampling
open scoped RealInnerProductSpace

namespace AdaptiveRefresh.Main.Reduction

def centeredOn {n : ℕ} (active : Fin n → Bool) (x : Fin n → ℝ) (a : ℝ) :
    Fin n → ℝ := fun v => if active v then x v - a else 0

end AdaptiveRefresh.Main.Reduction


