-- Prove2me | Definitions.hex_ec.hex_8c.Def_MOP_ClosedEfficiency
-- name    : MOP_ClosedEfficiency
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:34:56.433704+00:00
-- url     : https://prove2.me/theorems/ec8c2c76-0d3a-5f97-9818-6e6c743a33f9

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

noncomputable section

namespace MindUploadOpen.ClosedEfficiency

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions

def ClosedDimExactly (n d : ℕ) (C : Code n) : Prop :=
  ClosedConvexIn n d C ∧ ∀ e : ℕ, e < d → ¬ ClosedConvexIn n e C

end MindUploadOpen.ClosedEfficiency


