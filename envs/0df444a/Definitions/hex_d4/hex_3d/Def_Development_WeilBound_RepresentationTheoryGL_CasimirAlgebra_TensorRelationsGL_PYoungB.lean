-- Prove2me | Definitions.hex_d4.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PYoungB
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PYoungB
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:07:17.541407+00:00
-- url     : https://prove2.me/theorems/d43d9692-0261-41b3-b0fb-6f59a10ac5a6
-- title:
--   PYoung B
-- statement:
--   Definitions and structural lemmas for PYoung B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PYoungB.lean

import Definitions.hex_29.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PYoungA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
namespace PositivityTheory.Rg.Cz
namespace YoungTableau
section Pos
variable {n N : ℕ} {ι : Type} [DecidableEq ι] {C : Type} [DecidableEq C]
def kap (tl : Fin N → ι) (colF colS : Fin N → C) (r c : Fin N → Fin n) : ℤ :=
  ∑ σ ∈ colG tl, (Equiv.Perm.sign σ : ℤ) * (sg colF r (r ∘ σ) * sg colS c (c ∘ σ))
end Pos
end YoungTableau
end PositivityTheory.Rg.Cz
end


