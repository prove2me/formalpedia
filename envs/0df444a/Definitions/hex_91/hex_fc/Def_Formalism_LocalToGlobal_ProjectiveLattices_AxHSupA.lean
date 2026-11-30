-- Prove2me | Definitions.hex_91.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_AxHSupA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:28.099131+00:00
-- url     : https://prove2.me/theorems/91fcf827-33fc-55e7-8c93-87ac7a7f24df
-- title:
--   Ax HSup A
-- statement:
--   Definitions and structural lemmas for Ax HSup A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/AxHSupA.lean

import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end Gen
section Rec
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (hL : LawsP T) (j : ℕ) [IsCMField D.host.E] [Fintype (Comp (T.Q.Xo j) T.Q.c)]
def SupRLeRec (fn : ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ) (i : ℕ)
    (η : (recB hL.toLawsCore).Cusp j (wEt D j i)) : Prop :=
  ∀ sg, supR (T.Q.Xo j) T.Q.c fn sg (wtA (wEt D j i)) (wEt D j i).n η.1 ≤ (recB hL.toLawsCore).supN j _ sg η
end Rec
end Formalism.L2.Pj


