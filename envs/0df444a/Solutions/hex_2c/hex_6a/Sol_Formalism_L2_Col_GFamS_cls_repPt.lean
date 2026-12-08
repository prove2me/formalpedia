-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.cls_repPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:46:01.575857+00:00
-- url     : https://prove2.me/submissions/5884b47f-6f9f-47fc-b769-715565e8274a

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.Col.GFamS
theorem _root_.solution (F : GFamS K) (c : F.Cl) : F.cls (F.repPt c) = c := by
  obtain ⟨b, c⟩ := c
  exact congrArg (Sigma.mk b) ((F.sec b).spec c)
end Formalism.L2.Col.GFamS
