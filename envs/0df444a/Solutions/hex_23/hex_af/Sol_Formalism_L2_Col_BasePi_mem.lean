-- Prove2me | solution 1 for Formalism.L2.Col.BasePi.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:30.233314+00:00
-- url     : https://prove2.me/submissions/dcb59954-95b2-41e9-b1b2-7d222ff15467

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
variable {ST} {π : 𝓞 E}
namespace Formalism.L2.Col
namespace BasePi
theorem _root_.solution (h : BasePi ST π) {P : Pl E} (hP : P ∈ ST) : π ∈ P.asIdeal := (h.dvd π).mpr dvd_rfl P hP
end BasePi
end Formalism.L2.Col
