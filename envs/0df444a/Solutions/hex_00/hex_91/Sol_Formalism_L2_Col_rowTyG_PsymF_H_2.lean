-- Prove2me | solution 2 for Formalism.L2.Col.rowTyG_PsymF_H
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:03:08.481488+00:00
-- url     : https://prove2.me/submissions/6184d859-3ae1-48c5-aaf1-ca02d8e023e0

import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_b2.hex_3a.Def_Formalism_LocalToGlobal_Columns_LevGSym
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
theorem solution (w : {w // w ∈ Pr.vGs}) :
    (rowTyG Ch (rPsymF Ch) w).H = HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.k R.r R.t R.m R.rS (r_le_X' R) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
