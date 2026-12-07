-- Prove2me | solution 2 for Formalism.MainNotions.S.TieN.massDef_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:20.277565+00:00
-- url     : https://prove2.me/submissions/83b28c6f-2a6f-4c69-8421-141c13d28660

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TieN
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain MeasureTheory Formalism.MainNotions.S.LocalSplitGroups
open scoped BigOperators
open Classical
variable {D : D7} {X : TermTie D} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {u u' : D.what₂.Word}
theorem solution (D : D7) (X : TermTie D) (Z : TermLocs D X) :
    MassDef D X Z ↔ ∀ δ M hA u u', ∃ F0 what₂, CntMassOK (Z δ M hA u u') F0 what₂ := by 
  first | exact Iff.rfl | rfl | simp
