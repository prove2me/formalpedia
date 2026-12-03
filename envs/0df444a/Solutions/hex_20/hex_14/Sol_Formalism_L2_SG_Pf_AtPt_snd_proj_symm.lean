-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.snd_proj_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:59:58.285519+00:00
-- url     : https://prove2.me/submissions/7b898104-29c5-45e1-9d95-eb01e108f9b6

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Theorems.hex_f2.hex_7f.Thm_Formalism_L2_SG_Pf_AtPt_adele_ext_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Fp K : Type} [Field Fp] [CommRing K] [Algebra Fp K] (e : K ≃ₐ[Fp] Fp × Fp)
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution (v : Fp × Fp) : p2 e (e.symm v) = v.2 := by rw [adele_ext_components, AlgEquiv.apply_symm_apply]
end Formalism.L2.SG.Pf.AtPt
