-- Prove2me | solution 1 for UpperTheory.Gal.W2.Seed.pConvRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:46.929457+00:00
-- url     : https://prove2.me/submissions/cdc859c3-4c83-4dcc-98f5-396e03af7c23

import Mathlib
import Definitions.hex_35.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_HeckeTraceEq
import Definitions.hex_f2.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PConvRing
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4c.hex_63.Thm_Formalism_UG_Final_HeckeAssoc
import Theorems.hex_d9.hex_45.Thm_Formalism_UG_Final_HeckeConvMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.LKDef.HeckeTraceForms UpperTheory.Gal.W2.Seed
open scoped Classical
namespace UpperTheory.Gal.W2.Seed
theorem _root_.solution :
    ConvRing := by
  intro X _ K hK f hf f' hf'
  refine ⟨Formalism.UG.Final.HeckeConvMem X K ℂ hK f hf f' hf', fun f'' hf'' => ?_⟩
  exact Formalism.UG.Final.HeckeAssoc X K ℂ hK f hf f' hf' f'' hf''
end UpperTheory.Gal.W2.Seed
