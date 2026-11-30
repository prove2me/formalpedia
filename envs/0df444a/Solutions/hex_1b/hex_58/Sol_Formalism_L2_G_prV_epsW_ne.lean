-- Prove2me | solution 1 for Formalism.L2.G.prV_epsW_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:21:47.342752+00:00
-- url     : https://prove2.me/submissions/8cd11582-c2a0-452a-82cd-d3f7557a4c53

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Theorems.hex_db.hex_49.Thm_Formalism_L2_G_prV_iE_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.G
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) : prV (E := E) v (epsW F E w) = 0 := prV_iE_ne F E w 1 h
end Formalism.L2.G
