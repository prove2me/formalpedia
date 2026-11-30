-- Prove2me | Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
-- name    : Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:36:25.834484+00:00
-- url     : https://prove2.me/theorems/a00e3c57-d390-4e5a-8a47-a354b4d60fec
-- title:
--   Level Zero Class Lattice Integral
-- statement:
--   Definitions and structural lemmas for Level Zero Class Lattice Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LevelZeroClassLatticeIntegral.lean

import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_ea.hex_42.Thm_Formalism_BasicNotions_Spaces_hermitianForm_base_coordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def K0 (D : D7) : Coord D.sp.cm (D.sp.X 0) (Fin D.R.k) := ⟨D.sp.crd0, D.sp.gram0, D.sp.hermitianForm_base_coordinates⟩
end Formalism.L2.GlobalTheoryTheory
end


