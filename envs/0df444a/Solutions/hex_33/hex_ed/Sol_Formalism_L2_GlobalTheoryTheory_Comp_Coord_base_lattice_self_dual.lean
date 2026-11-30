-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Comp.Coord.base_lattice_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:07.342239+00:00
-- url     : https://prove2.me/submissions/47c92359-d0bc-4c9a-b8cb-87671e62c995

import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_c3.hex_fe.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MajDual
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Theorems.hex_bb.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_lat_dual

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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E}
namespace Formalism.L2.GlobalTheoryTheory.Comp
namespace Coord
theorem _root_.solution (K : Coord hc S n) : dl hc.sig K.J (K.lat S.L0) = K.lat S.L0 := by
  rw [← K.lat_dual]
  have : Formalism.HermitianLatticesTheory.dual S.hT S.L0 = S.L0 := S.baseLattice_isUnimodular
  rw [this]
end Coord
end Formalism.L2.GlobalTheoryTheory.Comp
