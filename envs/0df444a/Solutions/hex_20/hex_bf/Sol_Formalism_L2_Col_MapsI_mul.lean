-- Prove2me | solution 1 for Formalism.L2.Col.MapsI.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:46:53.051455+00:00
-- url     : https://prove2.me/submissions/1f589e8d-146a-4520-b15e-7b4be3ced898

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
namespace Formalism.L2.Col
namespace MapsI
theorem _root_.solution {N : Submodule O V} {I J : Ideal O} {X Y : Module.End E V}
    (hX : MapsI N I X) (hY : MapsI N J Y) : MapsI N (I * J) (X * Y) := by
  intro x hx
  change X (Y x) ∈ (I * J) • N
  refine Submodule.smul_induction_on (hY x hx) ?_ ?_
  · intro r hr n hn
    rw [LinearMap.map_smul_of_tower, mul_comm, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr (hX n hn)
  · intro a b ha hb
    rw [map_add]; exact add_mem ha hb
end MapsI
end Formalism.L2.Col
