-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.FF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:36.735329+00:00
-- url     : https://prove2.me/submissions/37a6b116-0192-4953-8536-b3c872980c94

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution (T : AddSubgroup S.Gam) (c : T →+ ZMod S.N) (k : _) : S.FF T c k ∈ S.R := by
  have := Fintype.ofFinite T
  rw [ThetaSys.FF, finsum_eq_sum_of_fintype]
  exact sum_mem fun t _ => mul_mem (S.R.algebraMap_mem _)
    (sum_mem fun j _ => mul_mem (S.R.algebraMap_mem _) (S.ev_mem _ _))
end GlobalTheory.ZH.GlobalGen
