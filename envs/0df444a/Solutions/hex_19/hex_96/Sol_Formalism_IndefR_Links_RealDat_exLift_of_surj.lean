-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat.exLift_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:58.180951+00:00
-- url     : https://prove2.me/submissions/80414ded-9074-4999-920c-665379a6da81

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Links
namespace RealDat
theorem _root_.solution {A : FamIn D.what₂.LL G Pl0 T' D.R.m} {R : RealDat D A Ks} {f : T → T'} (hs : Function.Surjective f) :
    R.ExLift f := by
  refine ⟨fun k hk ⟨y, hy⟩ => ⟨y, fun t => ?_⟩, fun ⟨y, hy⟩ => ⟨y, fun t => ?_⟩, fun i ⟨y, hy⟩ => ⟨y, fun t => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hs t; exact hy s
  · obtain ⟨s, rfl⟩ := hs t; exact hy s
  · obtain ⟨s, rfl⟩ := hs t; exact hy s
end RealDat
end Formalism.IndefR.Links
