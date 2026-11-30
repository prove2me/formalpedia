-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.int_of_rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:50:37.710262+00:00
-- url     : https://prove2.me/submissions/53c97ef5-835f-4a1c-ad67-e432d76cc593

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (PP : Formalism.L2.DIV.Pl D.host.E) {z : EAf D} (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (m : ℕ)
    (hm : ((m : 𝓞 D.host.E)) ∈ PP.asIdeal) :
    Formalism.L2.DIV.resS D.host.F PP ⟨m • z, by rw [nsmul_eq_mul]; exact mul_mem (natCast_mem _ m) hz⟩ = 0 := by
  have e : (⟨m • z, by rw [nsmul_eq_mul]; exact mul_mem (natCast_mem _ m) hz⟩ : ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) =
      (m : ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) * ⟨z, hz⟩ := by
    apply Subtype.ext; show m • z = (m : EAf D) * z; exact nsmul_eq_mul _ _
  rw [e, map_mul, map_natCast]
  have : ((m : Formalism.L2.DIV.kP PP)) = 0 := by
    rw [show ((m : Formalism.L2.DIV.kP PP)) = Ideal.Quotient.mk PP.asIdeal (m : 𝓞 D.host.E) by rw [map_natCast]]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm
  rw [this, zero_mul]
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
