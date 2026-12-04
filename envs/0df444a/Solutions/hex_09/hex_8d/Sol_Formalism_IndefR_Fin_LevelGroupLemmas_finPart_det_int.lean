-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.finPart_det_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:09:35.310469+00:00
-- url     : https://prove2.me/submissions/588f4d0a-3241-42a2-a408-cecce2eb20b2

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_b8.hex_c6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_comm_mem_intAE
import Theorems.hex_b2.hex_ac.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_comm_comm
import Theorems.hex_97.hex_ad.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_toEAf_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {V : HSp D} {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) : finPart D (mt V g).det ∈ intAE D := by
  obtain ⟨y, hy⟩ := hg
  rw [← comm_comm (finPart D (mt V g).det)]
  have h : (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E) (finPart D (mt V g).det) =
      (((Matrix.GeneralLinearGroup.det y : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ) :
        Formalism.L2.Herm.intAf D.host.F D.host.E) : Lev.EAf D) := toEAf_det hy
  rw [h]
  exact comm_mem_intAE (((Matrix.GeneralLinearGroup.det y : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ) :
    Formalism.L2.Herm.intAf D.host.F D.host.E)).2
end Formalism.IndefR.Fin.LevelGroupLemmas
