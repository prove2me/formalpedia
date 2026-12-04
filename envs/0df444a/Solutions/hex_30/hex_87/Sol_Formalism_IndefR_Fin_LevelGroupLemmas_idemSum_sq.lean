-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemSum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:23.210323+00:00
-- url     : https://prove2.me/submissions/66a5c0e5-bb5f-4acc-99f9-bfe118ab7430

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_67.hex_76.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemSum_mul_mem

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
variable {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (h : IsIdemSum e P) : e * e = e := by
  obtain ⟨⟨es, hes, he⟩, hc⟩ := h
  calc e * e = (∑ PP ∈ P, es PP) * e := by rw [← he]
    _ = ∑ PP ∈ P, es PP * e := by rw [Finset.sum_mul]
    _ = ∑ PP ∈ P, es PP := Finset.sum_congr rfl (fun PP hPP => idemSum_mul_mem hes he hc hPP)
    _ = e := he.symm
end Formalism.IndefR.Fin.LevelGroupLemmas
