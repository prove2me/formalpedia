-- Prove2me | solution 1 for UpperTheory.V.KT.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:18:19.101819+00:00
-- url     : https://prove2.me/submissions/a462a097-a6ef-4535-86da-6cce8bf1cd81

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_28.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_RynePlace
import Definitions.hex_7e.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Psdcone
import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Theorems.hex_43.hex_b5.Thm_UpperTheory_V_KT_locfin
import Theorems.hex_39.hex_52.Thm_UpperTheory_V_KT_psdcone
import Theorems.hex_03.hex_f7.Thm_UpperTheory_V_KT_ryne
import Theorems.hex_03.hex_b4.Thm_UpperTheory_V_KT_rypos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder
namespace UpperTheory.V.KT
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ), ConeExtensionAcyclic.Good (qc L N) (Psd L N) := by
  intro L _ _ _ N
  obtain ⟨hc, hs, hp, hd⟩ := psdcone L N
  refine ⟨fun h hh => ?_, ?_, hc, hs, ?_, hd⟩
  · rw [poly_qc] at hh
    obtain ⟨S, hS, hev⟩ := locfin L N h (rypos L N hh) 1
    refine ⟨Subtype.val ⁻¹' S, hS.preimage Subtype.val_injective.injOn, ?_⟩
    filter_upwards [hev] with k hk y hy
    exact hk y.1 hy
  · rw [poly_qc]; exact ryne L N
  · rw [poly_qc]; exact (rypos L N).trans hp
end UpperTheory.V.KT
