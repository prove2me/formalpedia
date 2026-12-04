-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.gW_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:47.358452+00:00
-- url     : https://prove2.me/submissions/144d8d56-b8f6-4a64-a6fc-474adf6a75b5

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_c4.hex_54.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf_split
import Theorems.hex_97.hex_ff.Thm_Formalism_L2_SG_Pf_LatDict_prV_gW
import Theorems.hex_95.hex_6c.Thm_Formalism_L2_SG_Pf_LatDict_sub_prV_gW
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (h h' : Hfin X u)
    (hmap : ∀ y ∈ latOf X u h, γ y ∈ latOf X u h') {y : (VS D).V} (hy : y ∈ latOf X u h) :
    gW X γ y ∈ latOf X u h' := by
  obtain ⟨h1, h2⟩ := (mem_latOf_split X u h y).1 hy
  have h3 := ((mem_latOf_split X u h' _).1 (hmap _ h2)).2
  refine (mem_latOf_split X u h' _).2 ⟨?_, ?_⟩
  · rw [sub_prV_gW]; exact h1
  · rw [prV_gW]; exact h3
end Formalism.L2.SG.Pf.LatDict
