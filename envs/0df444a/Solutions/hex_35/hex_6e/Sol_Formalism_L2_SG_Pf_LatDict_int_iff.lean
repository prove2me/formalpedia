-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:15.133226+00:00
-- url     : https://prove2.me/submissions/bd2ac416-8446-4f04-a3d2-35d0bb67cce3

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
theorem _root_.solution (a : D.host.E) : a ∈ (algebraMap (𝓞 D.host.E) D.host.E).range ↔
    X.ιE.symm a ∈ (algebraMap (𝓞 X.B.I.E) X.B.I.E).range := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨⟨_, (NumberField.RingOfIntegers.isIntegral_coe b).map
      (X.ιE.symm : D.host.E →+* X.B.I.E).toIntAlgHom⟩, rfl⟩
  · rintro ⟨b, hb⟩
    refine ⟨⟨_, (NumberField.RingOfIntegers.isIntegral_coe b).map (X.ιE : X.B.I.E →+* D.host.E).toIntAlgHom⟩, ?_⟩
    show X.ιE (b : X.B.I.E) = a
    have hb' : (b : X.B.I.E) = X.ιE.symm a := hb
    rw [hb', RingEquiv.apply_symm_apply]
end Formalism.L2.SG.Pf.LatDict
