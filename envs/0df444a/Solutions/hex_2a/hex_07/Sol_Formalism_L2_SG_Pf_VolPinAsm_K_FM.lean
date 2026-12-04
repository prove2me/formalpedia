-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.K_FM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:00.21161+00:00
-- url     : https://prove2.me/submissions/e747dc2c-5432-4001-ab51-554ee222f98b

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Theorems.hex_81.hex_da.Thm_Formalism_L2_SG_Pf_VolPinAsm_FM_comp
import Theorems.hex_4e.hex_68.Thm_Formalism_L2_SG_Pf_VolPinAsm_FM_inv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T' : D.host.E}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution {F0' F'' : FlagG (VS D) D.R.rS T'} (τ g m' : (VS D).V ≃ₗ[D.host.E] (VS D).V) {P Mm : MatR D}
    (hg : ∀ b, g (F0'.fvec b) = F''.fvec b) (hτ : FM F''.fvec τ P) (hm : FM F0'.fvec m' Mm)
    (hMm : IsUnit Mm.det) : FM F0'.fvec (m' * (g⁻¹ * τ * g) * m'⁻¹) (Mm * P * Mm⁻¹) := by
  have hA : FM F0'.fvec ⇑(g⁻¹ * τ * g) P := by
    intro b
    show g⁻¹ (τ (g (F0'.fvec b))) = _
    rw [hg b, hτ b, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, ← hg c]
    show P c b • g.symm (g (F0'.fvec c)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hinv : FM F0'.fvec ⇑(m'⁻¹) Mm⁻¹ := FM_inv hm hMm
  have h1 := FM_comp (g := m'.toLinearMap) (h := (g⁻¹ * τ * g).toLinearMap) hm hA
  have h2 := FM_comp (g := m'.toLinearMap ∘ₗ (g⁻¹ * τ * g).toLinearMap) (h := (m'⁻¹).toLinearMap) h1 hinv
  exact h2
end Formalism.L2.SG.Pf.VolPinAsm
