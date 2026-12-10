-- Prove2me | solution 1 for Formalism.L2.SG.SpectralTiesReal.carrierP_of_repaired_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:32.431373+00:00
-- url     : https://prove2.me/submissions/b4ae1149-f1c9-419d-a0eb-99d799118d04

import Mathlib
import Definitions.hex_14.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsRepaired
import Definitions.hex_c7.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSClosedP
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_9b.hex_f7.Thm_Formalism_L2_SG_Pf_CarrierT_carrier_input_exists_repaired
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SpectralTiesReal
open Formalism.L2.SG.AdBridge Formalism.L2.SG.DataInst Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.SpectralTiesReal
theorem _root_.solution (hPA : P5.ThmPActual) (hLEM : MA.LemmaEModel) (hMP : JCT.ModelPlaceBuilt2)
    (hBB : KB.BuiltBounds2) (Cb : ℝ) (hX : CarrierSideBoundPositive Cb) : Formalism.L2.SG.PoincareAmplitudeLowerBounds.CarrierP := by
  obtain ⟨C₆, Cc, C₄, hC6, hC4, hmain⟩ :=
    Formalism.L2.SG.Pf.CarrierT.carrier_input_exists_repaired hPA hLEM hMP hBB Cb
  obtain ⟨CA₀, hrest⟩ := hX C₆ Cc hC6
  refine ⟨C₄, CA₀, hC4, fun CA hCA h1CA C0 CG CDel cT Cb' a2 a3 a4 a5 a6 a7 => ?_⟩
  obtain ⟨k0, hk0⟩ := hrest CA hCA h1CA C0 CG CDel cT Cb' a2 a3 a4 a5 a6 a7
  refine ⟨k0, fun Cg cb Cw cTf CT C0f hcb hcT => ?_⟩
  obtain ⟨C'₀, Cl₀, hcl⟩ := hk0 Cg cb Cw cTf CT C0f hcb hcT
  refine ⟨C'₀, Cl₀, ?_⟩
  intro C' Cl hC' hCl D L T u u' e τ Cp Th' i0 i0' νq X0 sd C Th F0 what₂ vR Q hTi hne hk hH0 hPl hSz hi hPt hNu
  obtain ⟨Wp, Wq, i1, i2, i3, i4, i5, S, T', f, χ, ν', m₀, top, A₀, τ', Qm, Qim, eP, eQ, h1, h2, h3, h4, h5, h6, -, -,
    h9, h10, h11, h12⟩ := hmain D T.X u u' 1 i0 i0' (T.Y.FN u) (T.Y.FN u') νq T.Y.δ T.Y.M _ CA _ _ _ _
    (hcl C' Cl hC' hCl D L T u u' e τ Cp Th' i0 i0' νq X0 sd C Th vR Q hTi hne hk hH0 hPl hSz hi hPt hNu)
  exact ⟨Wp, Wq, i1, i2, i3, i4, i5, S, T', f, ν', m₀, τ', Qm, Qim, eP, eQ, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12⟩
end Formalism.L2.SG.SpectralTiesReal
