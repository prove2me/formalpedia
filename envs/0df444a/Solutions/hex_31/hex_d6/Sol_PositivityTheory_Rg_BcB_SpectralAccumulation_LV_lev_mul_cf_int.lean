-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.lev_mul_cf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:34:41.812962+00:00
-- url     : https://prove2.me/submissions/2be82103-6950-4255-9a5c-1c21433a1c76

import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_01.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultOperatorShiftsTwist
import Theorems.hex_23.hex_8c.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finGL_unip__7865f9764225
import Theorems.hex_45.hex_ad.Thm_GlobalTheory_CompanionTheory_CTFin_IwaFin_exists_unip_lev_integral
import Theorems.hex_0e.hex_10.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_finGL
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_lev_finGL
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_9d.hex_36.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_lev_mul_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LV
theorem _root_.solution {r s : ℕ} (k : Kinf E (r + s)) (g : GL (Fin (r + s)) (Af E)) :
    ∃ (mf : GL (Fin r) (Af E) × GL (Fin s) (Af E)) (c : GL (Fin (r + s)) (Af E)), c ∈ Cint E (r + s) ∧
      ∀ m : GA E r × GA E s, ∃ v : BlockIx (r + s) r → Ad E,
        lev (Ad E) r s m * (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g) =
          unip v * lev (Ad E) r s (m.1 * finGL E r mf.1, m.2 * finGL E s mf.2) * InducedTensorMap.cf (r + s) k c := by
  obtain ⟨xf, mf, c, hc, hg⟩ := IwaFin.exists_unip_lev_integral E r s g
  refine ⟨mf, c, hc, fun m => ?_⟩
  obtain ⟨v, hv⟩ := InducedTensorMap.lev_mul_unip m fun p => sFin E (xf p)
  refine ⟨v, ?_⟩
  have h1 : infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g =
      (unip fun p => sFin E (xf p)) * lev (Ad E) r s (finGL E r mf.1, finGL E s mf.2) *
        InducedTensorMap.cf (r + s) k c := by
    calc infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g
        = infGL E (r + s) (Unitary.toUnits k) * (finGL E (r + s) (unip xf * lev (Af E) r s mf) *
            finGL E (r + s) c) := by rw [hg, map_mul]
      _ = finGL E (r + s) (unip xf * lev (Af E) r s mf) *
            (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) c) := by
          rw [← mul_assoc, infGL_comm, mul_assoc]
      _ = _ := by
          rw [map_mul, finGL_unip', Slice1.lev_finGL]
          rfl
  rw [h1, ← mul_assoc, ← mul_assoc, hv, mul_assoc (unip v), ← map_mul]
  rfl
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
