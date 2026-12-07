-- Prove2me | solution 2 for GlobalTheory.StabCnt.corr_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:26.691051+00:00
-- url     : https://prove2.me/submissions/ccc4a28f-d0bb-49f3-ab23-21faf842229f

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryOfFixingBothFrames
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStableIffIdentificationsCompatibleStatement
import Definitions.hex_08.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStabiliserFromAdaptedPairStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardStabilizerInnerDatumRowDoubleCoset
import Theorems.hex_7d.hex_38.Thm_GlobalTheory_StabCnt_principalPolarisation_exists_unique_section
import Theorems.hex_f5.hex_b4.Thm_GlobalTheory_StabCnt_nlam_iff_nrat
import Theorems.hex_bb.hex_75.Thm_GlobalTheory_StabCnt_s_adapt
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_58.hex_27.Thm_GlobalTheory_StabCnt_adapt_inv
import Theorems.hex_5f.hex_8d.Thm_GlobalTheory_StabCnt_adapt_mapLF
import Theorems.hex_5e.hex_6d.Thm_GlobalTheory_StabCnt_adapt_mul
import Theorems.hex_d8.hex_67.Thm_GlobalTheory_StabCnt_nrat_conj
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_StabCnt_nrat_inv
import Theorems.hex_80.hex_40.Thm_GlobalTheory_StabCnt_nrat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StabCnt
open Formalism.L2.SG.Pf
variable {D : D7} {T T' : D.host.E}
variable {F0 F : LFlag (VS D) D.R.rS T} {F0' F' : LFlag (VS D) D.R.rS T'} {γ g : GV D}
variable (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hg : Adapt g F0 F) (hg' : Adapt g (mapLF γ F0') F')
  (hI : ∀ s, Adapt s F F → Adapt s F' F' → ∃! h, h ∈ H0 F F' ∧ h⁻¹ * s ∈ NRat F ∧ h⁻¹ * s ∈ NRat F')
include hγ hg hg'
include hI
namespace GlobalTheory.StabCnt
theorem _root_.solution {lam lam' : LV D} {b : GV D × GV D} (hb : InB F0 F0' lam lam' γ b) {h : GV D}
    (hh : Corr F0 F F0' F' γ g b h) : h = 1 ↔ b.1 ∈ NLam lam F0 ∧ b.2 ∈ NLam lam' F0' := by
  obtain ⟨hh0, n, hn, n', hn', he, h1, h2⟩ := hh
  obtain ⟨hs1, hs2, hseq⟩ := s_adapt hγ hg hg' hb.1.1 hb.2.1.1 hn hn' he
  have hG : Adapt (g * γ) F0' F' := adapt_mul (adapt_mapLF hγ) hg'
  rw [nlam_iff_nrat hb.1, nlam_iff_nrat hb.2.1]
  constructor
  · rintro rfl
    rw [inv_one, one_mul] at h1 h2
    constructor
    · have c := nrat_conj (adapt_inv hg) h1
      have e : g⁻¹ * (g * n⁻¹ * b.1 * g⁻¹) * g⁻¹⁻¹ = n⁻¹ * b.1 := by group
      rw [e] at c
      have := nrat_mul hn c
      rwa [mul_inv_cancel_left] at this
    · rw [hseq] at h2
      have c := nrat_conj (adapt_inv hG) h2
      have e : (g * γ)⁻¹ * ((g * γ) * (n' * b.2) * (g * γ)⁻¹) * (g * γ)⁻¹⁻¹ = n' * b.2 := by group
      rw [e] at c
      have := nrat_mul (nrat_inv hn') c
      rwa [inv_mul_cancel_left] at this
  · rintro ⟨c1, c2⟩
    have sF : g * n⁻¹ * b.1 * g⁻¹ ∈ NRat F := by
      have e : g * n⁻¹ * b.1 * g⁻¹ = g * (n⁻¹ * b.1) * g⁻¹ := by group
      rw [e]; exact nrat_conj hg (nrat_mul (nrat_inv hn) c1)
    have sF' : g * n⁻¹ * b.1 * g⁻¹ ∈ NRat F' := by
      rw [hseq]; exact nrat_conj hG (nrat_mul hn' c2)
    obtain ⟨x, -, hu⟩ := hI _ hs1 hs2
    rw [hu h ⟨hh0, h1, h2⟩, hu 1 ⟨principalPolarisation_exists_unique_section F F', by rwa [inv_one, one_mul], by rwa [inv_one, one_mul]⟩]
end GlobalTheory.StabCnt
