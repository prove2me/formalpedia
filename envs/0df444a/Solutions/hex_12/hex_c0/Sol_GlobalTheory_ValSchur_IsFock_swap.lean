-- Prove2me | solution 1 for GlobalTheory.ValSchur.IsFock.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:18:52.826713+00:00
-- url     : https://prove2.me/submissions/96b5d7bd-7bd2-41ec-9b18-fc1e26e5fc01

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_5d.hex_15.Thm_GlobalTheory_ValSchur_nfAll_swap
import Theorems.hex_5d.hex_0c.Thm_Formalism_HermitianLattices_Ext_L3_StandardSymmetricSums_exists_coord
import Theorems.hex_22.hex_a5.Thm_Formalism_L2_Forms_ValTied_exists_isON
import Theorems.hex_d1.hex_98.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exists_coord
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {lam : ι → DomWeight n} {ip ip' : (Frames G → ℂ) → (Frames G → ℂ) → ℂ}
namespace GlobalTheory.ValSchur
namespace IsFock
theorem _root_.solution (hG : ∀ τ, (G τ).PosDef) (h : IsFock G lam ip) {f g : Frames G → ℂ}
    (hf : f ∈ ValC G lam) (hg : g ∈ ValC G lam) : ip g f = star (ip f g) := by
  obtain ⟨o, ho⟩ := exists_isON hG
  obtain ⟨P, hP, rfl⟩ := exists_coord lam o hf
  obtain ⟨Q, hQ, rfl⟩ := exists_coord lam o hg
  rw [h o ho P hP Q hQ, h o ho Q hQ P hP, nfAll_swap]
end IsFock
end GlobalTheory.ValSchur
