-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.congW_eq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:27:58.84949+00:00
-- url     : https://prove2.me/submissions/68ac230c-e536-4d27-8464-7374a21f2871

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8c.hex_0c.Thm_Formalism_L2_SG_Pf_KppRedW_intCast_int
import Theorems.hex_51.hex_3d.Thm_Formalism_L2_SG_Pf_KppRedW_natCast_Wq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_07.hex_0e.Thm_P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
namespace GlobalTheory.Mem.SymFrameRed
theorem _root_.solution {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (𝓞 I.E ⧸ w.asIdeal) = p) {t t' : I.E ⊗[I.F] Af I.F} {m : ZMod p}
    (h : CongW (w := w) p t m) (h' : CongW (w := w) p t' m) : t - t' ∈ Wq I w := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨c', hc', ht'⟩ := h'
  have hd : (p : ℤ) ∣ c - c' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hc'.trans hc.symm)
  obtain ⟨q, hq⟩ := hd
  have hpq : ((c - c' : ℤ) : I.E ⊗[I.F] Af I.F) ∈ Wq I w := by
    rw [hq, Int.cast_mul, Int.cast_natCast]
    exact Wq_mul' (natCast_Wq hp hcard) (intCast_int q)
  have e : t - t' = (t - c) - (t' - c') + ((c - c' : ℤ) : I.E ⊗[I.F] Af I.F) := by push_cast; ring
  rw [e]
  exact add_mem (sub_mem ht ht') hpq
end GlobalTheory.Mem.SymFrameRed
