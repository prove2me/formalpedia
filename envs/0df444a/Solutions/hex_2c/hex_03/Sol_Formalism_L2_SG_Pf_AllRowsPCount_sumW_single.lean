-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.sumW_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:56:22.412372+00:00
-- url     : https://prove2.me/submissions/280bb54f-7117-4642-a440-a343b4d8a928

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_37.hex_cf.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_monicOf_coeff
import Theorems.hex_86.hex_9b.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_monicOf_monic
import Theorems.hex_c9.hex_e5.Thm_Formalism_L2_SG_Pf_AllRowsES_monicOf_inj
import Theorems.hex_19.hex_d6.Thm_Formalism_L2_SG_Pf_RowDictPf_monicOf_coeff
import Theorems.hex_f4.hex_55.Thm_Formalism_L2_SG_Pf_RowDictPf_monicOf_monic
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_ca.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_monicOf_inj
import Theorems.hex_a6.hex_81.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_monicOf_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (k : Fin 2) (f : Polynomial (ZMod (D.host.g k))) (g : GL (Fin D.R.r) (ZMod (D.host.g k))) :
    ∑ c : Fin D.R.r → ZMod (D.host.g k),
      (if Formalism.CyclotomicNorms.monicOf c = f then (D.ntypes.eSer k (Formalism.CyclotomicNorms.monicOf c)).coeff g else 0) =
      (D.ntypes.eSer k f).coeff g := by
  classical
  by_cases hf : f.Monic ∧ f.natDegree = D.R.r
  · have hc0 := Formalism.L2.SG.Pf.RowDictPf.monicOf_coeff hf.1 hf.2
    rw [Finset.sum_eq_single (fun i : Fin D.R.r => f.coeff i)]
    · rw [if_pos hc0, hc0]
    · intro c _ hc
      rw [if_neg]
      intro h
      apply hc
      exact monicOf_inj (h.trans hc0.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun c _ => if_neg fun (h : Formalism.CyclotomicNorms.monicOf c = f) =>
      hf (h ▸ Formalism.L2.SG.Pf.RowDictPf.monicOf_monic c)]
    rw [D.ntypes.eSer_zero k f (fun h => hf ⟨h.1, h.2.1⟩)]
    rfl
end Formalism.L2.SG.Pf.AllRowsPCount
