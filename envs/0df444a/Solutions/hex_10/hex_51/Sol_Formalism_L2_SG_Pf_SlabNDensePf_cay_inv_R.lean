-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.cay_inv_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:21:28.832507+00:00
-- url     : https://prove2.me/submissions/52c4626d-2262-4663-880b-0b8888d13fb0

import Mathlib
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Definitions.hex_25.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdelicHermitianHyperbolicEAnisotropicEqZero
import Theorems.hex_e2.hex_22.Thm_Formalism_L2_SG_Pf_SlabNDensePf_JBf_graded
import Theorems.hex_25.hex_7d.Thm_Formalism_L2_SG_Pf_SlabNDensePf_JBf_mul
import Theorems.hex_f3.hex_9a.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_inv
import Theorems.hex_7f.hex_49.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_mul
import Theorems.hex_0a.hex_bb.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_one
import Theorems.hex_b7.hex_24.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cT_eqR
import Theorems.hex_04.hex_93.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cay_icay
import Theorems.hex_49.hex_a2.Thm_Formalism_L2_SG_Pf_SlabNDensePf_icay_skew
import Theorems.hex_15.hex_7b.Thm_Formalism_L2_SG_Pf_Unip_inPat_geo
import Theorems.hex_bf.hex_95.Thm_Formalism_L2_SG_Pf_Unip_inPat_mul
import Theorems.hex_5a.hex_1a.Thm_Formalism_L2_SG_Pf_Unip_inPat_neg
import Theorems.hex_80.hex_e9.Thm_Formalism_L2_SG_Pf_Unip_inPat_sharp
import Theorems.hex_9c.hex_8e.Thm_Formalism_L2_SG_Pf_Unip_inPat_smul
import Theorems.hex_70.hex_8d.Thm_Formalism_L2_SG_Pf_Unip_sharp_one
import Theorems.hex_44.hex_25.Thm_Formalism_L2_SG_Pf_Unip_sharp_sub
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c6.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__graded_075695cb8d7f
import Theorems.hex_de.hex_4f.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
attribute [local instance] starRA
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution (x : X.B.I.Gf) (hT : InPat (lvk X) 1 (Mf X x - 1)) :
    ∃ Z : Matrix (Kap X) (Kap X) (RA X), InPat (lvk X) 1 Z ∧
      Formalism.UG.cT (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)) Z * JBf X = -(JBf X * Z) ∧
        cay (2 * D.R.rS + 2) Z = Mf X x := by
  set N := 2 * D.R.rS + 2 with hN
  have hZpat : InPat (lvk X) 1 (icay N (Mf X x)) :=
    inPat_mul hT (inPat_geo (inPat_neg (inPat_smul _ hT)) N)
  have hP : sharp (JBf X) (JBf' X) (Mf X x) = Mf X x⁻¹ := (Mf_inv X x).symm
  have hPM : Mf X x⁻¹ * Mf X x = 1 := by rw [← Mf_mul, inv_mul_cancel, Mf_one]
  have hT' : InPat (lvk X) 1 (Mf X x⁻¹ - 1) := by
    have e : Mf X x⁻¹ - 1 = sharp (JBf X) (JBf' X) (Mf X x - 1) := by
      rw [sharp_sub, hP, sharp_one (JBf'_mul X)]
    rw [e]
    exact inPat_sharp (JBf_graded X) (JBf'_graded X) hT
  have hs := icay_skew (JBf_mul X) (JBf'_mul X) hP hPM (nil_of_pat X le_rfl hT _) (nil_of_pat X le_rfl hT' _)
  refine ⟨icay N (Mf X x), hZpat, ?_, cay_icay (nil_of_pat X le_rfl hT _) (nil_of_pat X le_rfl hZpat _)⟩
  rw [cT_eqR]
  calc (icay N (Mf X x))ᴴ * JBf X = JBf X * sharp (JBf X) (JBf' X) (icay N (Mf X x)) := by
        unfold sharp
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, JBf_mul, Matrix.one_mul]
    _ = -(JBf X * icay N (Mf X x)) := by rw [hs, Matrix.mul_neg]
end Formalism.L2.SG.Pf.SlabNDensePf
