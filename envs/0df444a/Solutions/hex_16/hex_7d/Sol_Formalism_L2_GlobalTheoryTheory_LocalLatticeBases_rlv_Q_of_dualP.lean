-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_Q_of_dualP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:24:12.836347+00:00
-- url     : https://prove2.me/submissions/ee1f40c1-c163-4a1d-8ed8-562fa73d899e

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Theorems.hex_44.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_dualQ
import Theorems.hex_8a.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_sig_sig
import Theorems.hex_25.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_coordFacts
import Theorems.hex_19.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_locP_mulLat_le
import Theorems.hex_bb.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E) (hgU : g ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hPd : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat (g : Matrix _ _ D.host.E) (Ld D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Ld D u i hi c)) :
    Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (mulLat (g : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (rlvQ Tf.atT v) (clsCrd D u i hi c) := by
  obtain ⟨hdd, hfg, hH⟩ := rlv_coordFacts (D := D) (u := u) i hi
  have hgU' : g⁻¹ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) := inv_mem hgU
  have hg1 : cT (sigD D : D.host.E →+* D.host.E) (g : Matrix _ _ D.host.E) * gramN D i hi * (g : Matrix _ _ D.host.E) =
      gramN D i hi := hgU
  have hg1' : cT (sigD D : D.host.E →+* D.host.E) ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) * gramN D i hi *
      ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) = gramN D i hi := hgU'
  have hPd' : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c)) ≤
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat (g : Matrix _ _ D.host.E)
        (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c2))) := hPd.ge
  have hPd'' : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat (g : Matrix _ _ D.host.E)
        (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c2))) ≤
      Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c)) := hPd.le
  apply le_antisymm
  · exact rlv_dualQ (sigD D) rlv_sig_sig (gramN D i hi) hH _ hg1 (Tf.atT.Pv v) (hfg c) (hdd c).le hPd'
  · have h1 : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c2)) ≤
        Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E)
          (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c))) := by
      have := rlv_locP_mulLat_le (Tf.atT.Pv v) ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) hPd''
      rwa [rlv_mulLat_inv] at this
    have h2 := rlv_dualQ (sigD D) rlv_sig_sig (gramN D i hi) hH _ hg1' (Tf.atT.Pv v) (hfg c2) (hdd c2).le h1
    have h3 := rlv_locP_mulLat_le (rlvQ Tf.atT v) (g : Matrix _ _ D.host.E) h2
    have e3 := rlv_mulLat_inv g⁻¹ (clsCrd D u i hi c)
    rw [inv_inv] at e3
    rw [e3] at h3
    exact h3
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
