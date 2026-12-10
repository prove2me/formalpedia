-- Prove2me | solution 1 for GlobalTheory.AdForm.CongAtIdem.adAt_toEAf_of_isIdemAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:48:48.361785+00:00
-- url     : https://prove2.me/submissions/885c4c39-1f06-4b20-96cd-f1591b368235

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_5c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfOfIsIdemSum
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7f.hex_d2.Thm_GlobalTheory_ChrOff_comp_idem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.CongAtIdem
variable {D : D7}
namespace GlobalTheory.AdForm.CongAtIdem
theorem _root_.solution {f : AE D} {P : HeightOneSpectrum (𝓞 D.host.E)}
    (hf : Formalism.L2.NTheta.IsIdemAt f P) : adAt D.host.F P (toEAf D f) = 1 := by
  let ι : Af D.host.F ⊗[D.host.F] D.host.E ≃+* FiniteAdeleRing (𝓞 D.host.E) D.host.E :=
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).toRingEquiv.trans (afIso D.host.F D.host.E)
  have h1 : ∀ x : D.host.E, ι ((1 : Af D.host.F) ⊗ₜ[D.host.F] x) =
      algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) x := fun x =>
    afIso_tmul_one D.host.F D.host.E x
  have h2 : ∀ y, y ∈ intAE D ↔ ∀ Q : HeightOneSpectrum (𝓞 D.host.E), Valued.v (ι y Q) ≤ 1 := fun y =>
    (GlobalTheory.IdemSupport.mem_intAE_iff y).trans (mem_rInt_iff D.host.F D.host.E _)
  exact GlobalTheory.ChrOff.comp_idem ι h1 h2 hf
end GlobalTheory.AdForm.CongAtIdem
