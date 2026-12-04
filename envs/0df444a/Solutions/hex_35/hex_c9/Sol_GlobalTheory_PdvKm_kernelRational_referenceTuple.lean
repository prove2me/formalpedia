-- Prove2me | solution 1 for GlobalTheory.PdvKm.kernelRational_referenceTuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:26.456514+00:00
-- url     : https://prove2.me/submissions/21015f50-f5ce-4888-8dc0-39f6f7cabbf4

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_10.hex_66.Thm_GlobalTheory_PdvKm_K_heq
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_2d.hex_ca.Thm_Formalism_MainNotions_OrbitPlaces_K_heq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
namespace GlobalTheory.PdvKm
theorem _root_.solution (D : D7) (T : TwForms D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (h : (D.fm u).KRat i) :
    (T.fm u D.what₂.mu0).KRat i := by
  intro x
  obtain ⟨y, hy⟩ := h ((T.eMu0 u i hi.le).symm x)
  refine ⟨T.eMu0 u (i + 1) hi y, ?_⟩
  have e1 := T.eMu0_emb u (i + 1) hi y
  have e2 := T.eMu0_emb u i hi.le ((T.eMu0 u i hi.le).symm x)
  rw [LinearEquiv.apply_symm_apply] at e2
  exact eq_of_heq (e1.trans ((heq_of_eq hy).trans (K_heq (D.memberColumns_twistedChain_base u) i e2).symm))
end GlobalTheory.PdvKm
