-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.lenN_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:01.201372+00:00
-- url     : https://prove2.me/submissions/7b71c8b2-f616-4808-847d-82e7ab43660b

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_11.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_supp_of_not_mem
import Theorems.hex_5f.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_T_of_not_mem
import Theorems.hex_81.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenAt_eq_zero
import Theorems.hex_5b.hex_71.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_locLe_zero__b1982a83f853
import Theorems.hex_f3.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_itD_le
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hτ : TauNat L)
    (hoff : ∀ u w, w ∉ L.supp → (∀ u', D.what₂.places.resChar w ≠ (D.mem u').A.T) →
      DV.LocEq (D.plEq w) (L.NuLat u) (DV.MramL D u)) (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL}
    (hz : z ∉ SOf L) : (slopeLatticeData.lenAt z (itD L u) (L.NuLat u)).toNat = 0 := by
  rw [lenAt_eq_zero z _ _ ?_]
  · rfl
  intro y hy
  have hyM : y ∈ DV.MramL D u := itD_le L hτ u hy
  obtain ⟨w, rfl⟩ : ∃ w, z = plF D w := ⟨plB D z, (plF_plB D z).symm⟩
  have hw1 := not_supp_of_not_mem L hz
  have hw2 := not_T_of_not_mem L hz
  rw [plB_plF] at hw1 hw2
  exact locLe_zero' (hoff u w hw1 hw2).2 y hyM
end Formalism.L2.GlobalTheoryTheory.FamRec
