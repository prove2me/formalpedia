-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.inf_coT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:19:21.599775+00:00
-- url     : https://prove2.me/submissions/939abd98-db89-4334-8912-1a95a041bf3c

import Definitions.hex_45.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllCancelInv
import Definitions.hex_64.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GramNDetNe
import Definitions.hex_a1.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
import Theorems.hex_b0.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_oc_on
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_normTie_at
import Theorems.hex_ea.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_termN_indep
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_termN_oc
import Theorems.hex_c3.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_coT_term
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (B : ColBase D u)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (hB : B.rho = rhoC D) (hst : ∀ c, Subsingleton ((D.mem u).C.stab 0 c))
    (hne : Nonempty ((D.mem u).C.cls 0)) :
    ∀ (v : InfinitePlace D.what₂.LL) x,
      (Formalism.HermitianLatticesTheory.majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v x x).re =
        ∑ c, (Formalism.MainNotions.flipTwoThree.nfAll ((D.fm u).lam 0)
          (Formalism.MainNotions.flipTwoThree.actAll ((D.fm u).lam 0) (fun τ => Matrix.reindex (B.eQ c τ) (B.eQ c τ) ((B.Q c τ).X v)⁻¹)
            (MvPolynomial.map v.embedding (coT T (gC B) x c)))
          (Formalism.MainNotions.flipTwoThree.actAll ((D.fm u).lam 0) (fun τ => Matrix.reindex (B.eQ c τ) (B.eQ c τ) ((B.Q c τ).X v)⁻¹)
            (MvPolynomial.map v.embedding (coT T (gC B) x c)))).re := by
  intro v x
  obtain ⟨c0⟩ := hne
  rw [normTie_at T v x (oc B v c0) (oc_on B hB v c0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coT_term, ← termN_oc T B hst v x c]
  exact termN_indep T hst v x c _ _ (oc_on B hB v c0) (oc_on B hB v c)
end Formalism.L2.GlobalTheoryTheory.ColValS
