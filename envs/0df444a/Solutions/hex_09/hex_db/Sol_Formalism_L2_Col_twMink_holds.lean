-- Prove2me | solution 1 for Formalism.L2.Col.twMink_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:59:03.250719+00:00
-- url     : https://prove2.me/submissions/b25767b7-c9c2-4b5e-a1de-ee1db59afcc6

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_0d.hex_51.Thm_Formalism_L2_Col_rec_N_mono
import Theorems.hex_d5.hex_f8.Thm_Formalism_L2_Col_rec_frm_stab_card_dvd
import Theorems.hex_53.hex_ca.Thm_Formalism_BasicNotions_minkM_dvd_minkM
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (G : ChainGlob W σ₀) : TwMink G := by
  classical
  unfold TwMink twDGam
  refine Finset.lcm_dvd fun a _ => Finset.lcm_dvd fun u _ => Finset.lcm_dvd fun j hj => ?_
  have hj' : j ≤ R.m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  unfold famLcm
  refine Finset.lcm_dvd fun c _ => ?_
  have hc := rec_frm_stab_card_dvd (colValF W G.sel (G.mu a) u j) ((G.L a).levG j c.1) ((G.L a).levQ j c.1) hX
    (G.twOk a u j c.1) ((((chF W G.sel (G.mu a) (G.L a) u j).mem c.1)).outSec.rep c.2)
  exact hc.trans (minkM_dvd_minkM (Nat.mul_le_mul_left _ (rec_N_mono R hj')))
end Formalism.L2.Col
