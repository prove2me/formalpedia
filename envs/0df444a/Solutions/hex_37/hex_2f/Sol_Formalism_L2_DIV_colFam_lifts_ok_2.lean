-- Prove2me | solution 2 for Formalism.L2.DIV.colFam_lifts_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:38:37.651602+00:00
-- url     : https://prove2.me/submissions/f0997e73-6b56-4c5f-8822-a0256c2f2f9a

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Theorems.hex_2f.hex_c3.Thm_Formalism_L2_DIV_heckeCSD_comm
import Theorems.hex_c1.hex_26.Thm_Formalism_L2_DIV_heckeCSD_split
import Theorems.hex_ae.hex_7d.Thm_Formalism_L2_DIV_heckeCSD_comm_trRep
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_fe.hex_01.Thm_Formalism_L2_Col_CSDRat_H_mem
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_86.hex_f5.Thm_Formalism_L2_Col_MtKCSD_good
import Theorems.hex_c2.hex_65.Thm_Formalism_L2_Col_MtKCSD_rat
import Theorems.hex_cd.hex_57.Thm_Formalism_L2_Col_SplitOff_q_ne_zero
import Theorems.hex_f4.hex_2f.Thm_Formalism_L2_Col_blockOk_firstValA
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_3c.hex_08.Thm_Formalism_L2_Col_mtK_rat
import Theorems.hex_45.hex_a8.Thm_Formalism_L2_Col_unipotentActionClassSum_good
import Theorems.hex_5e.hex_bf.Thm_Formalism_L2_Col_unipotentActionClassSum_rational
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_db.hex_76.Thm_Formalism_L2_DIV_actRat
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
variable (hX : X.Ok) (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
namespace Formalism.L2.DIV
theorem _root_.solution (commL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeComm (liftPts W Ch sel τ.1 (j.1 + 1)) S0)
    (splitL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeFieldsIn (liftPts W Ch sel τ.1 (j.1 + 1)) S0)
    (j : Fin R.m) (τ : TupF TU) :
    ((colFam W Ch sel hX v0 TU Xg S0 xiVal).L j τ).Ok 1 where
  good := Col.MtKCSD_good W Ch sel τ.1 hX (j.1 + 1) _
  hrat := Col.CSDRat.H_mem _ (Col.MtKCSD_rat W Ch sel τ.1 hX (j.1 + 1) _)
    (Col.csd_hasRatBasis _ (Col.MtKCSD_rat W Ch sel τ.1 hX (j.1 + 1) _))
  hpos := fun v => (Col.mtK_rat W Ch sel τ.1 hX (j.1 + 1)).posH _ v
  act := Col.unipotentActionClassSum_good W Ch sel τ.1 hX (j.1 + 1) _
  actRat := Col.unipotentActionClassSum_rational W Ch sel τ.1 hX (j.1 + 1) _
  comm := heckeCSD_comm _ _ _ _ _ (commL j τ)
  split := heckeCSD_split _ _ _ _ _ (splitL j τ)
  opG := fun i g => heckeCSD_comm_trRep _ _ _ _ _ _ _ i g
  blocks := Col.blockOk_firstValA (fun (P : ↥(offSub ∅ Pr.vGs (Col.rowSG Pr sel τ.1) S0)) =>
      Ch.muVal j P.1.1 * xiVal τ.1 P.1.1) (fun P => Ch.etaVal P.1.1) (q := fun P => Col.SplitOff.q P.1) R.r
    R.t_odd.pos (fun P => Col.SplitOff.q_ne_zero P.1)
  q_pos := fun P => Nat.pos_of_ne_zero (Col.SplitOff.q_ne_zero P.1)
  pl_inj := Subtype.val_injective
end Formalism.L2.DIV
