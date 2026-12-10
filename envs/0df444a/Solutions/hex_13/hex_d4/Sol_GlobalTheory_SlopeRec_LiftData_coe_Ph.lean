-- Prove2me | solution 1 for GlobalTheory.SlopeRec.LiftData.coe_Ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:31.61252+00:00
-- url     : https://prove2.me/submissions/b4dfc4c5-631a-4ede-915e-206eb752a9c1

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_f4.hex_ca.Thm_GlobalTheory_SlopeRec_coe_restrictOr
import Theorems.hex_2d.hex_b4.Thm_GlobalTheory_SlopeRec_levPh_mem_cuspW
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_AllWt_even_wtOf
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_SlopeRec_thetaExp_kap
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
open GlobalTheory.SlopeRec.LiftData
variable {T : CoreJ D} {i : Fin D.R.m} (Y : LiftData T i)
namespace GlobalTheory.SlopeRec.LiftData
theorem _root_.solution (hK : KeepsCusp Y.U (gKap T.Q ((i : ℕ) + 1))) (hK' : KeepsCusp Y.U (gTw T.Q ((i : ℕ) + 1)))
    (f : Y.V (gKapMinus T.Q ((i : ℕ) + 1))) (h : Y.Hb) :
    (Y.Ph f h : Rul Y.Xo Y.c) =
      levTr Y.Xo Y.c Y.Hb (chiHR Y.fr Y.ψ) ((f : Rul Y.Xo Y.c) * pull Y.Xo Y.c h (Y.u₀ : Rul Y.Xo Y.c)) := by
  refine coe_restrictOr (φ := LinearMap.proj h ∘ₗ levPh Y.Xo Y.c Y.Hb (chiHR Y.fr Y.ψ) Y.u₀) (fun x hx => ?_) f
  have e := thetaExp_kap (Dw := T.Q.Dw ((i : ℕ) + 1)) ((i : ℕ) + 1)
  have := levPh_mem_cuspW (G := gKapMinus T.Q ((i : ℕ) + 1)) (G' := gTw T.Q ((i : ℕ) + 1)) (even_wtOf _ _)
    (even_wtOf _ _) (e ▸ hK) hK' (chiHR Y.fr Y.ψ) Y.u₀.2 hx h
  rwa [e] at this
end GlobalTheory.SlopeRec.LiftData
