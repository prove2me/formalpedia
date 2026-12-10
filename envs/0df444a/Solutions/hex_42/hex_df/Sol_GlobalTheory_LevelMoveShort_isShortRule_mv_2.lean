-- Prove2me | solution 2 for GlobalTheory.LevelMoveShort.isShortRule_mv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:18:42.554368+00:00
-- url     : https://prove2.me/submissions/58e1b3ef-5dd2-4866-87bf-7c527143b6bd

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Definitions.hex_1f.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeTransferRankOne
import Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortTranslate
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_TraceLattice_exists_isSeries
import Theorems.hex_d2.hex_6b.Thm_GlobalTheory_TraceLattice_mv_series
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory GlobalTheory.LevelMoveShort
open GlobalTheory.TraceLattice
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.LevelMoveShort
theorem _root_.solution {D : D7} (T : Full D) (hT : LawsFull T) {j : ℕ} (hj : InR D j) (hxi : TwistTrivialOnRational T j)
    {w : WeightFamilies.Wt D j} {n : ℕ} (hn : w.n = n) (hnV : n = D.R.nV)
    {γ : LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l} (hγ : DetOne γ)
    {Λ : GenLat D.host.E n} {N : ℕ} {P : MvPolynomial (LtN (T.Q.Dw j) n) T.Q.c.F} {x x' : Fin n → (T.Q.Dw j).La} {f : T.R j}
    (h1 : Λ.Unimod) (h2 : Λ.TrivAt (badN D)) (h3 : Λ.TrivAt (T.dδ j n).l₂.M) (h4 : Λ.LevOK N (T.dδ j n).l₂.M)
    (hP : P ∈ harmL (Dw := T.Q.Dw j) T.Q.c Λ (wtA w)) (hx : IsRightMul γ x' x) (ha : AdmX (l := T.Q.l) true x)
    (ha' : AdmX (l := T.Q.l) true x') (hs : f ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n)
    (hf : IsShortRule (T.Q.Xo j) T.Q.c (T.dδ j n) Λ N x P f) :
    IsShortRule (T.Q.Xo j) T.Q.c (T.dδ j n) Λ N x' P (mv T.toTop j γ f) := by
  subst hn
  have hd : decide (w.n = D.R.nV) = true := decide_eq_true hnV
  have hG : GoodDatum T.toTop j w Λ N P := ⟨h1, h2, h3, h4, hP⟩
  obtain ⟨f', hf'⟩ := exists_isSeries hT.sh hj hG (x := x') (hd ▸ ha')
  have e := mv_series T hT hj hxi (hnV ▸ Nat.le_add_right _ _) hγ hG hx ⟨hd ▸ ha, hs, hf⟩ hf'
  rw [e]
  exact hf'.2.2
end GlobalTheory.LevelMoveShort
