-- Prove2me | solution 2 for Formalism.L2.DIV.division_height_bound_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:23.521513+00:00
-- url     : https://prove2.me/submissions/e4d9f49d-bf9b-4186-90ab-99f7e249d859

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Theorems.hex_b8.hex_d3.Thm_Formalism_L2_DIV_colInX_ok
import Theorems.hex_72.hex_5c.Thm_Formalism_L2_DIV_colInX_typesSep
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d7.hex_03.Thm_Formalism_L2_DIV_division_height_bound
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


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
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok) (v0 : InfinitePlace X.K)
  (TU : Finset (Tup X.F X.E X.K S)) (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
open Formalism.L2.Col
namespace Formalism.L2.DIV
theorem _root_.solution (hH : ColHyp W Ch sel v0 TU Xg S0)
    (P0 : Subgroup (Col.G0 X.E Pr.vGs R.r)) (ψ0 : P0 →* X.Kˣ) (P1 : Subgroup (Col.G0 X.E Pr.vGs R.r)) (ψ1 : P1 →* X.Kˣ)
    {P : LevFam X.E X.K R.r Pr.vGs} {m2 : ℕ} {Gc : ChGlob X R.m}
    {Sg : Set ℕ} (mu : (colInX W Ch sel hX v0 TU Xg S0).fam.base.Tup → Tup X.F X.E X.K Sg) (cst : ∀ t, LocCst X (rowSG Pr sel (mu t)))
    (L : ∀ t, ChIdx X Pr R (QE sel (mu t : Chr X.F X.E X.K))) (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) Gc m2)
    (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word) (b : ∀ t, Mem → (L t).β (m2 + 1))
    (hY : ∀ t x, YbHyp (R := R) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (Ak : ∀ t x, ChKer W Ch sel (mu t) (cst t) (L t) P (wd x) m2 (b t x) (hY t x))
    (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok) (hE : ∀ x, (evGSD W Ch sel (mu (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0) P (wd x)).Ok)
    (ev : ∀ (Zs : DefSub (colInX W Ch sel hX v0 TU Xg S0).fam.amb) t, (Fin (((colInX W Ch sel hX v0 TU Xg S0).side P1 ψ1 Zs).nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P)
    (Sp : ∀ Zs : DefSub (colInX W Ch sel hX v0 TU Xg S0).fam.amb, SPer (colFace hX ((colInX W Ch sel hX v0 TU Xg S0).side P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY Ak hF (ev Zs)))
    (Zsc : DefSub (colInX W Ch sel hX v0 TU Xg S0).fam.amb → IndefScale (colInX W Ch sel hX v0 TU Xg S0).fam.base) (C CH : ℝ)
    (Pk : IndefPkg (colInX W Ch sel hX v0 TU Xg S0).fam.amb
      (faceOf (colInX W Ch sel hX v0 TU Xg S0) P0 ψ0 P1 ψ1 (fun Zs => colFace hX ((colInX W Ch sel hX v0 TU Xg S0).side P1 ψ1 Zs) Xg mu cst L hL hP Mem wd b hY Ak hF (ev Zs)) Sp Zsc) C CH)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (Rn : RecNums (colInX W Ch sel hX v0 TU Xg S0).fam.base.J Pl) (x : Mem)
    (Nu : Submodule (𝓞 X.K) (Fin (ramDim W Ch hX (wd x)) → X.K)) (sg : HeightOneSpectrum (𝓞 X.K) → ℝ)
    (I : DivInputs Pk.core Rn x Nu sg)
    (hQ : ChainTie I.ch (memQ (A := Ak) (hF := hF) hE (x := x))) (h0 : FirstCols hE hQ) (hPL : LastPer hE hQ) :
    DivClauses Pk.core Rn x Nu sg ∧
      (∀ y : Fin (I.ch.c 0) → X.K,
        hQ.coL ((chainMat I.ch.Kj ⟨(memQ (A := Ak) (hF := hF) hE (x := x)).n + 1, by have := hQ.hmm; omega⟩).mulVec y) =
          colC (Ak (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0 x) (hF (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0 x) (hL (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0)
            (colOfCoord W Ch hX (wd x) fun i => y (Fin.cast I.ch.c0.symm i))) ∧
      ∀ (φ : Fin (ramDim W Ch hX (wd x)) → X.K) (F : Fin (((colInX W Ch sel hX v0 TU Xg S0).side P1 ψ1 Pk.Zs).nV (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0) → X.K),
        I.ch.PtL ((chainMat I.ch.Kj (Fin.last I.ch.mm)).mulVec fun i => φ (Fin.cast I.ch.c0 i)) F =
          colPerL (hP (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0) Xg (wd x) (ev Pk.Zs (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0)
            (colC (Ak (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0 x) (hF (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0 x) (hL (colInX W Ch sel hX v0 TU Xg S0).fam.base.μ0) (colOfCoord W Ch hX (wd x) φ)) F := by
  haveI := hX.cplxK
  exact division_height_bound (colInX W Ch sel hX v0 TU Xg S0) (colInX_ok W Ch sel hX v0 TU Xg S0 hH)
    (colInX_typesSep W Ch sel hX v0 TU Xg S0) P0 ψ0 P1 ψ1 hX Xg mu cst L hL hP Mem wd b hY Ak hF hE ev Sp Zsc C CH Pk
    Rn x Nu sg I hQ h0 hPL
end Formalism.L2.DIV
