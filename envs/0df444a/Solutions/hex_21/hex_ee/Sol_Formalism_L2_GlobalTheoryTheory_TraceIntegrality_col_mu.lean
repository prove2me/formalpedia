-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.col_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:54:48.017907+00:00
-- url     : https://prove2.me/submissions/5336f58b-234b-4186-abc5-7d542722006d

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_42.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gram_lattice_block_diagonal
import Theorems.hex_66.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detAll_pow
import Theorems.hex_b4.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_exists_locBasis
import Theorems.hex_fb.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_invFr_det
import Theorems.hex_09.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localization_eq_of_locBasis
import Theorems.hex_e2.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localization_lattice_eq
import Theorems.hex_c7.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mu_sum_functor
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
include hTV
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (Z : ZBasis ((D.fm u).lam 0)) [Nonempty Z.J0] :
    ((Fintype.card Z.J0 : ℝ) * Fintype.card ((D.mem u).C.cls 0)) * ((D.fm u).lat 0).mu =
      -((Fintype.card ((D.mem u).C.cls 0) : ℝ) * Real.log (gramZ ((D.fm u).lam 0) Z).det) +
        ∑ c, ∑ τ, ((wsum ((D.fm u).lam 0 τ) * (Fintype.card Z.J0 : ℤ) : ℤ) : ℝ) * (CV.Q c τ).mu := by
  classical
  have := CV.ne
  have hex : ∀ (p : FinPl D.what₂.LL) c τ, ∃ γ, LocBasis D (D.plEq.symm (toH p)) (CV.Q c τ) (CV.eQ c τ) γ :=
    fun p c τ => exists_locBasis _ _ (CV.Q_good c τ) _
  choose γ hγ using hex
  let gG : FinPl D.what₂.LL → (D.mem u).C.cls 0 → D.what₂.Tau → GL (Fin (D.R.N 0)) D.what₂.LL :=
    fun p c τ => brpGL D.what₂.LL (γ p c τ) (hγ p c τ).1
  have hw : ∀ p : FinPl D.what₂.LL, D.plEq (D.plEq.symm (toH p)) = toH p := fun p => D.plEq.apply_symm_apply _
  have hfrK : Module.finrank D.what₂.LL (VV D.what₂.LL ((D.fm u).lam 0)) = Fintype.card Z.J0 :=
    Module.finrank_eq_card_basis (Z.basis D.what₂.LL)
  have hfrC : Module.finrank ℂ (VV ℂ ((D.fm u).lam 0)) = Fintype.card Z.J0 := Module.finrank_eq_card_basis (Z.basis ℂ)
  exact mu_sum_functor ((D.fm u).lat 0) ((D.fm u).lat_good 0) (coE CV hTV) (Z.basis D.what₂.LL) CV.Q CV.Q_good (D.R.N 0)
    (rank_zero_pos D) CV.eQ (fun τ => wsum ((D.fm u).lam 0 τ) * (Fintype.card Z.J0 : ℤ))
    (fun p c τ => γ p c τ) (fun p c τ => (hγ p c τ).1.ne_zero)
    (fun p c τ => by
      have := localization_eq_of_locBasis _ _ _ _ (hγ p c τ)
      rwa [hw p] at this)
    (fun p c => rhoK ((D.fm u).lam 0) (gG p c))
    (fun p c => by
      have := detAll_pow D.what₂.LL ((D.fm u).lam 0) (gG p c)
      rw [hfrK] at this
      exact this)
    (fun p => by
      have := localization_lattice_eq CV hTV Z (D.plEq.symm (toH p)) (gG p) (fun c τ => hγ p c τ)
      rwa [hw p] at this)
    (gramZ ((D.fm u).lam 0) Z)
    (fun v c => LinearMap.toMatrix (Z.basis ℂ) (Z.basis ℂ) (rhoK ((D.fm u).lam 0) (invFr CV v c)))
    (fun v c => by
      rw [LinearMap.det_toMatrix, detAll_pow ℂ ((D.fm u).lam 0) (invFr CV v c), hfrC]
      exact Finset.prod_congr rfl fun τ _ => by rw [invFr_det])
    (fun v i i' c c' => gram_lattice_block_diagonal CV hTV Z v i i' c c')
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
