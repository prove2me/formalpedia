-- Prove2me | solution 1 for Formalism.L2.Pj.LiftModel.step5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:12:00.25853+00:00
-- url     : https://prove2.me/submissions/b37dfa9b-5fa1-4c00-b2a6-0db3ec3521cc

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Theorems.hex_6a.hex_ed.Thm_Formalism_L2_Pj_LiftModel_hd_pow_mem
import Theorems.hex_dd.hex_7d.Thm_Formalism_L2_Pj_LiftModel_ev_I
import Theorems.hex_e1.hex_20.Thm_P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF} {T : ℕ}
open Formalism.L2.Pj.LiftModel
variable (M : LiftModel G la y hs g0 T)
namespace Formalism.L2.Pj.LiftModel
theorem _root_.solution {r : M.Λ} (hr : r ∈ M.RG) (x : Lw (xplus X E hM) la G.w) {n : ℕ} (hx : M.ι x - r * M.e' ∈ M.I ^ n)
    (β : Idx D j G.N →₀ ℕ) (hβ : Finsupp.degree β < n) (ζ : PtsG G la) :
    0 ≤ nval (hs ζ).T.V 1 ((hs ζ).lift (hasse (xplus X E hM) la G.w β x)) := by
  have h1 := M.hd_pow_mem n hx β
  have h2 : M.hd β (M.ι x - r * M.e') ∈ M.I := Ideal.pow_le_self (by omega) h1
  have h3 := M.ev_I ζ h2
  rw [map_sub, M.hd_ι, M.hd_mul_e', map_sub, sub_eq_zero, map_mul] at h3
  have h4 := M.ev_ι ζ (hasse (xplus X E hM) la G.w β x)
  rw [h4] at h3
  rw [h3, nval_mul]
  exact add_nonneg (M.RG_int ζ _ (M.RG_hd β r hr)) (M.e'_int ζ)
end Formalism.L2.Pj.LiftModel
