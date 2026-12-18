-- Prove2me | solution 1 for GlobalTheory.EqHalf.eqData_geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:28:43.727848+00:00
-- url     : https://prove2.me/submissions/6fb18b01-c77e-401b-bc1e-eb3aba0def5c

import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_c6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverChartsHeightStatement
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeBoundStatement
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeComparisonStatement
import Definitions.hex_ac.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeVanishingStatement
import Definitions.hex_8c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeIntegralityStatement
import Definitions.hex_54.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeSumStatement
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmLatticeEmbeddingData
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_96.hex_6b.Thm_GlobalTheory_EigenSplit_nonempty_basis
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_EqHalf_chiAct_adj
import Theorems.hex_fb.hex_48.Thm_GlobalTheory_EqHalf_isUnit_det_dualForm
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_EqHalf_mem_cmSet_iff
import Theorems.hex_63.hex_9d.Thm_GlobalTheory_EqHalf_nonempty_basis
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_T_exists_cover_charts_height
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_T_local_height_prime_bound
import Theorems.hex_21.hex_e8.Thm_GlobalTheory_T_local_height_prime_comparison
import Theorems.hex_6f.hex_a7.Thm_GlobalTheory_T_local_height_prime_integrality
import Theorems.hex_54.hex_77.Thm_GlobalTheory_T_local_height_prime_sum
import Theorems.hex_46.hex_de.Thm_GlobalTheory_T_local_height_prime_vanishing
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EqHalf
namespace GlobalTheory.EqHalf
theorem _root_.solution : Hypotheses2 → HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd →
    ∀ (D : D7) (O : Setup D), O.Core → ∀ (T : Finset ℕ) (R : ℝ), 2 ≤ R → ∀ p : ℕ, p.Prime → p ∈ T → ∀ c : O.s.Comp,
    ∃ (bar : 𝓞 D.host.E ≃+* 𝓞 D.host.E) (Φ : Set (D.host.E →+* D.what₂.LL))
      (β : Fin (D.R.f * O.N) → (D.host.E →+* D.what₂.LL))
      (ρ : 𝓞 D.host.E →+* Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ)
      (J : Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ),
      (∀ σ τ : D.host.E →+* D.what₂.LL, (∀ α : 𝓞 D.host.E, τ (α : D.host.E) = σ ((bar α : 𝓞 D.host.E) : D.host.E)) →
        (σ ∈ Φ ↔ τ ∉ Φ)) ∧ IsUnit J.det ∧ (∀ α, (ρ α).transpose * J = J * ρ (bar α)) ∧
      ∀ k : ℕ, EqData
        (fun i : Fin (D.R.f * O.N) => adlOf (O.Φ.C c) (O.met.hm c)
          (wholeSym (ArIn.ind T) (some R) (Sum.inl i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N))))
        (fun i : Fin (D.R.f * O.N) => adlOf (O.Φ.C c) (O.met.hm c)
          (eigSym O.S.Dw (ArIn.ind T) (some R) (Sum.inl i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N))))
        β (fun τ => if τ ∈ Φ then vDiff D.host.E p else 0) ρ J p k := by
  intro h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c
  obtain ⟨b⟩ := nonempty_basis O
  refine ⟨O.A.H.bar, cmSet O, fun l => letterEmb O l, chiAct O.S.Dw b, dualForm O.S.Dw b,
    fun σ τ h => mem_cmSet_iff O σ τ h, isUnit_det_dualForm O.S.Dw b, chiAct_adj O.S.Dw b, fun k => ?_⟩
  obtain ⟨V, W, Ch, U, H, T', hW, hcov, hT, hL, hL', hreg, hpt⟩ :=
    GlobalTheory.T.exists_cover_charts_height h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega)
  refine ⟨V, W, Ch, U, H, dgOf O c, T', hW, hcov, hT, hL, hL', fun a => ⟨hreg a, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv e y hy z yt hz hyt ha
    have hpv : (resP v).Prime := hv ▸ hp
    exact GlobalTheory.T.local_height_prime_bound h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega) v hpv e y Ch _ _ hv
      (hpt v hv e y hy z yt hz hyt hpv) a ha
  · intro v hv e y hy z yt hz hyt ha
    have hpv : (resP v).Prime := hv ▸ hp
    exact GlobalTheory.T.local_height_prime_comparison h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega) v hpv e y Ch _ _ hv
      (hpt v hv e y hy z yt hz hyt hpv) a ha
  · intro v hv e y hy z yt hz hyt a ha
    have hpv : (resP v).Prime := hv ▸ hp
    have hP := hpt v hv e y hy z yt hz hyt hpv
    exact ⟨GlobalTheory.T.local_height_prime_vanishing h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega) v hpv e y Ch _ _ hv hP k (by omega) a ha,
      fun a' ha' => GlobalTheory.T.local_height_prime_integrality h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega) v hpv e y Ch _ _ hv hP k
        (by omega) a a' ha ha'⟩
  · intro v hv e y hy z yt hz hyt a ha
    have hpv : (resP v).Prime := hv ▸ hp
    exact GlobalTheory.T.local_height_prime_sum h1 h2 h3 h4 h5 D O hO T R hR p hp hpT c b (k + 3) (by omega) v hpv e y Ch _ _ hv
      (hpt v hv e y hy z yt hz hyt hpv) k (by omega) a ha
end GlobalTheory.EqHalf
