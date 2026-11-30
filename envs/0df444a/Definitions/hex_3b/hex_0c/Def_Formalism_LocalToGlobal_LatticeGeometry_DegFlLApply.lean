-- Prove2me | Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
-- name    : Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:58:02.577794+00:00
-- url     : https://prove2.me/theorems/3b0c0ece-0093-596f-a495-2d4091b15733
-- title:
--   Deg Fl LApply
-- statement:
--   Definitions and structural lemmas for Deg Fl LApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/DegFlLApply.lean

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_3e.hex_6a.Thm_Formalism_BasicNotions_finite_places_over
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
namespace Formalism.L2.Geo
structure Dat (D : D7) (Lev : Type) where
  S : letI := D.host.cmStar; HSpace D.host.E
  κ : Lev
  j : ℕ
  two_le : letI := D.host.cmStar; 2 ≤ S.rank
  sigOK : letI := D.host.cmStar; S.SigOK
  j_le : letI := D.host.cmStar; j ≤ S.rank
  hsig : letI := D.host.cmStar; ∀ τ : D.what₂.Tau, S.sig (DV.tauEmb D τ) = (j, S.rank - j)
namespace Dat
variable {D : D7} {Lev : Type} (w : Dat D Lev)
def N : ℕ := letI := D.host.cmStar; w.S.rank
def Indef : Prop := 1 ≤ w.j ∧ w.j < w.N
def Defin : Prop := w.j = w.N
end Dat
def jcl (D : D7) (j : ℕ) : ℕ := max 1 (min j D.R.m)
theorem one_le_jcl (D : D7) (j : ℕ) : 1 ≤ jcl D j := le_max_left _ _
theorem jcl_le (D : D7) (j : ℕ) : jcl D j ≤ D.R.m := by
  have := D.R.two_le_m
  unfold jcl; omega
theorem sigW_sum (D : D7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : (D.R.sigW j).1 + (D.R.sigW j).2 = D.R.r := by
  have := D.R.m_add_three_le_k
  simp only [Ranks.sigW, Ranks.r]; omega
theorem two_le_r (D : D7) : 2 ≤ D.R.r := by
  have := D.R.m_add_three_le_k; have := D.R.two_le_m
  unfold Ranks.r; omega
def datW (D : D7) {Lev : Type} (κ : Lev) (j : ℕ) : Dat D Lev :=
  letI := D.host.cmStar
  { S := D.sp.W (jcl D j)
    κ := κ
    j := (D.R.sigW (jcl D j)).1
    two_le := by
      rw [D.sp.W_rank _ (one_le_jcl D j) (jcl_le D j)]; exact two_le_r D
    sigOK := D.sp.W_sig _
    j_le := by
      rw [D.sp.W_rank _ (one_le_jcl D j) (jcl_le D j)]
      have := sigW_sum D (one_le_jcl D j) (jcl_le D j); omega
    hsig := fun τ => by
      rw [D.sp.W_sigval _ (one_le_jcl D j) (jcl_le D j), D.sp.W_rank _ (one_le_jcl D j) (jcl_le D j)]
      have := sigW_sum D (one_le_jcl D j) (jcl_le D j)
      ext
      · rfl
      · simp only; omega }
def degFlL (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ :=
  ((-1 : ℝ) ^ Formalism.DegreeFormula.dimFl ι N) • ∑ σ : ι → Equiv.Perm (Fin N),
    (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) • MvPolynomial.lcoeff ℝ (Formalism.DegreeFormula.permExp σ)
def chernOf (Tau : Type) [Fintype Tau] (N : ℕ) (vol : ℝ) : MvPolynomial (DV.Rt Tau N) ℝ →ₗ[ℝ] ℝ := by
  classical exact vol • degFlL Tau N
def orbR {ι : Type} [Fintype ι] {p q : ℕ} (Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ))
    (z z' : Formalism.DegreeFormula.DomI ι p q) : Prop :=
  ∃ γ ∈ Γ, Formalism.DegreeFormula.moebI γ (z : ι → Matrix (Fin p) (Fin q) ℂ) = z'
def XCc (ι : Type) [Fintype ι] (p q : ℕ) (Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)) : Type :=
  Quot (orbR Γ)
def PlL (D : D7) (p : ℕ) : Type :=
  {v : HeightOneSpectrum (𝓞 D.what₂.LL) // ((p : ℕ) : 𝓞 D.what₂.LL) ∈ v.asIdeal}
def wtL (D : D7) (p : ℕ) (v : PlL D p) : ℝ :=
  (eWL D.what₂.LL v.1 : ℝ) * Real.log (Ideal.absNorm v.1.asIdeal : ℝ) /
    (Real.log (p : ℝ) * (Module.finrank ℚ D.what₂.LL : ℝ))
def finPl (D : D7) (p : ℕ) [hp : Fact p.Prime] : Fintype (PlL D p) :=
  Fintype.subtype (finite_places_over (K := D.what₂.LL) p hp.out).choose
    (finite_places_over (K := D.what₂.LL) p hp.out).choose_spec
end Formalism.L2.Geo


