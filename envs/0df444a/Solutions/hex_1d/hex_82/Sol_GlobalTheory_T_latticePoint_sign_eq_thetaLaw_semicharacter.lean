-- Prove2me | solution 1 for GlobalTheory.T.latticePoint_sign_eq_thetaLaw_semicharacter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:58:11.301939+00:00
-- url     : https://prove2.me/submissions/5287c27e-c478-47d4-aa7b-a0e150472c8a

import Mathlib
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_77.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacterStatement
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_FockCompare_RealChart_star_sqrtMinusD
import Theorems.hex_98.hex_39.Thm_GlobalTheory_FockCompare_tauE_star
import Theorems.hex_8a.hex_d1.Thm_GlobalTheory_FunObj_VecEx_isSelfDualC_colLat
import Theorems.hex_37.hex_8f.Thm_GlobalTheory_LatVac_symplO_finTens
import Theorems.hex_5d.hex_2e.Thm_GlobalTheory_NormSum_isIntegral_half_one_add
import Theorems.hex_4e.hex_b4.Thm_GlobalTheory_RatFinIso_symplOH_ratW_finRat_neg
import Theorems.hex_95.hex_1e.Thm_GlobalTheory_T_homSymplecticHalfForm_algebraic_laws_continuous
import Theorems.hex_a1.hex_82.Thm_GlobalTheory_T_rationalHomHermitianTraceForm_self_eq_frame_normSum
import Theorems.hex_fc.hex_9f.Thm_GlobalTheory_T_self_dual_lattice_pairing_dual
import Theorems.hex_f9.hex_fe.Thm_GlobalTheory_ThetaLawOF_torusHermitianForm_scaled_coordinate_eq
import Theorems.hex_4d.hex_db.Thm_GlobalTheory_ThetaSignLat_coord_entry
import Theorems.hex_87.hex_d4.Thm_GlobalTheory_ThetaSignLat_hRat_neg_neg
import Theorems.hex_c3.hex_16.Thm_GlobalTheory_ThetaSignLat_hRat_smul_left
import Theorems.hex_f7.hex_71.Thm_GlobalTheory_ThetaSignLat_psi_fin_rat
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_ThetaSignLat_semichar_value
import Theorems.hex_b9.hex_0a.Thm_GlobalTheory_ThetaSignLat_sign_of_exp
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_ThetaSignLat_trace_val
import Theorems.hex_10.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelDataX_xiR_facts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ThetaSignLat
variable {D : D7}
theorem hRat_frame : ∀ {D : D7} (S T : HSp D) (frS : GL (Fin S.rank) D.host.E) (frT : GL (Fin T.rank) D.host.E), Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frS.1 * S.gram * frS.1 = 1 → Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frT.1 * T.gram * frT.1 = 1 → ∀ v : Matrix (Fin T.rank) (Fin S.rank) D.host.E, GlobalTheory.LatVac.hRat S T v v = ∑ a, ∑ b, star (((frT⁻¹ : GL (Fin T.rank) D.host.E).1 * v * frS.1) a b) * ((frT⁻¹ : GL (Fin T.rank) D.host.E).1 * v * frS.1) a b := GlobalTheory.T.rationalHomHermitianTraceForm_self_eq_frame_normSum
end GlobalTheory.ThetaSignLat
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ThetaSignLat
variable {D : D7}
theorem sign_eq_alpha : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (frS : GL (Fin S.rank) D.host.E) (frT : GL (Fin T.rank) D.host.E), Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frS.1 * S.gram * frS.1 = 1 → Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frT.1 * T.gram * frT.1 = 1 → IsStdChar D ψ (-1) → ∀ δ : ℂ, δ ≠ 0 → ∀ v : Matrix (Fin T.rank) (Fin S.rank) D.host.E, GlobalTheory.VacUnique.finRat S T v ∈ latO S T (colLat frS : Set (Fin S.rank → D.host.E)) (colLat frT : Set (Fin T.rank → D.host.E)) (fun _ => True) → ∀ ε : ℂ, (∀ g : WO S T → ℂ, IsLatVac (heisO ψ S T) (latO S T (colLat frS : Set (Fin S.rank → D.host.E)) (colLat frT : Set (Fin T.rank → D.host.E)) (fun _ => True)) g → heisO ψ S T (GlobalTheory.VacUnique.finRat S T (-v)) g = ε • g) → ψ (-symplOH S T (ratW T S v) (GlobalTheory.VacUnique.finRat S T (-v))) * ε = Formalism.MainNotions.TaylorLogMetric.al D (Formalism.MainNotions.TaylorLogMetric.tor0 D D.host.ccK δ) (δ • (fun τ a b => ((GlobalTheory.FockPos.frAt frT τ)⁻¹ * Matrix.of (GlobalTheory.VacUnique.infRat S T v τ) * GlobalTheory.FockPos.frAt frS τ) a b)) := by
  intro D ψ S T frS frT hS hT hψ δ hδ v hv ε hε
  set L := latO S T (colLat frS : Set (Fin S.rank → D.host.E)) (colLat frT : Set (Fin T.rank → D.host.E))
    (fun _ => True) with hL
  have hSd := GlobalTheory.FunObj.VecEx.isSelfDualC_colLat S frS hS
  have hTd := GlobalTheory.FunObj.VecEx.isSelfDualC_colLat T frT hT
  set u : WO S T := GlobalTheory.VacUnique.finRat S T (-v) with hu
  have huL : u ∈ L := by
    rw [hu, map_neg]; exact L.neg_mem hv

  have hsq := D.host.sqd_sq
  let b : 𝓞 D.host.E := ⟨(1 + D.host.sqrtMinusD) / 2,
    GlobalTheory.NormSum.isIntegral_half_one_add D.host.d D.host.hyp.2.2.2.1 _ hsq⟩
  have hbv : (b : D.host.E) = (1 + D.host.sqrtMinusD) / 2 := rfl
  have h2s : star (2 : D.host.E) = 2 := by
    have := star_natCast (R := D.host.E) 2
    exact_mod_cast this
  have hbs : star (b : D.host.E) = 1 - (b : D.host.E) := by
    rw [hbv, star_div₀, star_add, star_one, h2s, GlobalTheory.FockCompare.RealChart.star_sqrtMinusD]
    ring
  have hb : (b : D.host.E) + star (b : D.host.E) = 1 := by rw [hbs]; ring
  obtain ⟨χ, hχ, hval⟩ := GlobalTheory.ThetaSignLat.semichar_value ψ S T (colLat frS) (colLat frT) hψ hSd hTd b hb
  obtain ⟨f1, -, f3, -⟩ := GlobalTheory.T.homSymplecticHalfForm_algebraic_laws_continuous D S T
  have hz : ∀ w : WO S T, symplOH S T 0 w = 0 := fun w => by
    have := f1 0 0 w
    rw [add_zero] at this
    exact left_eq_add.1 this
  have e1 : ∀ g : WO S T → ℂ, heisO ψ S T u g 0 = g u := fun g => by
    show ψ (symplOH S T 0 u) * g (0 + u) = g u
    rw [hz, AddChar.map_zero_eq_one, one_mul, zero_add]
  have e0 : χ 0 = 1 := by
    rw [hval 0 (zero_mem _)]
    have : ((0 : WO S T).map fun z => incA D (b : D.host.E) * z) = 0 := by
      funext i j; exact mul_zero _
    rw [this, f3, AddChar.map_zero_eq_one]
  have hεu : ε = χ u := by
    have := congrFun (hε χ hχ) 0
    rw [e1] at this
    rw [this, Pi.smul_apply, e0, smul_eq_mul, mul_one]
  have hpm : ε = 1 ∨ ε = -1 := by
    obtain ⟨ε', h1, h2⟩ := (GlobalTheory.T.self_dual_lattice_pairing_dual D ψ S T (colLat frS) (colLat frT) hψ hSd hTd).2.2 χ hχ u huL
    have := congrFun (h2 χ hχ) 0
    rw [e1, Pi.smul_apply, e0, smul_eq_mul, mul_one] at this
    rw [hεu, this]; exact h1

  set Y : Matrix (Fin T.rank) (Fin S.rank) D.host.E := (frT⁻¹ : GL (Fin T.rank) D.host.E).1 * v * frS.1 with hY
  set n : D.host.E := ∑ a, ∑ b, star (Y a b) * Y a b with hn
  have hns : star n = n := by
    rw [hn, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_mul', star_star, mul_comm]
  have hmap : (u.map fun z => incA D (b : D.host.E) * z) =
      GlobalTheory.LatVac.finTens 1 (Matrix.of fun i j => (b : D.host.E) * (-v) i j) := by
    funext i j
    show ((1 : AF D.host.F) ⊗ₜ[D.host.F] (b : D.host.E)) * (pairA D.host.F 0 1 ⊗ₜ[D.host.F] ((-v) i j)) =
      pairA D.host.F 0 1 ⊗ₜ[D.host.F] ((b : D.host.E) * (-v) i j)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hu' : u = GlobalTheory.LatVac.finTens 1 (-v) := rfl
  have hs : symplOH S T (u.map fun z => incA D (b : D.host.E) * z) u = pairA D.host.F 0
      (algebraMap D.host.F (Af D.host.F) (1 / 2 * Algebra.trace D.host.F D.host.E (D.host.xi0 * ((b : D.host.E) * n)))) := by
    rw [hmap, hu', symplOH, GlobalTheory.LatVac.symplO_finTens, hRat_smul_left, hRat_neg_neg,
      GlobalTheory.ThetaSignLat.hRat_frame S T frS frT hS hT v]
    refine Prod.ext (mul_zero _) ?_
    show algebraMap D.host.F (Af D.host.F) (1 / 2) * (1 * 1 * _) = _
    rw [one_mul, one_mul, ← RingHom.map_mul]
    rfl

  have hq := trace_val n (b : D.host.E) hns hbv
  have hχu : χ u = Complex.exp (2 * Real.pi * Complex.I * ∑ τ, tauE D τ
      ((1 / 2 * Algebra.trace D.host.F D.host.E (D.host.xi0 * ((b : D.host.E) * n)) : D.host.F) : D.host.E)) := by
    rw [hval u huL, hs, GlobalTheory.ThetaSignLat.psi_fin_rat ψ hψ]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∑ τ, tauE D τ n := ⟨_, rfl⟩
  have hsumq : ∑ τ, tauE D τ
      ((1 / 2 * Algebra.trace D.host.F D.host.E (D.host.xi0 * ((b : D.host.E) * n)) : D.host.F) : D.host.E) =
        -c / (2 * (Ideal.absNorm D.host.ccK : ℂ)) := by
    have : ∀ τ, tauE D τ
        ((1 / 2 * Algebra.trace D.host.F D.host.E (D.host.xi0 * ((b : D.host.E) * n)) : D.host.F) : D.host.E) =
          -(tauE D τ n) / (2 * (Ideal.absNorm D.host.ccK : ℂ)) := fun τ => by
      rw [hq, map_div₀, map_neg, map_mul, map_natCast, map_ofNat]
    rw [Finset.sum_congr rfl fun τ _ => this τ, ← Finset.sum_div, Finset.sum_neg_distrib, hc]
  have hcre : ((c.re : ℝ) : ℂ) = c := by
    have : starRingEnd ℂ c = c := by
      rw [hc, map_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← GlobalTheory.FockCompare.tauE_star, hns]
    exact Complex.conj_eq_iff_re.1 this
  obtain ⟨hxi, hN1, hd1⟩ := ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelDataX.xiR_facts D
  have hNC : (Ideal.absNorm D.host.ccK : ℂ) ≠ 0 := by
    have : Ideal.absNorm D.host.ccK ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero] at hN1; linarith
    exact_mod_cast this
  have hNR : (Ideal.absNorm D.host.ccK : ℝ) ≠ 0 := by linarith
  have hdR : Real.sqrt D.host.d ≠ 0 := by linarith
  have hεt : ε = Complex.exp (-(Real.pi : ℂ) * Complex.I * ((c.re / Ideal.absNorm D.host.ccK : ℝ) : ℂ)) := by
    rw [hεu, hχu, hsumq]
    congr 1
    push_cast
    rw [hcre]
    field_simp
  have hX : (fun τ a b => ((GlobalTheory.FockPos.frAt frT τ)⁻¹ * Matrix.of (GlobalTheory.VacUnique.infRat S T v τ) *
      GlobalTheory.FockPos.frAt frS τ) a b) = fun τ a b => tauE D τ (Y a b) := by
    funext τ a b
    rw [coord_entry]
    rfl
  have hsum : (∑ τ, ∑ a, ∑ b, tauE D τ (Y a b) * starRingEnd ℂ (tauE D τ (Y a b))) = c := by
    rw [hc]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, GlobalTheory.FockCompare.tauE_star, mul_comm]
  have h0 := GlobalTheory.RatFinIso.symplOH_ratW_finRat_neg S T v
  rw [← hu] at h0
  rw [h0, neg_zero, AddChar.map_zero_eq_one, one_mul, hX, Formalism.MainNotions.TaylorLogMetric.al, GlobalTheory.ThetaLawOF.torusHermitianForm_scaled_coordinate_eq hδ, hsum]
  have hre : Real.sqrt D.host.d / 2 * (2 * ((Formalism.L2.Pj.xiR D : ℝ) : ℂ) * c).re = c.re / Ideal.absNorm D.host.ccK := by
    rw [show (2 * ((Formalism.L2.Pj.xiR D : ℝ) : ℂ) * c) = ((2 * Formalism.L2.Pj.xiR D : ℝ) : ℂ) * c by push_cast; ring,
      Complex.re_ofReal_mul, hxi]
    field_simp
  rw [hre, hεt]
  exact (GlobalTheory.ThetaSignLat.sign_of_exp _ (by rw [← hεt]; exact hpm)).symm
end GlobalTheory.ThetaSignLat
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (frS : GL (Fin S.rank) D.host.E) (frT : GL (Fin T.rank) D.host.E), Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frS.1 * S.gram * frS.1 = 1 → Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frT.1 * T.gram * frT.1 = 1 → IsStdChar D ψ (-1) → ∀ δ : ℂ, δ ≠ 0 → ∀ v : Matrix (Fin T.rank) (Fin S.rank) D.host.E, GlobalTheory.VacUnique.finRat S T v ∈ latO S T (colLat frS : Set (Fin S.rank → D.host.E)) (colLat frT : Set (Fin T.rank → D.host.E)) (fun _ => True) → ∀ ε : ℂ, (∀ g : WO S T → ℂ, IsLatVac (heisO ψ S T) (latO S T (colLat frS : Set (Fin S.rank → D.host.E)) (colLat frT : Set (Fin T.rank → D.host.E)) (fun _ => True)) g → heisO ψ S T (GlobalTheory.VacUnique.finRat S T (-v)) g = ε • g) → ψ (-symplOH S T (ratW T S v) (GlobalTheory.VacUnique.finRat S T (-v))) * ε = Formalism.MainNotions.TaylorLogMetric.al D (Formalism.MainNotions.TaylorLogMetric.tor0 D D.host.ccK δ) (δ • (fun τ a b => ((GlobalTheory.FockPos.frAt frT τ)⁻¹ * Matrix.of (GlobalTheory.VacUnique.infRat S T v τ) * GlobalTheory.FockPos.frAt frS τ) a b)) := by
  first | exact @GlobalTheory.ThetaSignLat.sign_eq_alpha | exact GlobalTheory.ThetaSignLat.sign_eq_alpha | (intros; apply GlobalTheory.ThetaSignLat.sign_eq_alpha <;> assumption)
