-- Prove2me | solution 1 for GlobalTheory.T.wachIntegralComplex_cocycle_class_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:08.012326+00:00
-- url     : https://prove2.me/submissions/a7e1b340-ae96-4705-a547-9023ad67731c

import Mathlib
import Definitions.hex_08.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFinite
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Theorems.hex_e8.hex_b6.Thm_GlobalTheory_CrisLoc_unit_of_root_aB
import Theorems.hex_cf.hex_5f.Thm_GlobalTheory_Cyc_Cont_bd_C
import Theorems.hex_3a.hex_4a.Thm_GlobalTheory_Cyc_Cont_bd_of_tendsto
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_Cyc_Cont_bd_phi_X
import Theorems.hex_e2.hex_4b.Thm_GlobalTheory_Cyc_Cont_bd_tau
import Theorems.hex_cd.hex_71.Thm_GlobalTheory_Cyc_Cont_continuation_abstract
import Theorems.hex_33.hex_a0.Thm_GlobalTheory_Cyc_Cont_ex_mul
import Theorems.hex_a9.hex_12.Thm_GlobalTheory_Cyc_Cont_inv_lt_one
import Theorems.hex_2b.hex_d0.Thm_GlobalTheory_Cyc_Cont_phi_X_const
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_Cyc_act_apply
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_Cyc_act_eq_gam
import Theorems.hex_12.hex_b7.Thm_GlobalTheory_Cyc_act_unique
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Cyc_exists_invariant_basis
import Theorems.hex_4a.hex_8d.Thm_GlobalTheory_Fon_gam_l
import Theorems.hex_03.hex_25.Thm_GlobalTheory_FrobIntegralCoeff_frobenius_integrality_coeff
import Theorems.hex_3c.hex_3b.Thm_GlobalTheory_HWL_BanachEval_exists_eval
import Theorems.hex_d9.hex_65.Thm_GlobalTheory_HWL_Cmp_OpenDisc_exists_disc
import Theorems.hex_c2.hex_7c.Thm_GlobalTheory_HWL_Cmp_chi_gam_pow_ne_one
import Theorems.hex_da.hex_cb.Thm_GlobalTheory_HWL_InvCont_conv_XX_pow_mul
import Theorems.hex_32.hex_ea.Thm_GlobalTheory_HWL_InvCont_conv_neg
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_HWL_InvCont_exists_logS_div
import Theorems.hex_c9.hex_01.Thm_GlobalTheory_HWL_InvCont_frob_relation
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_HWL_InvCont_logS_const
import Theorems.hex_8c.hex_25.Thm_GlobalTheory_HWL_InvCont_logS_deriv
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_16.hex_0c.Thm_GlobalTheory_HWL_InvCont_map_act
import Theorems.hex_9d.hex_58.Thm_GlobalTheory_HWL_InvCont_map_cyc
import Theorems.hex_93.hex_44.Thm_GlobalTheory_HWL_InvCont_mul_letter
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_HWL_InvCont_one_letter
import Theorems.hex_8b.hex_81.Thm_GlobalTheory_HWL_Letter_letter
import Theorems.hex_70.hex_de.Thm_GlobalTheory_HWL_LevExp_lev_isExp
import Theorems.hex_22.hex_5d.Thm_GlobalTheory_HWL_Ser_dvd_of_le_v
import Theorems.hex_60.hex_f5.Thm_GlobalTheory_HWL_Ser_evLaw_integers
import Theorems.hex_68.hex_0a.Thm_GlobalTheory_HWL_Ser_ev_gam
import Theorems.hex_1f.hex_d3.Thm_GlobalTheory_HWL_Ser_exists_padic_char
import Theorems.hex_94.hex_4c.Thm_GlobalTheory_HWL_Ser_ode_unique
import Theorems.hex_e3.hex_3b.Thm_GlobalTheory_HWLBeta_exists_beta
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_58.hex_a4.Thm_GlobalTheory_NL_FrobDenom_of_sand
import Theorems.hex_f9.hex_1a.Thm_GlobalTheory_NL_HerrComplexH1_herr_H1_description
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_NL_IntComplex_ring_part
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_a9.hex_8d.Thm_GlobalTheory_NL_N_basis_loc
import Theorems.hex_e3.hex_8a.Thm_GlobalTheory_NL_PoleCrys_exists_actions
import Theorems.hex_4c.hex_8d.Thm_GlobalTheory_NL_PoleCrys_isUnit_prod
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_NL_PoleCrys_mem_of_layers
import Theorems.hex_36.hex_39.Thm_GlobalTheory_NL_SandArb_sandwich
import Theorems.hex_70.hex_e9.Thm_GlobalTheory_NL_WCont_Bded_conv
import Theorems.hex_7f.hex_84.Thm_GlobalTheory_NL_WCont_Bded_mul
import Theorems.hex_26.hex_86.Thm_GlobalTheory_NL_WCont_Bded_pow
import Theorems.hex_75.hex_c5.Thm_GlobalTheory_NL_WCont_bded_C
import Theorems.hex_28.hex_c2.Thm_GlobalTheory_NL_WCont_bded_blk
import Theorems.hex_36.hex_9a.Thm_GlobalTheory_NL_WCont_bded_map
import Theorems.hex_eb.hex_5e.Thm_GlobalTheory_NL_WCont_blk_map
import Theorems.hex_c6.hex_81.Thm_GlobalTheory_NL_WCont_blk_mul
import Theorems.hex_7b.hex_60.Thm_GlobalTheory_NL_WCont_blk_one
import Theorems.hex_65.hex_59.Thm_GlobalTheory_NL_WCont_const_of_mem
import Theorems.hex_74.hex_23.Thm_GlobalTheory_NL_WCont_eq_C_of_fixed
import Theorems.hex_7d.hex_38.Thm_GlobalTheory_NL_WCont_isUnit_QQ
import Theorems.hex_3f.hex_73.Thm_GlobalTheory_NL_WCont_mulVec_letter
import Theorems.hex_78.hex_28.Thm_GlobalTheory_NL_WCont_prod_dvd
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_NL_WCont_tau_eq
import Theorems.hex_85.hex_2f.Thm_GlobalTheory_NL_ioW
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_RingIface_aB_algebraMap_padicInt
import Theorems.hex_c4.hex_ce.Thm_GlobalTheory_T_mem_wach_of_frobenius_gamma
import Theorems.hex_8e.hex_92.Thm_GlobalTheory_T_zg_formula_alt
import Theorems.hex_fb.hex_70.Thm_GlobalTheory_TiedMu_eps_ne_one
import Theorems.hex_01.hex_a7.Thm_GlobalTheory_TiedMu_zeta_pow
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_TrivCrys_isCrys_lat_of_trivial
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_b8.hex_c1.Thm_P2M_Formalism_BasicNotions_LocAinf___eq_8b20937612a8
import Theorems.hex_dc.hex_7a.Thm_P2M_GlobalTheory_Cyc_act_comm__09fab878fb9a
import Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
import Theorems.hex_0c.hex_ad.Thm_P2M_GlobalTheory_NL_WCont_let__pow_const_3a9872573b3a
import Theorems.hex_90.hex_d3.Thm_P2M_GlobalTheory_TorsionBoundCompare_ioE___27032ebbd787
import Theorems.hex_99.hex_9c.Thm_P2M_GlobalTheory_TorsionBoundCompare_ioE___8e398c9e3dbc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.FrobDenom
set_option maxHeartbeats 1000000
theorem main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (J : Multiset ℕ) (y : W.DD T), (J.map fun j => (W.φA ^ j) W.Q).prod • y ∈ W.N T → ∀ b : TW (RW LL) T, TWmap (φRW LL) T b - b = E.jD T y → ∀ m : ℕ, (∀ j ∈ J, j ≤ m) → ∃ a : ℕ, TensorProduct.map (LinearMap.mulLeft ↥(OL LL) (inclR LL (E.io (∏ j ∈ Finset.range (m + 1), (W.φA ^ j) W.X)) ^ a)) LinearMap.id b ∈ TAinf (inclR LL) T := by
  intro D HW F l _ K s LL h W E T hT J y hy b hb m hJ
  obtain ⟨m₀, hm₀, -⟩ := GlobalTheory.NL.SandArb.sandwich D HW F l K s LL h T hT
  have : Module.Free ↥(OL LL) ↥T.L.T := T.L.free
  have : Module.Finite ↥(OL LL) ↥T.L.T := Module.Finite.iff_fg.mpr T.L.fg
  exact of_sand E (GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.2.2.2.1
    (GlobalTheory.FrobIntegralCoeff.frobenius_integrality_coeff l LL) T
    (Module.Free.chooseBasis ↥(OL LL) ↥T.L.T) m₀ hm₀ J y hy b hb m hJ
end GlobalTheory.NL.FrobDenom
end
section
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
namespace GlobalTheory.Fon
section Series
end Series
end GlobalTheory.Fon
end
end
section
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
namespace GlobalTheory.Fon
section Series
end Series
end GlobalTheory.Fon
end
end
section
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
namespace GlobalTheory.Fon
section Series
variable (l : ℕ) (R : Type) [CommRing R]
variable {l} [Fact l.Prime] [Algebra ℤ_[l] R]
variable {R}
end Series
end GlobalTheory.Fon
end
end
section
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
namespace GlobalTheory.Fon
section Series
variable (l : ℕ) (R : Type) [CommRing R]
end Series
end GlobalTheory.Fon
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR}
    {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
    [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
    [Algebra Qp L] [TopologicalSpace L] {n : ℕ}
end Generic
end Holds
end GlobalTheory.NL
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR}
    {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
    [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
    [Algebra Qp L] [TopologicalSpace L] {n : ℕ}
omit [CharZero L] [Algebra ℚ L]
end Generic
end Holds
end GlobalTheory.NL
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end Generic
end GlobalTheory.NL
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR}
    {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
    [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
    [Algebra Qp L] [TopologicalSpace L] {n : ℕ}
end Generic
end Holds
end GlobalTheory.NL
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) (F : LocFon l P AI H)
  {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
end Holds
end GlobalTheory.NL
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) (F : LocFon l P AI H)
  {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
end Holds
end GlobalTheory.NL
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
namespace GlobalTheory.NL.PoleCrys
section Concrete
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l}
theorem exists_disc' (hT : LocTied l P AI) (h : Good K s LL) (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R)
    (hI : IoW I) {β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B} (hβ : IsBeta AI β) :
    ∃ D : Disc R (β.comp I.io.toRingHom) ((((l : ℚ_[l]) ^ s)⁻¹) • P.ιB P.tB)
        (algebraMap (Om l) P.R.BdR (P.ζQ s)),
      ∀ (p : ℕ) (w : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))), (∀ i, Conv (logS LL ^ p * w i)) →
        (D.t : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) ^ p * w ∈ D.C := by
  obtain ⟨J, hJ⟩ := GlobalTheory.HWL.BanachEval.exists_eval l P AI hT K s LL h Γ R I hI β hβ
  obtain ⟨Dc, hC, ht⟩ := GlobalTheory.HWL.Cmp.OpenDisc.exists_disc l P AI hT K s LL h Γ R I hI β hβ J hJ
    (GlobalTheory.HWL.LevExp.lev_isExp l P K s LL Γ R) (GlobalTheory.HWL.Letter.letter l P AI hT K s LL h Γ R I hI β hβ)
  exact ⟨Dc, fun p w hw => hC _ fun k => by rw [ht]; exact hw k⟩
end Concrete
end GlobalTheory.NL.PoleCrys
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
theorem block_relation {L κ : Type} [Field L] [Fintype κ] [DecidableEq κ] (γ φ : L⟦X⟧ →ₐ[L] L⟦X⟧)
    (G G' P P' : Matrix κ κ L⟦X⟧) (y z z' : κ → L⟦X⟧) (Q Λ T a b : L⟦X⟧) (m k : ℕ)
    (U U' V V' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) L⟦X⟧)
    (hU : ∀ c : κ ⊕ Unit → L⟦X⟧, (blk G z).mulVec (fun i => γ (c i)) = c →
      c = U.mulVec fun i => C (constantCoeff (c i)))
    (hUV : U * V = 1) (hUV' : U' * V' = 1) (hGU' : blk G' z' * U'.map γ = U') (hQ : IsUnit Q) (hΛ : IsUnit Λ)
    (hc : ∀ a, γ (φ a) = φ (γ a)) (hP : P * P' = Q ^ k • (1 : Matrix κ κ L⟦X⟧))
    (hGP : γ Q ^ m • (P * G'.map φ) = Q ^ m • (G * P.map γ))
    (hy : (Q ^ m * Λ) • G.mulVec (fun j => γ (y j)) - (Q ^ m * γ Λ) • y =
      (Λ * γ Λ) • (P.mulVec (fun j => φ (z' j)) - Q ^ m • z))
    (ha : Q ^ m * a * φ T = T) (hb : Λ * b = T) :
    ∃ B : Matrix (κ ⊕ Unit) (κ ⊕ Unit) L,
      blk (T • 1) 0 * U = blk (a • P) (b • y) * (blk (T • 1) 0 * U').map φ * B.map C := by
  obtain ⟨q, hq⟩ := hQ.exists_right_inv
  obtain ⟨e, he⟩ := hΛ.exists_right_inv
  have hqm : ∀ k : ℕ, Q ^ k * q ^ k = 1 := fun k => by rw [← mul_pow, hq, one_pow]
  have hγq : γ Q ^ m * γ q ^ m = 1 := by rw [← mul_pow, ← map_mul, hq, map_one, one_pow]
  have hγe : γ Λ * γ e = 1 := by rw [← map_mul, he, map_one]
  have hinv : (q ^ m • P) * ((Q ^ m * q ^ k) • P') = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, smul_smul,
      show q ^ m * (Q ^ m * q ^ k) * Q ^ k = (Q ^ m * q ^ m) * (Q ^ k * q ^ k) by ring, hqm, hqm, one_mul, one_smul]
  obtain ⟨-, B, -, hB, -⟩ := frob_relation γ φ (blk G z) (blk G' z') U U' V V' (blk (q ^ m • P) (e • y))
    (blk ((Q ^ m * q ^ k) • P') (-((Q ^ m * q ^ k) • P').mulVec (e • y))) 1 0 0 hU hUV hUV' hGU' isUnit_one hc
    (by rw [blk_mul, hinv, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, neg_add_cancel,
      blk_one, pow_zero, one_smul])
    (by
      rw [pow_zero, pow_zero, one_smul, one_smul, blk_map, blk_map, blk_mul, blk_mul]
      congr 1
      · ext1 i j
        have h := congrFun (congrFun hGP i) j
        have h1 : (G * (q ^ m • P).map γ) i j = γ q ^ m * (G * P.map γ) i j := by
          simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        rw [h1, Matrix.smul_mul]
        simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
        linear_combination (q ^ m * γ q ^ m) * h - (q ^ m * (P * G'.map φ) i j) * hγq +
          (γ q ^ m * (G * P.map γ) i j) * hqm m
      · funext i
        have h := congrFun hy i
        have h1 : G.mulVec (fun j => γ (e * y j)) i = γ e * G.mulVec (fun j => γ (y j)) i := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        simp only [Pi.add_apply, h1, Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h ⊢
        set g := G.mulVec (fun j => γ (y j)) i
        set f := P.mulVec (fun j => φ (z' j)) i
        have h3 : Q ^ m * (γ e * g - e * y i) = f - Q ^ m * z i := by
          linear_combination (e * γ e) * h - (Q ^ m * γ e * g - γ Λ * γ e * (f - Q ^ m * z i)) * he +
            (Q ^ m * e * y i + (f - Q ^ m * z i)) * hγe
        linear_combination (-q ^ m) * h3 + (γ e * g - e * y i + z i) * hqm m)
  refine ⟨B, ?_⟩
  simp only [add_zero, pow_zero, one_smul] at hB
  have h4 : blk (T • 1) 0 * blk (q ^ m • P) (e • y) = blk (a • P) (b • y) * (blk (T • (1 : Matrix κ κ L⟦X⟧)) 0).map φ := by
    have h5 : (T • (1 : Matrix κ κ L⟦X⟧)).map φ = φ T • 1 := by
      ext1 i j; by_cases hij : i = j <;> simp [hij]
    rw [blk_map, h5, blk_mul, blk_mul]
    congr 1
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
      congr 1
      linear_combination (-q ^ m) * ha + (a * φ T) * hqm m
    · funext i
      have h6 : (fun i => φ ((0 : κ → L⟦X⟧) i)) = 0 := funext fun _ => map_zero φ
      rw [h6, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (-e * y i) * hb + (b * y i) * he
  rw [Matrix.map_mul, ← mul_assoc, ← h4, mul_assoc, mul_assoc, ← mul_assoc _ (U'.map φ), ← hB]
end GlobalTheory.NL.WCont
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
theorem exists_basis_bd {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (u : ℤ_[l]ˣ) (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s)
    (hu : ‖(u : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ G : Matrix ι ι (↥(OL LL))⟦X⟧, G.map constantCoeff = 1 →
      ∃ U V : Matrix ι ι (↥LL.1)⟦X⟧, U * V = 1 ∧ U.map constantCoeff = 1 ∧
      G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)) * U.map (act l ↥LL.1 u) = U ∧
      (∀ c : ι → (↥LL.1)⟦X⟧, (G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1))).mulVec
        (fun i => act l ↥LL.1 u (c i)) = c → c = U.mulVec fun i => C (constantCoeff (c i))) ∧
      ∀ i j, ∃ c, Bd ρ c (U i j) := by
  have hρ : (0 : ℝ) < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hl.out.pos) _
  obtain ⟨ρ, h0, h1⟩ := exists_between (lt_min hρ one_pos)
  refine ⟨ρ, h0, h1.trans_le (min_le_right _ _), fun G hG => ?_⟩
  set e := Fintype.equivFin ι
  obtain ⟨U, V, hUV, hU0, hGU, hU, hc⟩ := exists_invariant_basis l LL s _ u hs h2 hu (G.submatrix e.symm e.symm)
    (by rw [← Matrix.submatrix_map, hG, Matrix.submatrix_one_equiv])
  refine ⟨U.submatrix e e, V.submatrix e e, ?_, ?_, ?_, fun c h => ?_, fun i j => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hUV, Matrix.submatrix_one_equiv]
  · rw [← Matrix.submatrix_map, hU0, Matrix.submatrix_one_equiv]
  · conv_rhs => rw [← hGU, ← Matrix.submatrix_mul_equiv _ _ _ e]
    simp [Matrix.submatrix_map]
  · have h' := hU (fun i => c (e.symm i)) (by
      funext i
      rw [← congrFun h (e.symm i)]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl)
    funext i
    have h3 := congrFun h' (e i)
    rw [e.symm_apply_apply] at h3
    rw [h3]
    exact (Fintype.sum_equiv e _ _ fun j => by simp).symm
  · exact bd_of_tendsto ((hc _ _).1 ρ h0 (h1.trans_le (min_le_left _ _)))
end GlobalTheory.NL.WCont
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
set_option maxHeartbeats 1000000
theorem letterwise (s r n m k : ℕ) [NeZero n] (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s) (u : ℤ_[l]ˣ)
    (hu : ‖(u : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) (J : Multiset ℕ) (Λ : (↥(OL LL))⟦X⟧)
    (hΛ : Λ = (J.map fun j => (phi l ↥(OL LL) ^ j) (QQ l ↥(OL LL) s)).prod)
    (G P P' : ZMod n → Matrix (Fin r) (Fin r) (↥(OL LL))⟦X⟧) (y z : ZMod n → Fin r → (↥(OL LL))⟦X⟧)
    (hG : ∀ i, (G i).map constantCoeff = 1) (hz : ∀ i j, constantCoeff (z i j) = 0)
    (hP : ∀ i, P i * P' i = QQ l ↥(OL LL) s ^ k • (1 : Matrix (Fin r) (Fin r) (↥(OL LL))⟦X⟧))
    (hGP : ∀ i, act l _ u (QQ l ↥(OL LL) s) ^ m • (P i * (G (i - 1)).map (phi l _)) =
      QQ l ↥(OL LL) s ^ m • (G i * (P i).map (act l _ u)))
    (hy : ∀ i, (QQ l ↥(OL LL) s ^ m * Λ) • (G i).mulVec (fun j => act l _ u (y i j)) -
      (QQ l ↥(OL LL) s ^ m * act l _ u Λ) • y i = (Λ * act l _ u Λ) •
        ((P i).mulVec (fun j => phi l _ (z (i - 1) j)) - QQ l ↥(OL LL) s ^ m • z i)) :
    ∃ w : ZMod n → Fin r → (↥LL.1)⟦X⟧, (∀ i j, constantCoeff (w i j) = 0) ∧
      (∀ i j, Conv (logS LL ^ (m + J.card) * w i j)) ∧
      ∀ i, ((G i).map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1))).mulVec (fun j => act l ↥LL.1 u (w i j)) - w i =
        fun j => PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (z i j) := by
  obtain ⟨τ, hτ⟩ := exists_logS_div (LL := LL) s
  obtain ⟨hΛu, b, hb, hbΛ⟩ := prod_dvd s hs τ hτ J
  rw [← hΛ] at hΛu hbΛ
  have hτb : Bded τ := bd_tau l LL s _ τ logS_const logS_deriv hτ
  have hQb : Bded (QQ l ↥LL.1 s) := map_QQ (l := l) (O := ↥(OL LL)) (L := ↥LL.1) s ▸ bded_map _
  obtain ⟨ρ, hρ, hρ1, hex⟩ := exists_basis_bd (LL := LL) (ι := Fin r ⊕ Unit) s u hs h2 hu
  choose U V hUV hU0 hGU hU hbd using fun i => hex (blk (G i) (z i)) (by
    rw [blk_map, hG, funext (hz i)]; exact blk_one)
  set ι : (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧ := PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) with hι
  simp only [blk_map] at hGU hU
  have hact : ∀ (x : ℤ_[l]) (a : (↥(OL LL))⟦X⟧), ι (act l _ x a) = act l _ x (ι a) := fun x a => map_act x a
  have hphi : ∀ (a : (↥(OL LL))⟦X⟧), ι (phi l _ a) = phi l _ (ι a) := fun a => map_act _ a
  have hQ : ι (QQ l _ s) = QQ l _ s := map_QQ s
  have hlast : ∀ i c, U i (Sum.inr ()) c = (1 : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (↥LL.1)⟦X⟧) (Sum.inr ()) c :=
    fun i c => by
      have h := congrFun (congrFun (hGU i) (Sum.inr ())) c
      have h0 := congrFun (congrFun (hU0 i) (Sum.inr ())) c
      rw [Matrix.map_apply] at h0
      rw [eq_C_of_fixed s u hs h2 hu (U i (Sum.inr ()) c) (by simpa [blk, Matrix.mul_apply] using h), h0,
        Matrix.one_apply, Matrix.one_apply]
      split_ifs
      exacts [map_one _, map_zero _]
  choose B hB using fun i => block_relation (act l ↥LL.1 u) (phi l ↥LL.1) ((G i).map ι) ((G (i - 1)).map ι)
    ((P i).map ι) ((P' i).map ι) (fun j => ι (y i j)) (fun j => ι (z i j)) (fun j => ι (z (i - 1) j))
    (QQ l ↥LL.1 s) (ι Λ) (τ ^ (m + J.card)) (QQ l ↥LL.1 s ^ J.card * C ((l : ↥LL.1)⁻¹) ^ (m + J.card))
    (b * τ ^ m) m k (U i) (U (i - 1)) (V i) (V (i - 1)) (hU i) (hUV i) (hUV (i - 1)) (hGU (i - 1))
    (isUnit_QQ s hs) hΛu (fun a => act_comm' l _ _ _ a)
    (by
      ext1 a c
      have h := congrArg ι (congrFun (congrFun (hP i) a) c)
      rw [← Matrix.map_mul, Matrix.map_apply, h, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, map_pow, hQ, Matrix.one_apply, Matrix.one_apply, apply_ite ι, map_one, map_zero])
    (by
      ext1 a c
      have h := congrArg ι (congrFun (congrFun (hGP i) a) c)
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, map_mul, map_pow, map_sum,
        hact, hphi, hQ] using h)
    (by
      funext a
      have h := congrArg ι (congrFun (hy i) a)
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul,
        map_pow, map_sum, map_sub, hact, hphi, hQ] using h)
    (by rw [← mul_assoc, ← pow_add, map_pow, ← mul_pow, ← mul_pow, tau_eq s hs τ hτ])
    (by rw [← mul_assoc, hbΛ, ← pow_add, add_comm])
  have hrow : ∀ i a c, (blk ((τ ^ (m + J.card)) • (1 : Matrix (Fin r) (Fin r) (↥LL.1)⟦X⟧)) 0 * U i) (Sum.inl a) c =
      τ ^ (m + J.card) * U i (Sum.inl a) c := fun i a c => by
    simp [blk, Matrix.mul_apply, Matrix.one_apply]
  have key := continuation_abstract (phi l ↥LL.1) (phi_X_const l _) _ (inv_lt_one l) (bd_phi_X l LL)
    (fun i : ZMod n => i - 1) _ _ _
    (fun x hx hx1 i a c => bded_blk _ _ (fun _ _ => ((hQb.pow _).mul ((bded_C _).pow _)).mul (bded_map _))
      (fun _ => (hb.mul (hτb.pow _)).mul (bded_map _)) a c x hx hx1)
    (fun x _ _ i a c => ⟨_, bd_C x _⟩) hB ρ hρ
    (fun i a c => by
      rcases a with a | a
      · rw [hrow]
        exact ex_mul hρ (hτb.pow _ ρ hρ hρ1) (hbd i _ _)
      · simpa [blk, Matrix.mul_apply] using hbd i (Sum.inr ()) c)
  refine ⟨fun i j => -U i (Sum.inl j) (Sum.inr ()), fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · have h0 := congrFun (congrFun (hU0 i) (Sum.inl j)) (Sum.inr ())
    rw [Matrix.map_apply, Matrix.one_apply_ne Sum.inl_ne_inr] at h0
    rw [map_neg, h0, neg_zero]
  · rw [mul_neg, ← hτ, mul_pow, mul_assoc, ← hrow]
    exact conv_neg (conv_XX_pow_mul s _ (Bded.conv fun x hx hx1 => key x hx hx1 i _ _))
  · funext j
    have h := congrFun (congrFun (hGU i) (Sum.inl j)) (Sum.inr ())
    simp only [blk, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Matrix.map_apply, PUnit.default_eq_unit, hlast, Matrix.one_apply_eq, map_one, mul_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply] at h
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, map_neg, mul_neg, Finset.sum_neg_distrib, Matrix.map_apply]
    linear_combination -h
end GlobalTheory.NL.WCont
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
set_option maxHeartbeats 1000000
theorem over_letters (s r n m k : ℕ) [NeZero n] (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s) (u : ℤ_[l]ˣ)
    (hu : ‖(u : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) (J : Multiset ℕ) (Q Λ : LetA ↥(OL LL) n)
    (hQ : Q = fun _ => QQ l ↥(OL LL) s) (hΛ : Λ = (J.map fun j => (letφ (phi l ↥(OL LL)) ^ j) Q).prod)
    (G P P' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n)) (y z : Fin r → LetA ↥(OL LL) n)
    (hG : ∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : LetA ↥(OL LL) n)})
    (hP : P * P' = Q ^ k • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n)))
    (hGP : letγ (act l ↥(OL LL) u) Q ^ m • (P * G.map (letφ (phi l ↥(OL LL)))) =
      Q ^ m • (G * P.map (letγ (act l ↥(OL LL) u))))
    (hz : ∀ j, z j ∈ Ideal.span {(letπ : LetA ↥(OL LL) n)})
    (hy : (Q ^ m * Λ) • G.mulVec (fun j => letγ (act l ↥(OL LL) u) (y j)) - (Q ^ m * letγ (act l ↥(OL LL) u) Λ) • y =
      (Λ * letγ (act l ↥(OL LL) u) Λ) • (P.mulVec (fun j => letφ (phi l ↥(OL LL)) (z j)) - Q ^ m • z)) :
    ∃ w : Fin r → LetA ↥LL.1 n, (∀ j i, constantCoeff (w j i) = 0) ∧
      (∀ j i, Conv (logS LL ^ (m + J.card) * w j i)) ∧
      (G.map toLL).mulVec (fun j i => act l ↥LL.1 u (w j i)) - w = fun j => toLL (z j) := by
  have hΛ' : Λ = fun _ => (J.map fun j => (phi l ↥(OL LL) ^ j) (QQ l ↥(OL LL) s)).prod := by
    rw [hΛ, hQ]
    simp only [letφ_pow_const]
    funext i
    rw [Pi.multiset_prod_apply, Multiset.map_map]
    rfl
  obtain ⟨w, h0, hc, hw⟩ := letterwise (LL := LL) s r n m k hs h2 u hu J _ rfl (fun i => G.map (· i))
    (fun i => P.map (· i)) (fun i => P'.map (· i)) (fun i j => y j i) (fun i j => z j i)
    (fun i => by
      ext1 a c
      have h := const_of_mem (hG a c) i
      rw [Matrix.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero, ← one_letter] at h
      rw [Matrix.map_apply, Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      exacts [map_one _, map_zero _])
    (fun i j => const_of_mem (hz j) i)
    (fun i => by
      ext1 a c
      have h := congrFun (congrFun (congrFun hP a) c) i
      rw [mul_letter, hQ] at h
      rw [h, Matrix.smul_apply, Matrix.smul_apply, one_letter a c i]
      rfl)
    (fun i => by
      ext1 a c
      have h := congrFun (congrFun (congrFun hGP a) c) i
      simp only [Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply] at h ⊢
      rw [mul_letter, mul_letter, hQ] at h
      exact h)
    (fun i => by
      funext a
      have h' := congrFun hy a
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h' ⊢
      have h := congrFun h' i
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h
      rw [mulVec_letter, mulVec_letter, hQ, hΛ'] at h
      exact h)
  refine ⟨fun j i => w i j, fun j i => h0 i j, fun j i => hc i j, ?_⟩
  funext j i
  rw [Pi.sub_apply, Pi.sub_apply, mulVec_letter]
  exact congrFun (hw i) j
end GlobalTheory.NL.WCont
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL
open WCont GlobalTheory.HWL.InvCont
set_option maxHeartbeats 1000000
theorem exists_cocycle_solution_conv : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (r m k : ℕ) (J : Multiset ℕ) (G Pm Pm' : Matrix (Fin r) (Fin r) (AA K LL)) (y z : Fin r → AA K LL), let Λ : AA K LL := (J.map fun j => (W.φA ^ j) W.Q).prod; let γL : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) → LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) := fun a i => PowerSeries.subst (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (W.γ₀ W.gam PowerSeries.X)) (a i); (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : AA K LL)}) → Pm * Pm' = (W.Q ^ k) • (1 : Matrix (Fin r) (Fin r) (AA K LL)) → (W.γA W.gam W.Q ^ m) • (Pm * G.map W.φA) = (W.Q ^ m) • (G * Pm.map (W.γA W.gam)) → (∀ j, z j ∈ Ideal.span {(letπ : AA K LL)}) → (W.Q ^ m * Λ) • G.mulVec (fun j => W.γA W.gam (y j)) - (W.Q ^ m * W.γA W.gam Λ) • y = (Λ * W.γA W.gam Λ) • (Pm.mulVec (fun j => W.φA (z j)) - (W.Q ^ m) • z) → ∃ (w : Fin r → LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) (p : ℕ), (∀ j i, PowerSeries.constantCoeff (w j i) = 0) ∧ (∀ j i, GlobalTheory.HWL.Conv (GlobalTheory.HWL.logS LL ^ p * w j i)) ∧ (G.map GlobalTheory.HWL.toLL).mulVec (fun j => γL (w j)) - w = fun j => GlobalTheory.HWL.toLL (z j) := by
  intro D HW l _ K s LL h W r m k J G Pm Pm' y z Λ γL hG hP hGP hz hy
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hle : K0 K ≤ K.1 := inf_le_left
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨χ, -, hφ, hγ, -, hQ, hu, -⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h
  have eφ : W.φA = letφ (phi l ↥(OL LL)) := congrArg letφ hφ
  have eγ : W.γA W.gam = letγ (act l ↥(OL LL) (χ W.gam : ℤ_[l])) := congrArg letγ (hγ _)
  have eL : γL = fun a i => act l ↥LL.1 (χ W.gam : ℤ_[l]) (a i) := by
    funext a i
    change PowerSeries.subst (PowerSeries.map _ (W.γ₀ W.gam X)) _ = _
    rw [show W.γ₀ W.gam = _ from hγ _, act_X, map_cyc, act_apply]
  rw [eγ, eφ] at hGP hy
  obtain ⟨w, h0, hc, hw⟩ := over_letters s r _ m k h.1 h.2.1 (χ W.gam) hu J W.Q Λ (funext hQ) (by rw [← eφ])
    G Pm Pm' y z hG hP hGP hz hy
  exact ⟨w, _, h0, hc, by rw [eL]; exact hw⟩
end GlobalTheory.NL
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
namespace GlobalTheory.NL.PoleCrys
set_option maxHeartbeats 1000000
theorem solvable (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (hL : Laws (HW l) (F l) h) (J : Multiset ℕ) (r : ℕ)
    (C : Set (LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))) (t : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))
    (hC : ∀ (p : ℕ) (w : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))), (∀ i, Conv (logS LL ^ p * w i)) →
      t ^ p * w ∈ C) :
    Solvable (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam) ((HW l).W K s LL h).φA
      (γL (SerL (HW l) (F l) h hL) ((HW l).W K s LL h).gam) ((HW l).W K s LL h).Q
      (J.map fun j => (((HW l).W K s LL h).φA ^ j) ((HW l).W K s LL h).Q).prod C t r := by
  intro m k H Pm Pm' y z h1 h2 h3 h4 h5
  obtain ⟨w, p, k1, k2, k3⟩ := GlobalTheory.NL.exists_cocycle_solution_conv D HW l K s LL h r m k J H Pm Pm' y z h1 h2 h3 h4 h5
  refine ⟨w, p, k1, fun j => hC p _ (k2 j), ?_⟩
  exact (congrArg (fun f => (H.map (toL _ _ _)).mulVec f - w)
    (funext fun j => γL_apply (SerL (HW l) (F l) h hL) _ (w j))).trans k3
end GlobalTheory.NL.PoleCrys
end
end
section
noncomputable section
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
section Concrete
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) (F : LocFon l P AI H)
  {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
end Concrete
end GlobalTheory.NL
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem eps_pow_ne_one (AI : LocAinf l P) (j : ℕ) : AI.ε ^ l ^ j ≠ 1 := by
  induction j with
  | zero => simpa using eps_ne_one AI
  | succ j ih =>
    intro h
    apply ih
    apply (frobeniusEquiv (OCb l) l).injective
    rw [frobeniusEquiv_apply, frobeniusEquiv_apply, frobenius_def, frobenius_def, ← pow_mul,
      ← pow_succ, h, one_pow]
end GlobalTheory.TiedMu
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem eps_root_pow (AI : LocAinf l P) (s : ℕ) : AI.εroot s ^ l ^ s = AI.ε := by
  induction s with
  | zero => simp [LocAinf.εroot]
  | succ s ih =>
    rw [LocAinf.εroot, Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p]
    exact ih
end GlobalTheory.TiedMu
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem isUnit_aB (e : Per.Fl l) (he : e.untilt = 1) (hne : e ≠ 1) :
    IsUnit (Per.aB l (Per.tm e - 1)) :=
  GlobalTheory.CrisLoc.unit_of_root_aB l e he hne
end GlobalTheory.TiedMu
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem isUnit_of_aB {AI : LocAinf l P} (T : LocTied l P AI) (a : Ainf l) (h : IsUnit (Per.aB l a)) :
    IsUnit (AI.ιA a) := by
  rw [← T.ιA] at h
  have h' := h.map T.eB.symm
  rwa [RingEquiv.symm_apply_apply] at h'
end GlobalTheory.TiedMu
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem untilt_eps (AI : LocAinf l P) : AI.ε.untilt = 1 := by
  refine Perfection.teichmuller_spec (I := Ideal.span {(l : Per.OC l)}) fun n => ?_
  refine ⟨AI.ζ n, (AI.ε_coeff n).symm, ?_⟩
  have h := zeta_pow AI 0 n
  rw [add_zero, AI.ζ_zero] at h
  rw [h]
end GlobalTheory.TiedMu
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.TiedMu
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem tied_mu_units : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → (∀ s : ℕ, IsUnit (AI.ιA (WittVector.teichmuller l (AI.εroot s) - 1))) ∧ (∀ j : ℕ, IsUnit (AI.ιA (WittVector.teichmuller l (AI.ε ^ l ^ j) - 1))) ∧ IsUnit (AI.ιA AI.ξ) ∧ ∀ z : ℤ_[l], AI.ιA (algebraMap ℤ_[l] (Ainf l) z) = algebraMap ℚ_[l] P.R.B (z : ℚ_[l]) := by
  intro l _ P AI T
  have hj : ∀ j : ℕ, IsUnit (AI.ιA (WittVector.teichmuller l (AI.ε ^ l ^ j) - 1)) := fun j =>
    isUnit_of_aB T _ (isUnit_aB (AI.ε ^ l ^ j)
      (by rw [map_pow, untilt_eps, one_pow]) (eps_pow_ne_one AI j))
  have hμ : IsUnit (AI.ιA AI.μ) := by simpa [LocAinf.μ] using hj 0
  refine ⟨fun s => ?_, hj, ?_, fun z => ?_⟩
  · have h := geom_sum_mul (WittVector.teichmuller l (AI.εroot s)) (l ^ s)
    rw [← map_pow, eps_root_pow] at h
    rw [LocAinf.μ, ← h, map_mul] at hμ
    exact isUnit_of_mul_isUnit_right hμ
  · rw [AI.μ_eq, map_mul] at hμ
    exact isUnit_of_mul_isUnit_right hμ
  · apply T.eB.injective
    rw [T.ιA, T.zB]
    exact GlobalTheory.RingIface.aB_algebraMap_padicInt l z
end GlobalTheory.TiedMu
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
namespace GlobalTheory.NL.PoleCrys
set_option synthInstance.maxHeartbeats 200000
theorem main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), P7 D HW F := by
  intro D HW F l _ K s LL h T hT J y z hy hz hyz
  refine Classical.byContradiction fun hcon => ?_
  have hL : Laws (HW l) (F l) h := Holds.laws (HW l) (F l) h
  have hTied := D.locT l
  obtain ⟨β, hβ⟩ := GlobalTheory.HWLBeta.exists_beta l _ _ hTied LL
  obtain ⟨gA, φA, hg1, hg2, hφ1, hφ2⟩ := exists_actions K hβ
  obtain ⟨hX, -, hinj, -, hφ3, -⟩ := GlobalTheory.NL.IoXQ.main D HW F l K s LL h
  have hXu : IsUnit (β (((F l).E K s LL h).tie.io ((HW l).W K s LL h).X)) := by
    rw [hX, hβ]
    exact ((GlobalTheory.TiedMu.tied_mu_units l _ _ hTied).1 1).map
      (Algebra.TensorProduct.includeRight : (D.loc l).R.B →ₐ[ℚ_[l]] ↥LL.1 ⊗[ℚ_[l]] (D.loc l).R.B)
  obtain ⟨Dc, hC⟩ := exists_disc' hTied h (GamL (HW l) h) (SerL (HW l) (F l) h hL) (IoL (HW l) (F l) h hL)
    (ioW (HW l) (F l) h hL) hβ
  obtain ⟨m, hm, -⟩ := GlobalTheory.NL.SandArb.sandwich D HW F l K s LL h T hT
  obtain ⟨zz, hz1, hz2, hz3⟩ := GlobalTheory.T.zg_formula_alt D HW F l K s LL h T hT y z hz hyz
  obtain ⟨b, hb⟩ := (GlobalTheory.WittTensorFixed.main l K LL T).1 (((F l).E K s LL h).tie.jD T y)
  obtain ⟨c, hc1, hc2⟩ := hz3 b hb
  obtain ⟨a, ha⟩ := GlobalTheory.NL.FrobDenom.main D HW F l K s LL h T hT J y hy b hb J.sup fun _ => Multiset.le_sup
  exact hcon <| mem_of_layers ((F l).E K s LL h).tie ((HW l).W_s K s LL h) (p_prime (D.loc l) K) hL.lev hL.io β
    (D.locA l).ιA hβ _ hL.one ((HW l).W_proj K s LL h) hinj gA hg1 hg2 Dc
    (chi_gam_pow_ne_one h (GamL (HW l) h)) T hT (N_basis_loc (HW l) K s LL h T hT) _ hXu m hm _
    (solvable D HW F l K s LL h hL J _ _ _ hC) y z hy hz hyz zz hz1 hz2 b _
    (isUnit_prod ((F l).E K s LL h).tie β hinj φA hφ1 hφ2 hφ3 hXu _) a ha c hc1 hc2
end GlobalTheory.NL.PoleCrys
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.herrCocycle_poles_frobeniusQ_crystalline : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), P7 D HW F := by
  first | exact @GlobalTheory.NL.PoleCrys.main | exact GlobalTheory.NL.PoleCrys.main | (intros; apply GlobalTheory.NL.PoleCrys.main <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.IntComplex
set_option maxHeartbeats 1000000
theorem main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Pr2c D HW F := by
  intro D HW F l _ K s LL h T M hh hT _
  obtain ⟨h1, b, hb⟩ := ring_part D HW l K s LL h
  refine ⟨h1, fun y z hy hz hc => ?_⟩
  have hz' : z ∈ aN ((HW l).W K s LL h) T letπ := by
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨b • x, Submodule.smul_mem _ b hx, ?_⟩
    simp only [smulA, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hb, mul_smul]
  refine ⟨?_, fun h0 => ?_⟩
  · refine GlobalTheory.T.herrCocycle_poles_frobeniusQ_crystalline D HW F l K s LL h T hT (Multiset.replicate (mx M) 0) y z ?_ hz' hc
    rw [Multiset.map_replicate, Multiset.prod_replicate, pow_zero]
    exact hy
  · obtain ⟨m, hm⟩ := ((GlobalTheory.NL.HerrComplexH1.herr_H1_description D HW F l K s LL h T hT).1.2 ⟨(y, z), hc⟩).1 h0
    have hm1 : y = ((HW l).W K s LL h).φD T m - m := congrArg Prod.fst hm
    have hm2 : z = ((HW l).W K s LL h).γ T m - m := congrArg Prod.snd hm
    refine ⟨m, GlobalTheory.T.mem_wach_of_frobenius_gamma D HW F l K s LL h T hT (mx M) m ?_ ?_, hm1, hm2⟩
    · exact hm1 ▸ hy
    · exact hm2 ▸ hz'
end GlobalTheory.NL.IntComplex
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Pr2c D HW F := by
  first | exact @GlobalTheory.NL.IntComplex.main | exact GlobalTheory.NL.IntComplex.main | (intros; apply GlobalTheory.NL.IntComplex.main <;> assumption)
