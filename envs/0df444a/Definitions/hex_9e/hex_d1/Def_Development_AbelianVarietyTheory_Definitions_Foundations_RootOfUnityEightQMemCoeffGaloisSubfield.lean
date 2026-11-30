-- Prove2me | Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:26:28.253067+00:00
-- url     : https://prove2.me/theorems/9ed1ac37-8d6c-5df9-8a47-c0875d4061a0
-- title:
--   Root Of Unity Eight QMem Coeff Galois Subfield
-- statement:
--   Definitions and structural lemmas for Root Of Unity Eight QMem Coeff Galois Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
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
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
abbrev Tau (R : Ranks) : Type := R.Psi
instance tauFintype (R : Ranks) : Fintype (Tau R) := Fintype.ofFinite _
section Cond
variable {R : Ranks} (H : Host R) {p : ℕ}
theorem mod_eq_one_of_cond (h : p % (H.QS * H.q * H.d) = 1) {m : ℕ} (hm : 1 < m)
    (hdv : m ∣ H.QS * H.q * H.d) : p % m = 1 := by
  rw [← Nat.mod_mod_of_dvd p hdv, h, Nat.mod_eq_of_lt hm]
theorem four_dvd_QS : 4 ∣ H.QS := (pow_dvd_pow 2 (Nat.le_add_left 2 R.e)).trans H.tower_dvd
end Cond
def HasHyperbolicAuxiliaryFrame {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
    [Algebra F E] (S : Spaces R F E) (j : ℕ) : Prop :=
  ∃ e f : Fin ((R.m - 1 - j) / 2) → (S.Y j).V,
    (∀ i i', (S.Y j).hT (e i) (e i') = 0) ∧ (∀ i i', (S.Y j).hT (f i) (f i') = 0) ∧
    (∀ i i', (S.Y j).hT (e i) (f i') = if i = i' then 1 else 0) ∧
    (∀ i x, (S.Y j).hT (S.iXY j x) (e i) = 0 ∧ (S.Y j).hT (S.iXY j x) (f i) = 0) ∧
    (Even j → ∃ z : (S.Y j).V, (S.Y j).hT z z = -(S.T : E) ∧ (∀ x, (S.Y j).hT (S.iXY j x) z = 0) ∧
      ∀ i, (S.Y j).hT z (e i) = 0 ∧ (S.Y j).hT z (f i) = 0)
structure Pre where

  R : Ranks

  host : Host R

  ccK_top : host.ccK = ⊤

  level_cond : ∀ p ∈ host.levelPrimes, p.Prime ∧ p % (host.QS * host.q * host.d) = 1

  BB_disj : Disjoint (Formalism.CyclotomicNorms.BB R.r (host.g 0)) (Formalism.CyclotomicNorms.BB R.r (host.g 1))

  sp : @Spaces R host.F host.E _ _ _ _ host.cmStar _

  Y_sigval : letI := host.cmStar; ∀ j, j ≤ R.m → ∀ τ : host.E →+* ℂ, (sp.Y j).sig τ = sigYD R j

  auxiliaryFrame : letI := host.cmStar; ∀ j, 0 < j → j < R.m → HasHyperbolicAuxiliaryFrame sp j

  V_pos : letI := host.cmStar; ∀ j, 1 ≤ j → j ≤ R.m → sp.Vneg j = false

  z_norm : letI := host.cmStar; (sp.X R.m).hT sp.z sp.z = (sp.T : host.E)

  Word : Type
  [wordFin : Fintype Word]

  u₀ : Word

  hc : Tau R → HCParam R

  hcW : Word → Tau R → HCParam R
  hcW_base : hcW u₀ = hc
  hcW_v : ∀ u τ, (hcW u τ).v = (hc τ).v
  hcW_b : ∀ u τ, (hcW u τ).b = (hc τ).b
  hcW_e : ∀ u τ, (hcW u τ).e = (hc τ).e
  hcW_first : ∀ u τ (h : 0 < R.k), (hcW u τ).u ⟨0, h⟩ = (hc τ).u ⟨0, h⟩
  hcW_last : ∀ u τ (h : 0 < R.k), (hcW u τ).u ⟨R.k - 1, by omega⟩ = (hc τ).u ⟨R.k - 1, by omega⟩

  T : Word → ℕ
  T_level : ∀ u, T u ∈ host.levelPrimes

  T_norm : ∀ u, ∃ π : 𝓞 host.E, (π : host.E) ∈ host.K ∧
    (π : host.E) * host.conj (π : host.E) = (T u : host.E) ∧
    (π - 1) ∈ Ideal.span {((host.QS * host.q * host.d * (host.g 0 * host.g 1) ^ 2 : ℕ) : 𝓞 host.E)}

  sp_T : letI := host.cmStar; sp.T = T u₀

  cOf : Word → host.E
  cOf_ne : ∀ u, cOf u ≠ 0
  cOf_eq : ∀ u, cOf u * host.conj (cOf u) * (T u : host.E) = (T u₀ : host.E)
  T_ne_pde : ∀ u, T u ≠ host.pde ∧ T u ≠ host.pde'

  duStar : Word → ℕ
  duStar_pos : ∀ u, 0 < duStar u

  Dstar : ℝ
  Dstar_pos : 0 < Dstar

  GamP : ℝ
  one_lt_gammaP : 1 < GamP

  T_win : ∀ u, (Dstar / duStar u) ^ ((1 : ℝ) / (R.f * R.k)) * GamP ^ (-(2 : ℝ) / (R.f * R.k)) ≤ (T u : ℝ) ∧
    (T u : ℝ) ≤ (1 + 1 / ((R.f : ℝ) * R.k)) *
      ((Dstar / duStar u) ^ ((1 : ℝ) / (R.f * R.k)) * GamP ^ (-(2 : ℝ) / (R.f * R.k)))
attribute [instance] Pre.wordFin
namespace Pre
variable (B : Pre)
theorem level_prime : ∀ p ∈ B.host.levelPrimes, p.Prime := fun p hp => (B.level_cond p hp).1
theorem level_mod_four : ∀ p ∈ B.host.levelPrimes, p % 4 = 1 := fun p hp =>
  mod_eq_one_of_cond B.host (B.level_cond p hp).2 (by norm_num)
    (((four_dvd_QS B.host).mul_right _).mul_right _)
def conjF : B.host.E →ₐ[B.host.F] B.host.E := letI := B.host.cmStar; B.sp.cm.sig
def zOf (u : B.Word) : letI := B.host.cmStar; (B.sp.X B.R.m).V :=
  letI := B.host.cmStar; (B.cOf u)⁻¹ • B.sp.z
def restRowsFiniteGroupCard : ℕ := ∏ k : Fin 2, (Nat.card (GL (Fin B.R.r) (ZMod (B.host.g k)))) ^ B.R.f
def ramOrder : ℕ := 8 * (∏ l ∈ B.host.small, l) * B.host.q
example : 0 ∉ B.host.levelPrimes ∧ 1 ∉ B.host.levelPrimes ∧ 2 ∉ B.host.levelPrimes ∧ 4 ∉ B.host.levelPrimes :=
  ⟨fun h => Nat.not_prime_zero (B.level_prime _ h), fun h => Nat.not_prime_one (B.level_prime _ h),
    fun h => by simpa using B.level_mod_four _ h, fun h => by simpa using B.level_mod_four _ h⟩
example : letI := B.host.cmStar;
    (B.sp.X B.R.m).hT B.sp.z B.sp.z + (B.sp.Y 0).hT B.sp.zm B.sp.zm = 0 := by
  letI := B.host.cmStar
  rw [B.z_norm, B.sp.zm_norm, add_neg_cancel]
end Pre
structure Base extends Pre where

  LL : Type
  [instLL : Field LL]
  [nfLL : NumberField LL]
  [starLL : StarRing LL]
  [galLL : IsGalois ℚ LL]

  embLL : LL →+* ℂ

  starLL_cx : ∀ x : LL, embLL (star x) = starRingEnd ℂ (embLL x)

  embE : host.E →+* LL
  embE_φ₀ : embLL.comp embE = host.φ₀

  LL0 : IntermediateField ℚ LL
  coeffGaloisSubfield_isGalois : IsGalois ℚ LL0

  Ks : IntermediateField ℚ LL
  Ks_le : Ks ≤ LL0
  E_le_Ks : ∀ x : host.E, embE x ∈ Ks

  roots_Ks : ∀ N ∈ [toPre.restRowsFiniteGroupCard, host.g 0 * (host.g 0 - 1), host.g 1 * (host.g 1 - 1), 3 ^ 4, 5 ^ 4],
    ∃ z ∈ Ks, embLL z = Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))

  roots_Ks' : ∀ N ∈ [host.pde, host.pde', classNumber host.E],
    ∃ z ∈ Ks, embLL z = Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))

  capit : ∀ 𝔞 : Ideal (𝓞 host.E), ∃ β : Ks,
    Submodule.span (𝓞 Ks) {β} = Submodule.span (𝓞 Ks) {x : Ks | ∃ a ∈ 𝔞, (x : LL) = embE (a : host.E)}

  kPsi : ∀ j, 1 ≤ j → j ≤ R.m → ∀ 𝔞 : Ideal (𝓞 host.E), 𝔞 ≠ ⊥ → ∃ β : Ks, β ≠ 0 ∧
    Submodule.span (𝓞 Ks) {β} =
      ∏ g : Tau R,
        (Submodule.span (𝓞 Ks) {x : Ks | ∃ a ∈ 𝔞, (x : LL) = embE (host.sigmaOf g (a : host.E))} ^ (R.sigW j).1 *
          Submodule.span (𝓞 Ks) {x : Ks | ∃ a ∈ 𝔞, (x : LL) = embE (host.sigmaOf g (host.conj (a : host.E)))} ^
            (R.sigW j).2) ∧
    ∀ σ : Ks →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ ((R.sigW j).1 + (R.sigW j).2)

  rootOfUnity_eightQ_mem_coeffGaloisSubfield : ∃ z ∈ LL0, embLL z = Complex.exp (2 * Real.pi * Complex.I / (toPre.ramOrder : ℕ))

  roots_LL : ∀ u, ∃ z : LL, embLL z = Complex.exp (2 * Real.pi * Complex.I / (T u : ℕ))
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
namespace Base
variable (B : Base)
instance tcLL : NumberField.IsTotallyComplex B.LL := by
  have := B.host.isCMField_hostE
  letI : Algebra B.host.E B.LL := B.embE.toAlgebra
  exact NumberField.isTotallyComplex_of_algebra B.host.E B.LL
abbrev places : Rows.Places B.LL := Formalism.BasicNotions.Examples₂.placesOf B.LL
abbrev O : Type := 𝓞 B.Ks
def OtoLL : B.O →+* B.LL := (B.Ks.val : B.Ks →+* B.LL).comp (algebraMap (𝓞 B.Ks) B.Ks)
def embKs : B.host.E →+* B.Ks := B.embE.codRestrict B.Ks B.E_le_Ks
def intE : 𝓞 B.host.E →+* B.O := RingOfIntegers.mapRingHom B.embKs
example : ∃ z ∈ B.Ks, IsPrimitiveRoot z 3 := by
  obtain ⟨z, hz, h⟩ := B.roots_Ks (3 ^ 4) (by simp)
  have h1 : IsPrimitiveRoot (B.embLL z) (3 ^ 4) := h ▸ Complex.isPrimitiveRoot_exp _ (by norm_num)
  exact ⟨z ^ 27, pow_mem hz _, (h1.of_map_of_injective B.embLL.injective).pow (by norm_num) (by norm_num)⟩
end Base
end GlobalTheory.Mem
end


