-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.identity_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:44:45.326356+00:00
-- url     : https://prove2.me/submissions/6cf7b45e-2c27-4dad-a4e9-746c4cdc275d

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_UnitLemma_Swap_chi_dvd
import Theorems.hex_46.hex_98.Thm_GlobalTheory_UnitLemma_Swap_exists_norm
import Theorems.hex_39.hex_48.Thm_GlobalTheory_UnitLemma_Swap_Half_N_one
import Theorems.hex_bf.hex_a4.Thm_GlobalTheory_UnitLemma_Swap_half_quot
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_UnitLemma_Swap_stSum_eq
import Theorems.hex_72.hex_c6.Thm_GlobalTheory_UnitLemma_Swap_val_res
import Theorems.hex_05.hex_1f.Thm_GlobalTheory_UnitLemma_Swap_val_res_mul
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_UnitLemma_Swap_chi_dvd_quot
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_2b.hex_1f.Thm_GlobalTheory_T_eta_gramDet_eq_one_of_selfDual_lattice
import Theorems.hex_fc.hex_7b.Thm_GlobalTheory_T_latticeCount_and_gramDetSign_norm_class
import Theorems.hex_3b.hex_63.Thm_GlobalTheory_T_weighted_count_stable_lattices_product_descent_GL
import Theorems.hex_eb.hex_5d.Thm_GlobalTheory_UnramOrder_exists_norm
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X


section
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
end Orb
variable {K : UQ}
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
end Half
private theorem stSum_eq_N_one_of_swap_idempotent (B : InvAlg K) {e : B.A} (hi : e * e = e) (hs : e + B.σ e = 1) :
    B.stSum = B.N 1 :=
  stSum_eq B hi hs B.N (B.N 1) fun x hx hf => by
    obtain ⟨u, hu⟩ := exists_norm B hi hs x hx hf
    rw [hu]
    exact (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K B 1 u).1
private theorem kapSum_eq_eta_gramDet_mul_N_one (B₁ B₂ : InvAlg K) {e : (B₁.prod B₂).A} (hi : e * e = e)
    (hs : e + (B₁.prod B₂).σ e = 1) :
    InvAlg.kapSum B₁ B₂ = K.eta (B₁.gramDet 1) * (B₁.prod B₂).N 1 :=
  stSum_eq (B₁.prod B₂) hi hs (fun x => K.eta (B₁.gramDet x.1) * (B₁.prod B₂).N x) _ fun x hx hf => by
    obtain ⟨u, hu⟩ := exists_norm (B₁.prod B₂) hi hs x hx hf
    let u₁ : B₁.Aˣ := Units.map (MonoidHom.fst B₁.A B₂.A) u
    have h1 : x.1 = 1 * ((u₁ : B₁.A) * B₁.σ (u₁ : B₁.A)) := congrArg Prod.fst hu
    show K.eta (B₁.gramDet x.1) * (B₁.prod B₂).N x = _
    rw [h1, (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K B₁ 1 u₁).2, hu, (GlobalTheory.T.latticeCount_and_gramDetSign_norm_class K (B₁.prod B₂) 1 u).1]
private theorem prod_P' (B₁ B₂ : InvAlg K) : (B₁.prod B₂).P = B₁.P * B₂.P := by
  show (LinearMap.mulLeft K.E ((B₁.g, B₂.g) : B₁.A × B₂.A)).charpoly = B₁.P * B₂.P
  have h : LinearMap.mulLeft K.E ((B₁.g, B₂.g) : B₁.A × B₂.A) =
      (LinearMap.mulLeft K.E B₁.g).prodMap (LinearMap.mulLeft K.E B₂.g) := LinearMap.ext fun _ => rfl
  rw [h, LinearMap.charpoly_prodMap]
  rfl
private theorem X_one_nonempty_of_N_one_ne_zero (B : InvAlg K) (h : B.N 1 ≠ 0) : (B.X 1).Nonempty := by
  by_contra hne
  apply h
  have : IsEmpty (Orb K.O B.T (B.X 1)) :=
    ⟨fun o => Quot.inductionOn (motive := fun _ => False) o fun L => hne ⟨L.1, L.2⟩⟩
  show orbSum K.O B.T (B.X 1) (fun _ => 1) = 0
  unfold orbSum
  exact finsum_of_isEmpty _
end GlobalTheory.UnitLemma.Swap
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution : ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 →
    (B₁.P * B₂.P).Separable → IsIntegral K.O B₁.g → IsIntegral K.O B₂.g →
    (∃ e ∈ Algebra.adjoin K.O ({(B₁.prod B₂).g} : Set (B₁.prod B₂).A), e * e = e ∧ e + (B₁.prod B₂).σ e = 1) →
    InvAlg.Identity B₁ B₂ := by
  intro K B₁ B₂ hu₁ hu₂ hs hi₁ hi₂ ⟨e, he, hee, hes⟩

  obtain ⟨F, hF⟩ : ∃ F : K.O[X], aeval (B₁.prod B₂).g F = e := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at he
    exact (AlgHom.mem_range _).1 he
  have hF₁ : aeval B₁.g F = e.1 := by
    rw [← hF]
    show aeval B₁.g F = (AlgHom.fst K.O B₁.A B₂.A) (aeval ((B₁.g, B₂.g) : B₁.A × B₂.A) F)
    rw [← Polynomial.aeval_algHom_apply]; rfl
  have hF₂ : aeval B₂.g F = e.2 := by
    rw [← hF]
    show aeval B₂.g F = (AlgHom.snd K.O B₁.A B₂.A) (aeval ((B₁.g, B₂.g) : B₁.A × B₂.A) F)
    rw [← Polynomial.aeval_algHom_apply]; rfl
  have hi₁' : e.1 * e.1 = e.1 := congrArg Prod.fst hee
  have hi₂' : e.2 * e.2 = e.2 := congrArg Prod.snd hee
  have hs₁ : e.1 + B₁.σ e.1 = 1 := congrArg Prod.fst hes
  have hs₂ : e.2 + B₂.σ e.2 = 1 := congrArg Prod.snd hes
  have he₁ : e.1 ∈ Algebra.adjoin K.O ({B₁.g} : Set B₁.A) :=
    hF₁ ▸ Polynomial.aeval_mem_adjoin_singleton K.O B₁.g
  have he₂ : e.2 ∈ Algebra.adjoin K.O ({B₂.g} : Set B₂.A) :=
    hF₂ ▸ Polynomial.aeval_mem_adjoin_singleton K.O B₂.g
  have hσe₁ : B₁.σ e.1 ∈ Algebra.adjoin K.O ({B₁.g} : Set B₁.A) := by
    rw [eq_sub_of_add_eq' hs₁]; exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) he₁
  have hσe₂ : B₂.σ e.2 ∈ Algebra.adjoin K.O ({B₂.g} : Set B₂.A) := by
    rw [eq_sub_of_add_eq' hs₂]; exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) he₂
  have hP₁ : B₁.P.Separable := hs.of_mul_left
  have hP₂ : B₂.P.Separable := hs.of_mul_right

  obtain ⟨h₁, hd₁⟩ := half_quot B₁ hi₁' hs₁ rfl
  obtain ⟨h₂, hd₂⟩ := half_quot B₂ hi₂' hs₂ rfl
  obtain ⟨h₁', hd₁'⟩ := half_quot B₁ (e := B₁.σ e.1) (f := e.1) (by rw [← map_mul, hi₁'])
    (by rw [add_comm]; exact hs₁) (B₁.σ_σ _)
  obtain ⟨h₂', hd₂'⟩ := half_quot B₂ (e := B₂.σ e.2) (f := e.2) (by rw [← map_mul, hi₂'])
    (by rw [add_comm]; exact hs₂) (B₂.σ_σ _)
  set p₁ := (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {B₁.σ e.1}) B₁.g)).charpoly with hp₁
  set q₁ := (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {e.1}) B₁.g)).charpoly with hq₁
  set p₂ := (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {B₂.σ e.2}) B₂.g)).charpoly with hp₂
  set q₂ := (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {e.2}) B₂.g)).charpoly with hq₂
  have N₁p := h₁.N_one he₁ hP₁ hu₁ hi₁
  have N₂p := h₂.N_one he₂ hP₂ hu₂ hi₂
  have N₁q := h₁'.N_one hσe₁ hP₁ hu₁ hi₁
  have N₂q := h₂'.N_one hσe₂ hP₂ hu₂ hi₂

  have hP : (B₁.prod B₂).P.Separable := by rw [prod_P']; exact hs
  have hu : (B₁.prod B₂).g * (B₁.prod B₂).σ (B₁.prod B₂).g = 1 := Prod.ext hu₁ hu₂
  have hi : IsIntegral K.O (B₁.prod B₂).g := IsIntegral.pair hi₁ hi₂
  have hσe : (B₁.prod B₂).σ e ∈ Algebra.adjoin K.O ({(B₁.prod B₂).g} : Set (B₁.prod B₂).A) := by
    rw [eq_sub_of_add_eq' hes]; exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) he
  have NBp := (Half.prod h₁ h₂).N_one he hP hu hi
  have NBq := (Half.prod h₁' h₂').N_one hσe hP hu hi
  have hsp : (p₁ * p₂).Separable := hs.of_dvd ⟨q₁ * q₂, by rw [hd₁, hd₂]; ring⟩
  have hsq : (q₁ * q₂).Separable := hs.of_dvd ⟨p₁ * p₂, by rw [hd₁, hd₂]; ring⟩
  have Cp := GlobalTheory.T.weighted_count_stable_lattices_product_descent_GL K.O K.E (B₁.A ⧸ Ideal.span {B₁.σ e.1}) (B₂.A ⧸ Ideal.span {B₂.σ e.2})
    (Ideal.Quotient.mk _ B₁.g) (Ideal.Quotient.mk _ B₂.g) hsp
  have Cq := GlobalTheory.T.weighted_count_stable_lattices_product_descent_GL K.O K.E (B₁.A ⧸ Ideal.span {e.1}) (B₂.A ⧸ Ideal.span {e.2})
    (Ideal.Quotient.mk _ B₁.g) (Ideal.Quotient.mk _ B₂.g) hsq
  have hc : ((Nat.card (IsLocalRing.ResidueField K.O) : ℕ) : ℚ) = (K.q : ℚ) ^ 2 := by
    rw [K.card_res]; push_cast; ring
  have E1 : (B₁.prod B₂).N 1 = ((K.q : ℚ) ^ 2) ^ val K.O (resultant p₁ p₂) * (B₁.N 1 * B₂.N 1) := by
    rw [NBp, N₁p, N₂p, ← hc]
    exact Cp
  have E2 : (B₁.prod B₂).N 1 = ((K.q : ℚ) ^ 2) ^ val K.O (resultant q₁ q₂) * (B₁.N 1 * B₂.N 1) := by
    rw [NBq, N₁q, N₂q, ← hc]
    exact Cq

  obtain ⟨m₁, hm₁, hm₁'⟩ := hi₁
  obtain ⟨m₂, hm₂, hm₂'⟩ := hi₂
  have dP₁ : B₁.P ∣ m₁.map (algebraMap K.O K.E) :=
    chi_dvd B₁.g hP₁ _ (by rw [aeval_map_algebraMap, aeval_def]; exact hm₁')
  have dP₂ : B₂.P ∣ m₂.map (algebraMap K.O K.E) :=
    chi_dvd B₂.g hP₂ _ (by rw [aeval_map_algebraMap, aeval_def]; exact hm₂')
  have dm₁ : B₁.P ∣ (m₁ * m₂).map (algebraMap K.O K.E) := by
    rw [Polynomial.map_mul]; exact dP₁.mul_right _
  have dm₂ : B₂.P ∣ (m₁ * m₂).map (algebraMap K.O K.E) := by
    rw [Polynomial.map_mul]; exact dP₂.mul_left _
  have dp₁ : p₁ ∣ B₁.P := ⟨q₁, hd₁⟩
  have dq₁ : q₁ ∣ B₁.P := ⟨p₁, by rw [hd₁, mul_comm]⟩
  have dp₂ : p₂ ∣ B₂.P := ⟨q₂, hd₂⟩
  have dq₂ : q₂ ∣ B₂.P := ⟨p₂, by rw [hd₂, mul_comm]⟩
  have fp₁ : p₁ ∣ (1 - F).map (algebraMap K.O K.E) :=
    chi_dvd_quot B₁ _ (hP₁.of_dvd dp₁) (1 - F) (by
      rw [map_sub, map_one, hF₁, ← eq_sub_of_add_eq' hs₁]; exact Ideal.mem_span_singleton_self _)
  have fp₂ : p₂ ∣ (1 - F).map (algebraMap K.O K.E) :=
    chi_dvd_quot B₂ _ (hP₂.of_dvd dp₂) (1 - F) (by
      rw [map_sub, map_one, hF₂, ← eq_sub_of_add_eq' hs₂]; exact Ideal.mem_span_singleton_self _)
  have fq₁ : q₁ ∣ F.map (algebraMap K.O K.E) :=
    chi_dvd_quot B₁ _ (hP₁.of_dvd dq₁) F (by rw [hF₁]; exact Ideal.mem_span_singleton_self _)
  have fq₂ : q₂ ∣ F.map (algebraMap K.O K.E) :=
    chi_dvd_quot B₂ _ (hP₂.of_dvd dq₂) F (by rw [hF₂]; exact Ideal.mem_span_singleton_self _)
  have mp₁ : p₁.Monic := LinearMap.charpoly_monic _
  have mq₁ : q₁.Monic := LinearMap.charpoly_monic _
  have mp₂ : p₂.Monic := LinearMap.charpoly_monic _
  have mq₂ : q₂.Monic := LinearMap.charpoly_monic _
  have x₁ : val K.O (resultant p₁ q₂) = 0 :=
    val_res (m₁ * m₂) (1 - F) (hm₁.mul hm₂) p₁ q₂ mp₁ mq₂ (dp₁.trans dm₁) (dq₂.trans dm₂) fp₁
      (by rw [sub_sub_cancel]; exact fq₂)
  have x₂ : val K.O (resultant q₁ p₂) = 0 :=
    val_res (m₁ * m₂) F (hm₁.mul hm₂) q₁ p₂ mq₁ mp₂ (dq₁.trans dm₁) (dp₂.trans dm₂) fq₁ fp₂
  have hcop : IsCoprime (p₁ * q₁) (p₂ * q₂) := by rw [← hd₁, ← hd₂]; exact hs.isCoprime
  have hv : val K.O (resultant B₁.P B₂.P) = val K.O (resultant p₁ p₂) + val K.O (resultant q₁ q₂) := by
    rw [hd₁, hd₂, val_res_mul p₁ q₁ p₂ q₂ mp₁ mq₁ mp₂ mq₂ hcop, x₁, x₂]; ring

  show (-(K.q : ℚ)) ^ (-val K.O (resultant B₁.P B₂.P)) * InvAlg.kapSum B₁ B₂ = B₁.stSum * B₂.stSum
  rw [kapSum_eq_eta_gramDet_mul_N_one B₁ B₂ hee hes, stSum_eq_N_one_of_swap_idempotent B₁ hi₁' hs₁, stSum_eq_N_one_of_swap_idempotent B₂ hi₂' hs₂, hv]
  by_cases hz : B₁.N 1 * B₂.N 1 = 0
  · rw [E1, hz]; simp
  · have hcard : 1 < Nat.card (IsLocalRing.ResidueField K.O) := Finite.one_lt_card
    have hQ : (0 : ℚ) < (K.q : ℚ) ^ 2 := by
      rw [← hc]; exact_mod_cast (by omega : 0 < Nat.card (IsLocalRing.ResidueField K.O))
    have hQ1 : (K.q : ℚ) ^ 2 ≠ 1 := by
      rw [← hc]; exact_mod_cast hcard.ne'
    have hab : val K.O (resultant p₁ p₂) = val K.O (resultant q₁ q₂) :=
      zpow_right_injective₀ hQ hQ1 (mul_right_cancel₀ hz (E1.symm.trans E2))
    have hne := X_one_nonempty_of_N_one_ne_zero B₁ (left_ne_zero_of_mul hz)
    rw [GlobalTheory.T.eta_gramDet_eq_one_of_selfDual_lattice K B₁ 1 (map_one _) hne, E1, ← hab]
    have hQ0 : (K.q : ℚ) ^ 2 ≠ 0 := hQ.ne'
    rw [show -(val K.O (resultant p₁ p₂) + val K.O (resultant p₁ p₂)) =
        2 * (-val K.O (resultant p₁ p₂)) by ring, zpow_mul,
      show (-(K.q : ℚ)) ^ (2 : ℤ) = (K.q : ℚ) ^ 2 by rw [zpow_two, neg_mul_neg, sq],
      one_mul, ← mul_assoc, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, one_mul]
end GlobalTheory.UnitLemma.Swap
