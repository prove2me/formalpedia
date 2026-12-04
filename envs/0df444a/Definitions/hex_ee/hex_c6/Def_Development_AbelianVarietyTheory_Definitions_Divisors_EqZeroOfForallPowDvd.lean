-- Prove2me | Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:14.539265+00:00
-- url     : https://prove2.me/theorems/eec6649b-2d29-5dc9-8c89-4f5ac90cc00d
-- title:
--   Eq Zero Of Forall Pow Dvd
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Forall Pow Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_norm_p
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_PadicComplexHost_norm_p
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
namespace GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
section Frame
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
structure IsFrame (θ : B →+* O) : Prop where

  surj : Function.Surjective θ

  inj : Function.Injective (algebraMap B Q)

  denom : ∀ q : Q, ∃ (k : ℕ) (b : B), (p : Q) ^ k * q = algebraMap B Q b

  unit_p : IsUnit (p : Q)

  unit_coprime : ∀ n : ℕ, Nat.Coprime n p → IsUnit (n : B)

  pd : ∀ x, θ x = 0 → ∃ y, θ y = 0 ∧ x ^ p = p * y

  sat : ∀ a : O, p * a = 0 → a = 0

  complete : IsAdicComplete (Ideal.span {(p : B)}) B
variable {Q} {σ : Type} {d : ℕ}
def In (N : Ideal B) (f : MvPowerSeries σ Q) : Prop :=
  ∀ α, ∃ b ∈ N, coeff α f = algebraMap B Q b
def DIn (N : Ideal B) (f : MvPowerSeries σ Q) : Prop :=
  ∀ α i, ∃ b ∈ N, (α i : Q) * coeff α f = algebraMap B Q b
variable (Q) in

def up {ι : Type} (u : ι → MvPowerSeries σ B) : ι → MvPowerSeries σ Q :=
  fun i => map (algebraMap B Q) (u i)
structure IsLift (θ : B →+* O) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) : Prop where

  const : ∀ i, constantCoeff (μ i) = 0

  unit : op μ (fun i => (X i : MvPowerSeries (Fin d) B)) (fun _ => 0) = fun i => X i

  comm : ∀ i, swap (μ i) = μ i

  law : IsLaw fun i => map θ (μ i)
def QL (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) (N : Ideal B) (f : MvPowerSeries (Fin d) Q) :
    Prop :=
  constantCoeff f = 0 ∧ (∀ i, ∃ b ∈ N, lin f i = algebraMap B Q b) ∧ In N (cob1 (up Q μ) f)
def comb {ι : Type} [Fintype ι] (b : ι → B) (e : ι → MvPowerSeries σ Q) : MvPowerSeries σ Q :=
  ∑ i, algebraMap B Q (b i) • e i
def IsBasis (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) {ι : Type} [Fintype ι]
    (e : ι → MvPowerSeries (Fin d) Q) : Prop :=
  (∀ i, QL μ ⊤ (e i)) ∧ ∀ f, QL μ ⊤ f → ∃! b : ι → B, In (⊤ : Ideal B) (f - comb b e)
def IsAdapted (θ : B →+* O) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) {c : ℕ}
    (e : Fin d ⊕ Fin c → MvPowerSeries (Fin d) Q) : Prop :=
  ∀ i, In (RingHom.ker θ) (cob1 (up Q μ) (e (Sum.inl i))) ∧ lin (e (Sum.inl i)) = Pi.single i 1
def IsStep (θ : B →+* O) (N' N : Ideal B) : Prop :=
  ∃ (n : B) (a : O), a ∣ p ∧ N = N' ⊔ Ideal.span {n} ∧ ∀ b, b * n ∈ N' ↔ a ∣ θ b
def nmul {R : Type} [CommRing R] (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (n : ℕ) :
    Fin d → MvPowerSeries (Fin d) R :=
  (fun v : Fin d → MvPowerSeries (Fin d) R => op μ v fun i => X i)^[n] fun _ => 0
def defect (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) (n : ℕ) (f : MvPowerSeries (Fin d) Q) :
    MvPowerSeries (Fin d) Q := (n : Q) • f - subst (up Q (nmul μ n)) f
def frob (s : Q →+* Q) (f : MvPowerSeries σ Q) : MvPowerSeries σ Q :=
  subst (fun i => (X i : MvPowerSeries σ Q) ^ p) (map s f)
def IsEval {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (E : MvPowerSeries σ R →ₐ[R] A) : Prop :=
  (∀ i, E (X i) = x i) ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ f, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) →
    (p : A) ^ m ∣ E f
def HasVal [Fintype σ] [DecidableEq σ] (z : σ → B) (f : MvPowerSeries σ Q) (q : Q) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ N' ≥ N, ∃ b : B, q - MvPolynomial.eval (fun i => algebraMap B Q (z i))
    (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => N') f) = algebraMap B Q (p ^ m * b)
variable {p} {θ : B →+* O}
end Frame
structure Chart {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (d : ℕ) where

  x : ∀ n, Fin d → G.A n

  ev : ∀ n, MvPowerSeries (Fin d) O →ₐ[O] G.A n

  ev₂ : ∀ n, MvPowerSeries (Fin d ⊕ Fin d) O →ₐ[O] G.A n ⊗[O] G.A n

  μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O

  nil : ∀ n i, ∃ N : ℕ, (p : G.A n) ∣ x n i ^ N

  isEval : ∀ n, IsEval p (x n) (ev n)

  isEval₂ : ∀ n, IsEval p (Sum.elim (fun i => x n i ⊗ₜ[O] 1) fun i => 1 ⊗ₜ[O] x n i) (ev₂ n)

  res : ∀ n i, G.res n (x (n + 1) i) = x n i

  aug : ∀ n i, Coalgebra.counit (R := O) (x n i) = 0

  surj : ∀ n, Function.Surjective (ev n)

  ker : ∀ m N : ℕ, ∃ n, ∀ f, ev n f = 0 → ∀ α : Fin d →₀ ℕ, α.degree < N → (p : O) ^ m ∣ coeff α f

  isLaw : IsLaw μ

  comul : ∀ n i, ev₂ n (μ i) = Coalgebra.comul (R := O) (x n i)
namespace Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : Chart G d)
def form (i : Fin d) : G.omega :=
  ⟨fun n => PDiv.dUnit O (c.x n i), fun n =>
    (PDiv.cotMap_d (G.res n) _).trans (congrArg (PDiv.dUnit O) (c.res n i))⟩
def HasPeriod [Algebra B Q] (θ : B →+* O) (t : G.Tate) (f : MvPowerSeries (Fin d) Q) (y : B) : Prop :=
  (∀ (n : ℕ) (z : Fin d → B), (∀ i, θ (z i) = t.pt n (c.x n i)) → ∃ q : Q, HasVal p z f q) ∧
  ∀ (n : ℕ) (z : Fin d → B) (q : Q), (∀ i, θ (z i) = t.pt n (c.x n i)) → HasVal p z f q →
    ∃ b : B, (p : Q) ^ n * q = algebraMap B Q (y + p ^ n * b)
def IsLie [Algebra O Q] (f : MvPowerSeries (Fin d) Q) (l : G.dual.Lie) : Prop :=
  (∀ n : ℕ, In (⊤ : Ideal O) (defect c.μ (p ^ n) f)) ∧
  ∀ (n : ℕ) (w : G.dual.omega) (φ : CartierDual O (G.A n)) (s : MvPowerSeries (Fin d) O),
    PDiv.dUnit O φ = w.1 n → map (algebraMap O Q) s = defect c.μ (p ^ n) f →
      (p : O) ^ n ∣ l w - φ (c.ev n s)
end Chart
structure BFrame {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) : Type 1 where

  B : Type

  Q : Type
  [ringB : CommRing B]
  [ringQ : CommRing Q]
  [alg : Algebra B Q]

  a : Ainf p O →+* B

  θ : B →+* O

  σ : B →+* B

  s : Q →+* Q

  τ : B

  frame : IsFrame p Q θ

  θ_a : ∀ x, θ (a x) = WittVector.fontaineTheta O p x

  σ_a : ∀ x, σ (a x) = a (WittVector.frobenius x)

  s_alg : ∀ b, s (algebraMap B Q b) = algebraMap B Q (σ b)

  σ_pow : ∀ b, (p : B) ∣ σ b - b ^ p

  p_τ : p * τ = a (Sandwich.mu ε)

  τ_sq : τ * τ = 0

  gen : ∀ b, ∃ x y, b = a x + τ * a y

  τ_mul : ∀ y, τ * a y = 0 ↔ Sandwich.mu ε ∣ y

  a_dvd : ∀ x, τ ∣ a x ↔ Sandwich.mu ε ∣ x
attribute [instance] BFrame.ringB BFrame.ringQ BFrame.alg
def blk {R : Type} [CommRing R] (d c : ℕ) (u v : R) : Matrix (Fin d ⊕ Fin c) (Fin d ⊕ Fin c) R :=
  Matrix.diagonal (Sum.elim (fun _ => u) fun _ => v)
def IsNil {B O ι : Type} [CommRing B] [CommRing O] [Fintype ι] (θ : B →+* O) (σ : B →+* B)
    (M : Matrix ι ι B) : Prop :=
  ∃ N : ℕ, ∀ (v : ι → B) (i : ι), ¬IsUnit (θ ((fun w : ι → B => M.mulVec fun j => σ (w j))^[N] v i))
example (p : ℕ) [hp : Fact p.Prime] (G : PDivGroup p ℤ_[p]) (d : ℕ) (c : Chart G d)
    (l : G.dual.Lie) : ¬c.IsLie (C (p : ℚ_[p])⁻¹ : MvPowerSeries (Fin d) ℚ_[p]) l := by
  intro h
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨b, -, hb⟩ := h.1 1 0
  rw [defect, subst_C] at hb
  simp only [pow_one, map_sub, map_smul, coeff_zero_C, smul_eq_mul, mul_inv_cancel₀ hp0] at hb
  have h1 : (p : ℚ_[p])⁻¹ = algebraMap ℤ_[p] ℚ_[p] (1 - b) := by rw [map_sub, map_one, ← hb]; ring
  have h2 : ‖((p : ℚ_[p])⁻¹)‖ ≤ 1 := by rw [h1]; exact (1 - b).2
  rw [norm_inv, Padic.norm_p, inv_inv] at h2
  exact absurd (by exact_mod_cast h2) hp.out.one_lt.not_ge
example (p : ℕ) [Fact p.Prime] :
    IsStep p (RingHom.id ℤ_[p]) (Ideal.span {(p : ℤ_[p])}) ⊤ :=
  ⟨1, p, dvd_rfl, by simp, fun b => by simp [Ideal.mem_span_singleton]⟩
end GlobalTheory.QLog


