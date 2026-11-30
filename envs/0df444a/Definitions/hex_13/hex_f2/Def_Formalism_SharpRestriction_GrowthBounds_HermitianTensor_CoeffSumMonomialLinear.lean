-- Prove2me | Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:33.57715+00:00
-- url     : https://prove2.me/theorems/13f23f09-e677-586b-a0f7-48b92a44e85b
-- title:
--   Coeff Sum Monomial Linear
-- statement:
--   Definitions and structural lemmas for Coeff Sum Monomial Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CoeffSumMonomialLinear.lean

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
def midI (r : ℕ) (j : Fin r) : Fin (r + 1 + 1) := j.castSucc.succ
def midOf {r : ℕ} (t : Fin (r + 1 + 1)) : Option (Fin r) :=
  if h : 0 < t.val ∧ t.val < r + 1 then some ⟨t.val - 1, by omega⟩ else none
def subY (A : Type) [CommRing A] (r : ℕ) :
    MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A →ₐ[A]
      MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) (MvPolynomial (Fin r × Fin r) A) :=
  aeval fun v => match midOf v.2 with
    | some j => ∑ i : Fin r, C (X (i, j)) * X (v.1, midI r i)
    | none => X v
def sub2 (K : Type) [Field K] (r : ℕ) :
    MvPolynomial (Bool × (Fin (r + 1 + 1) × Fin (r + 1 + 1))) K →ₐ[K]
      MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) (MvPolynomial (Bool × (Fin r × Fin r)) K) :=
  aeval fun w => map (blockEmb K (k := r) (n := r) w.1).toRingHom (subY K r (X w.2))
theorem coeff_sum_monomial_linear {K B σ : Type} [Field K] [CommRing B] [Algebra K B] (L : B →ₗ[K] K) (f : MvPolynomial σ B)
    (u : σ →₀ ℕ) : coeff u (∑ u' ∈ f.support, monomial u' (L (coeff u' f))) = L (coeff u f) := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hu
  · rfl
  · have h0 : coeff u f = 0 := by simpa [mem_support_iff] using hu
    rw [h0, map_zero]
def lcoef {K B σ : Type} [Field K] [CommRing B] [Algebra K B] (L : B →ₗ[K] K) :
    MvPolynomial σ B →ₗ[K] MvPolynomial σ K where
  toFun f := ∑ u ∈ f.support, monomial u (L (coeff u f))
  map_add' f g := by
    ext u
    rw [coeff_add, coeff_sum_monomial_linear, coeff_sum_monomial_linear, coeff_sum_monomial_linear, coeff_add, map_add]
  map_smul' c f := by
    ext u
    rw [RingHom.id_apply, coeff_smul, coeff_sum_monomial_linear, coeff_sum_monomial_linear, coeff_smul, map_smul]
def lamOf (K : Type) [Field K] (r : ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K) :
    MvPolynomial (Bool × (Fin (r + 1 + 1) × Fin (r + 1 + 1))) K →ₗ[K] MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K :=
  lcoef L ∘ₗ (sub2 K r).toLinearMap
def detY (A : Type) [CommRing A] (r : ℕ) : MvPolynomial (Fin r × Fin r) A :=
  Matrix.det (fun i j : Fin r => (X (i, j) : MvPolynomial (Fin r × Fin r) A))
def resY (A : Type) [CommRing A] (r : ℕ) (s : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A) :
    MvPolynomial (Fin r × Fin r) A :=
  eval (idPoint (MvPolynomial (Fin r × Fin r) A) (r + 1 + 1) (r + 1 + 1)) (subY A r s)
def RowA {K : Type} [CommRing K] {k n : ℕ} (a : Fin k) (f : MvPolynomial (Fin k × Fin n) K) (d : ℕ) : Prop :=
  ∀ u, coeff u f ≠ 0 → rowDeg u a = d
def shapeC {r : ℕ} (c : ℕ) (β : Fin r → ℕ) : Fin (r + 1 + 1) → ℕ :=
  fun t => if t = 0 then c else match midOf t with
    | some j => β j
    | none => 0
def PhInv (K : Type) [Field K] (r N : ℕ) (α α' : Fin r → ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K) : Prop :=
  ∀ l : Matrix (Fin r) (Fin r) K, IsUnit l.det → ∀ f ∈ dualWeyl K r r α, ∀ f' ∈ dualWeyl K r r α',
    L (blockEmb K true (rowAct K l f) * blockEmb K false (rowAct K l f')) =
      l.det ^ N * L (blockEmb K true f * blockEmb K false f')
def QPh : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (r : ℕ), 1 ≤ r → ∀ (a c N : ℕ) (α : Fin r → ℕ), Antitone α → (∀ i, α i ≤ N) →
    (∀ i j, α i ≤ α j + c) → c ≤ 8 * a →
    ∃ L : MvPolynomial (Bool × (Fin r × Fin r)) R.Kf →ₗ[R.Kf] R.Kf,
      PhInv R.Kf r N α (fun i => N - α i.rev) L ∧
      (∀ f ∈ intO R.O r α, ∀ f' ∈ intO R.O r (fun i => N - α i.rev),
        L (blockEmb R.Kf true f * blockEmb R.Kf false f') ∈ Set.range (algebraMap R.O R.Kf)) ∧
      ∃ (nb : ℕ) (u u' : Fin nb → MvPolynomial (Fin r × Fin r) R.Kf) (ka : Fin nb → ℕ),
        (nb : ℚ) = weylDim r (fun j => (α j : ℤ)) ∧ (∀ b, ka b ≤ ⌈kappaOneExponent p a (r + 1)⌉₊) ∧
        (∀ b, u b ∈ intO R.O r α) ∧ (∀ a', u' a' ∈ intO R.O r (fun i => N - α i.rev)) ∧
        ∀ a' b, L (blockEmb R.Kf true (u b) * blockEmb R.Kf false (u' a')) = if a' = b then (p : R.Kf) ^ ka b else 0
def SubCoeffP : Prop :=
  ∀ (A : Type) [CommRing A] (r : ℕ) (ν : Fin (r + 1 + 1) → ℕ) (v : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A),
    v ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) ν → ∀ u, coeff u (subY A r v) ∈ dualWeyl A r r (fun j => ν (midI r j))
def SubMapP : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (r : ℕ) (v : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A),
    subY B r (map φ v) = map (map φ) (subY A r v)
def SubRowP : Prop :=
  ∀ (A : Type) [CommRing A] (r : ℕ) (a : Fin (r + 1 + 1)) (d : ℕ) (v : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A),
    RowA a v d → RowA a (subY A r v) d
def LamCoeffP : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K)
    (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K) (u : Fin (r + 1 + 1) × Fin (r + 1 + 1) →₀ ℕ),
    coeff u (lamOf K r L (blockEmb K true v * blockEmb K false t)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal u,
        L (blockEmb K true (coeff x.1 (subY K r v)) * blockEmb K false (coeff x.2 (subY K r t)))
def LamEquivP : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K)
    (g : Matrix (Fin (r + 1 + 1)) (Fin (r + 1 + 1)) K) (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K),
    lamOf K r L (blockEmb K true (rowAct K g v) * blockEmb K false (rowAct K g t)) =
      rowAct K g (lamOf K r L (blockEmb K true v * blockEmb K false t))
def LamMulP : Prop :=
  ∀ (K : Type) [Field K] (r Q : ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K)
    (F s t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K), subY K r F = C (detY K r ^ Q) * map C F →
    lamOf K r L (blockEmb K true (F * s) * blockEmb K false t) =
      F * lcoef L (C (blockEmb K true (detY K r ^ Q)) * map (blockEmb K (k := r) (n := r) true).toRingHom (subY K r s) *
        map (blockEmb K (k := r) (n := r) false).toRingHom (subY K r t))
def LamEvalP : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K)
    (v t : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) K),
    eval (idPoint K (r + 1 + 1) (r + 1 + 1)) (lamOf K r L (blockEmb K true v * blockEmb K false t)) =
      L (blockEmb K true (resY K r v) * blockEmb K false (resY K r t))
def LamMemP : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (r N : ℕ) (ν ν' νp : Fin (r + 1 + 1) → ℕ)
    (L : MvPolynomial (Bool × (Fin r × Fin r)) K →ₗ[K] K),
    ν (Fin.last (r + 1)) = 0 → ν' (Fin.last (r + 1)) = 0 → νp (Fin.last (r + 1)) = 0 → νp 0 = ν 0 + ν' 0 →
    (∀ j, νp (midI r j) = N) → PhInv K r N (fun j => ν (midI r j)) (fun j => ν' (midI r j)) L →
    ∀ v ∈ dualWeyl K (r + 1 + 1) (r + 1 + 1) ν, ∀ t ∈ dualWeyl K (r + 1 + 1) (r + 1 + 1) ν',
      lamOf K r L (blockEmb K true v * blockEmb K false t) ∈ dualWeyl K (r + 1 + 1) (r + 1 + 1) νp
def SubMuP : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (r : ℕ), 1 ≤ r → ∀ (P Q : ℕ),
    ∀ F ∈ dualWeyl R.Kf (r + 1 + 1) (r + 1 + 1) (nuOf (wtPQ (r + 1) P Q)), subY R.Kf r F = C (detY R.Kf r ^ Q) * map C F
def TopLineP : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (r : ℕ), 1 ≤ r → ∀ (a b : ℕ),
    ∀ Ψ ∈ dualWeyl R.Kf (r + 1 + 1) (r + 1 + 1) (nuOf (wtPQ (r + 1) a b)), RowA 0 Ψ (a + b) → RowA (Fin.last (r + 1)) Ψ 0 →
      Ψ = C (eval (idPoint R.Kf (r + 1 + 1) (r + 1 + 1)) Ψ) * hw R.Kf (le_refl (r + 1 + 1)) (nuOf (wtPQ (r + 1) a b))
def LiftP : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (r c : ℕ) (β : Fin r → ℕ), Antitone β → (∀ j, β j ≤ c) →
    ∀ u ∈ dualWeyl A r r β, ∃ s ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) (shapeC c β),
      RowA 0 s c ∧ RowA (Fin.last (r + 1)) s 0 ∧ resY A r s = u
def DetDivP : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (r Q : ℕ) (β : Fin r → ℕ), 1 ≤ r → Antitone β →
    ∀ u ∈ dualWeyl A r r (fun j => β j + Q), ∃ u₀ ∈ dualWeyl A r r β, u = detY A r ^ Q * u₀
def IntCapP : Prop :=
  ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K], Function.Injective (algebraMap O K) →
    ∀ (k : ℕ) (ν : Fin k → ℕ) (F : MvPolynomial (Fin k × Fin k) K), F ∈ dualWeyl K k k ν →
      (∀ u, coeff u F ∈ Set.range (algebraMap O K)) → F ∈ intO O k ν
def HwMulP : Prop :=
  ∀ (A : Type) [CommRing A] (k : ℕ) (ν ν' : Fin k → ℕ), Antitone ν → Antitone ν' →
    hw A (le_refl k) (ν + ν') = hw A (le_refl k) ν * hw A (le_refl k) ν' ∧
    eval (idPoint A k k) (hw A (le_refl k) ν) = 1
end Formalism.MainNotions.flipOneThree.Pf
end


