-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_std_sum
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:58:54.128305+00:00
-- url     : https://prove2.me/submissions/9fb96955-acc9-41ac-859f-77a303038a94

import Definitions.hex_93.hex_7f.Def_HodgeComputerFPT_GysinBindP3_StdSum
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg
import Theorems.hex_66.hex_de.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_cup43

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X k j
private lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_C k a
private lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.dtMulOmegaP3_sum s k hW c
private lemma permDetR_map.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map φ α
private lemma permDetR_map_algHom.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) : φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map_algHom φ α
private lemma ArtSysR1.detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_castAdd S i
private lemma ArtSysR1.isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.isUnit_g8_on_inter S hk0 hak
private lemma ArtSysR1.matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a = secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_eq_of_isUnit S P k hW a hu
private lemma ArtSysR1.matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matCocycle32_apply_eq_zero_of_ne S P hpq hne α
private lemma ArtSysR1.stdCocycle4P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 4) :
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_apply_43 S P hP α
private lemma cechCup_10_33_eq_zero_of_ne {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X1 : (cechDeRhamBicomplex sZ U).totObj 1) (X2 : (cechDeRhamBicomplex sZ U).totObj 6)
    (h1 : ∀ {p q : ℕ} (hpq : PLift (p + q = 1)), ¬ (p = 1 ∧ q = 0) → ∀ α, X1 p q hpq α = 0)
    (h2 : ∀ {p q : ℕ} (hpq : PLift (p + q = 6)), ¬ (p = 3 ∧ q = 3) → ∀ α, X2 p q hpq α = 0)
    {p q : ℕ} (hpq : PLift (p + q = 1 + 6)) (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sZ U 1 6 X1 X2 p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43.cechCup_10_33_eq_zero_of_ne sZ U X1 X2 h1 h2 hpq hne α
private lemma artClassU1xP3_cup_43 (S : ArtSysR1) (c : R1) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    let hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := fun r => by
      have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
        have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
        rwa [← S.open32_std_eq_rectP3 (α r)] at h0
      have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
      simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1
    cechCup sU1xP3 rectP3Cover 1 6
        (P1.f (Int.ofNat 1) (r1OneFormCocycle c :
          (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)))
        (P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
          (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))) 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (secRes sU1xP3 hk0 (fromR1P3 k0 c) *
          ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
            ∏ r : Fin 4, (hu r).unit⁻¹.1)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43.artClassU1xP3_cup_43 S c e α _

lemma r1OneFormClass_zero : r1OneFormClass 0 = 0 := by
  unfold r1OneFormClass
  rw [← map_zero (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 1)]
  congr 1
  refine (Submodule.Quotient.eq _).mpr ?_
  have h0 : r1OneFormCocycle 0 = 0 := by
    funext p q hpq α
    by_cases h : p = 1 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩
      have hs0 : r1OneFormSec 0 = 0 := by
        apply Subtype.ext; change r1SecEquiv 0 • _ = 0; rw [map_zero, zero_smul]
      change deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le curveU1Cover1.open_ α 0) 1 (r1OneFormSec 0) = 0
      rw [hs0, map_zero]
    · exact r1OneFormCocycle_apply_eq_zero_of_ne 0 hpq h α
  have hsub0 : (⟨r1OneFormCocycle 0, r1OneFormCocycle_closed 0⟩ :
      (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).cycles 1) - 0 = 0 := by
    apply Subtype.ext
    change (r1OneFormCocycle 0 : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj 1) - 0 = 0
    rw [sub_zero]; exact h0
  change (⟨r1OneFormCocycle 0, r1OneFormCocycle_closed 0⟩ :
    (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).cycles 1) - 0 ∈ _
  rw [hsub0]; exact zero_mem _

private lemma totD_eq_d_ofNat {X : Scheme.{0}} {sX : X ⟶ SpecK} (U : FinAffineCover X)
    (n : ℕ) (c : (cechDeRhamBicomplex sX U).totObj n)
    (h : (cechDeRhamBicomplex sX U).totD n c = 0) :
    (cechDeRhamComplex sX U).d (Int.ofNat n) (c : (cechDeRhamComplex sX U).obj (Int.ofNat n)) = 0 := h

private lemma H_dR_equiv_mkH_1 {X : Scheme.{0}} [X.IsSeparated] {sX : X ⟶ SpecK} (U : FinAffineCover X)
    (c : (cechDeRhamBicomplex sX U).totObj 1)
    (h1 : (cechDeRhamBicomplex sX U).totD 1 c = 0)
    (h2 : (cechDeRhamComplex sX U).d (Int.ofNat 1) (c : (cechDeRhamComplex sX U).obj (Int.ofNat 1)) = 0) :
    H_dR_equiv sX ⟨U⟩ U 1 ((cechDeRhamComplex sX U).mkH 1 c h1) =
      H_dR_equiv sX ⟨U⟩ U (Int.ofNat 1)
        ((cechDeRhamComplex sX U).mkH (Int.ofNat 1) (c : (cechDeRhamComplex sX U).obj (Int.ofNat 1)) h2) := rfl

theorem r1OneFormCocycle_d1 (c : R1) :
    (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).d (Int.ofNat 1)
      (r1OneFormCocycle c : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)) = 0 :=
  totD_eq_d_ofNat curveU1Cover1 1 (r1OneFormCocycle c) (r1OneFormCocycle_closed c)

theorem r1OneFormClass_eq_mkH1 (c : R1) :
    r1OneFormClass c = H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 (Int.ofNat 1)
      ((cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH (Int.ofNat 1)
        (r1OneFormCocycle c : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1))
        (r1OneFormCocycle_d1 c)) :=
  H_dR_equiv_mkH_1 curveU1Cover1 (r1OneFormCocycle c) (r1OneFormCocycle_closed c) (r1OneFormCocycle_d1 c)

theorem ArtSysR1.stdCocycle4P3_eq_sum_cechCup (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let x1 : R1 → (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1) :=
      fun c => r1OneFormCocycle c
    let y2 : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6) :=
      fun e => stdEulerCocycle S.N e
    (S.stdCocycle4P3 P : (cechDeRhamComplex sU1xP3 rectP3Cover).obj (Int.ofNat 7)) =
      ∑ e ∈ (P * S.A.det).support,
        cechCup sU1xP3 rectP3Cover 1 6
          (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
          (P2.f (Int.ofNat 6) (y2 e)) := by
  intro P1 P2 x1 y2
  have hcup_ne : ∀ (c : R1) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 1 + 6))
      (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin rectP3Cover.m),
      cechCup sU1xP3 rectP3Cover 1 6
        (P1.f (Int.ofNat 1) (x1 c))
        (P2.f (Int.ofNat 6) (y2 e)) p q hpq α = 0 := fun c e _ _ hpq hne α =>
    cechCup_10_33_eq_zero_of_ne rectP3Cover _ _
      (fun hab hneq γ => by
        change deRhamMap _ _ (r1OneFormCocycle c _ _ hab _) = 0
        rw [r1OneFormCocycle_apply_eq_zero_of_ne c hab hneq, map_zero])
      (fun hab hneq γ => by
        change deRhamMap _ _ (stdEulerCocycle S.N e _ _ hab _) = 0
        rw [stdEulerCocycle_apply_eq_zero_of_ne S.N e hab hneq, map_zero])
      hpq hne α
  funext p q hpq α
  have hsum_eval : ∀ (s : Finset (Fin 4 →₀ ℕ))
      (F : (Fin 4 →₀ ℕ) → (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 7),
      (∑ e ∈ s, F e) p q hpq α = ∑ e ∈ s, F e p q hpq α := by
    intro s F; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  rw [hsum_eval]
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    rw [S.stdCocycle4P3_apply_43 P hP α]
    have hcup_sum : (∑ e ∈ (P * S.A.det).support,
          cechCup sU1xP3 rectP3Cover 1 6
            (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
            (P2.f (Int.ofNat 6) (y2 e)) 4 3 ⟨rfl⟩ α) =
        ∑ e ∈ (P * S.A.det).support,
          dtMulOmegaP3 (α 0) (opensInter_le rectP3Cover.open_ α 0)
            (secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (fromR1P3 (α 0) ((P * S.A.det).coeff e)) *
              ((permDetR (Sec sU1xP3 (opensInter rectP3Cover.open_ α)) α *
                  ∏ j : Fin 4, secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (coordP3 (α 0) j) ^ e j) *
                ∏ r : Fin 4, ((by
                  have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
                    have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
                    rwa [← S.open32_std_eq_rectP3 (α r)] at h0
                  have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r))
                    (opensInter_le rectP3Cover.open_ α 0) hle
                  simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1 :
                  IsUnit (secRes sU1xP3 (opensInter_le rectP3Cover.open_ α 0) (coordP3 (α 0) (α r)) ^ S.N))).unit⁻¹.1)) :=
      Finset.sum_congr rfl fun e _ => artClassU1xP3_cup_43 S ((P * S.A.det).coeff e) e α
    rw [hcup_sum, ← dtMulOmegaP3_sum]
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    have hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    have hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ((α r).castAdd 4)))) := fun r => by
      have hle : W ≤ S.open32 ((α r).castAdd 4, α r) := by
        have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
        rwa [← S.open32_std_eq_rectP3 (α r)] at h0
      exact S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
    rw [S.matScalar_eq_of_isUnit P k0 hk0 (fun r => (α r).castAdd 4) hu, S.detQ8_castAdd α]
    congr 1
    have hprod_inv : (∏ r : Fin 4, (hu r).unit⁻¹.1) =
        ∏ r : Fin 4, ((by
          have h1 := hu r; simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1 :
          IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N))).unit⁻¹.1 :=
      Finset.prod_congr rfl fun r _ => by
        have heq : secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ((α r).castAdd 4))) =
            secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N := by
          rw [S.g8_castAdd, map_pow, dehomP3_X, map_pow]
        have hmul : (hu r).unit⁻¹.1 * secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N = 1 := by
          rw [← heq]; exact (hu r).val_inv_mul
        have hu' : IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := by rw [← heq]; exact hu r
        exact hu'.mul_right_cancel (hmul.trans hu'.val_inv_mul.symm)
    rw [hprod_inv]
    have hpoly_exp : secRes sU1xP3 hk0 (dehomP3 k0 (P * (permDetR (MvPolynomial (Fin 4) R1) α * S.A.det))) =
        permDetR (Sec sU1xP3 W) α *
          ∑ e ∈ (P * S.A.det).support,
            secRes sU1xP3 hk0 (fromR1P3 k0 ((P * S.A.det).coeff e)) *
              ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j := by
      rw [show P * (permDetR (MvPolynomial (Fin 4) R1) α * S.A.det) =
          permDetR (MvPolynomial (Fin 4) R1) α * (P * S.A.det) by ring,
        map_mul, map_mul, permDetR_map (dehomP3 k0), permDetR_map_algHom (secRes sU1xP3 hk0)]
      congr 1
      conv_lhs => rw [(P * S.A.det).as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, dehomP3_C,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
      congr 1; refine Finset.prod_congr rfl fun j _ => by rw [map_pow, dehomP3_X, map_pow]
    rw [hpoly_exp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  · have hL0 : S.stdCocycle4P3 P p q hpq α = 0 := by
      have href := refinementMap_apply sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7 p q hpq
        (S.matCocycle32 P) α
      exact href.trans (by
        rw [S.matCocycle32_apply_eq_zero_of_ne P hpq h43]
        exact map_zero (deRhamSecRes sU1xP3 _ p))
    rw [hL0]
    symm
    exact Finset.sum_eq_zero fun e _ => hcup_ne ((P * S.A.det).coeff e) e hpq h43 α

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3StdSumBundle where
  r1OneFormClass_zero := FptGysinBindP3.r1OneFormClass_zero
  r1OneFormCocycle_d1 := FptGysinBindP3.r1OneFormCocycle_d1
  r1OneFormClass_eq_mkH1 := FptGysinBindP3.r1OneFormClass_eq_mkH1
  stdCocycle4P3_eq_sum_cechCup := FptGysinBindP3.ArtSysR1.stdCocycle4P3_eq_sum_cechCup
