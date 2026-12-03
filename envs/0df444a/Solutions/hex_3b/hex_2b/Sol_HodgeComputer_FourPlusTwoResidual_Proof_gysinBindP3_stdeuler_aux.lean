-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:50:59.74109+00:00
-- url     : https://prove2.me/submissions/3a7d547f-1fc5-40c6-bc04-64a5532071f3

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma p3Chart_overlap (k ℓ : Fin 4) :
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.p3Chart_overlap k ℓ
private lemma fromR1P3_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1) :
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.fromR1P3_eq_on_overlap k ℓ hk hℓ a
private lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_self k
private lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X k j
private lemma dehomP3_X_self (k : Fin 4) : dehomP3 k (MvPolynomial.X k) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X_self k
private lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_C k a
private lemma coordP3_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_overlap k ℓ hk hℓ
private lemma dehomP3_homog_trans (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_homog_trans k ℓ hk hℓ hP
private lemma piTK_preimage_p3Open (k : Fin 4) : piTK ⁻¹ᵁ p3Open k = tkOpen4 k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.piTK_preimage_p3Open k
private lemma idPiU1_preimage_rectP3 (k : Fin 4) : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.idPiU1_preimage_rectP3 k
private lemma secPullback_idPiU1_fromR1P3 (k : Fin 4) (a : R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_fromR1P3 k a
private lemma secPullback_idPiU1_coordP3 (k j : Fin 4) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_coordP3 k j
private lemma secPullback_idPiU1_dehomP3 (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_dehomP3 k P

private lemma omegaP3_P3_chart_change (k ℓ : Fin 4) {W : P3_K.Opens} (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) :
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3_P3_chart_change k ℓ hk hℓ
private lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3Rect_chart_change k ℓ hk hℓ
private lemma deRhamPullback_idPiU1_omegaP3Rect (k : Fin 4) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.deRhamPullback_idPiU1_omegaP3Rect k _
private lemma dtMulOmegaP3_res (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (c : Sec sU1xP3 W) :
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) = dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_res k hW hVW c
private lemma dtMulOmegaP3_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 ℓ hℓ c = dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_chart_change k ℓ hk hℓ c
private lemma dtMulOmegaP3_zero (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) : dtMulOmegaP3 k hW 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zero k hW
private lemma dtMulOmegaP3_add (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c₁ c₂ : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_add k hW c₁ c₂
private lemma dtMulOmegaP3_zsmul (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (n : ℤ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zsmul k hW n c
private lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.dtMulOmegaP3_sum s k hW c
private lemma p3ChartRing_mem_adjoin (k : Fin 4) (x : P3ChartRing k) :
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.p3ChartRing_mem_adjoin k x
private lemma totDiff_dtMulOmegaP3_of_isLocalization (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (g : Sec sU1xP3 (rectP3 k))
    (hloc : letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) := (secRes sU1xP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xP3 W)) (c : Sec sU1xP3 W) :
    deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.totDiff_dtMulOmegaP3_of_isLocalization k hW g hloc c

private lemma permDetR_id.{u} (R : Type u) [CommRing R] : permDetR R id = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_id R
private lemma permDetR_map.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map φ α
private lemma permDetR_map_algHom.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) : φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map_algHom φ α
private lemma permDetR_eq_zero_of_not_injective.{u} {R : Type u} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_eq_zero_of_not_injective hα
private lemma permDetR_of_perm.{u} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    permDetR R σ = (Equiv.Perm.sign σ : R) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_of_perm σ
private lemma bridge6_art_eq_zero_of_not_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : ¬ Function.Injective j) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_eq_zero_of_not_injective f q5 wu hj
private lemma bridge6_art_of_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : Function.Injective j)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_of_injective f q5 wu hj u0 u1 u4 u5
private lemma laplace_col0_comb_eq_zero.{u} {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.laplace_col0_comb_eq_zero g Q c hcomb
private lemma p3Open_inf_eq_basicOpen (k ℓ : Fin 4) :
    p3Open ℓ ⊓ p3Open k = P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.p3Open_inf_eq_basicOpen k ℓ
private lemma ArtSysR1.d8_castAdd (S : ArtSysR1) (i : Fin 4) : S.d8 (i.castAdd 4) = S.N :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.d8_castAdd S i
private lemma ArtSysR1.g8_homog (S : ArtSysR1) (a : Fin 8) : (S.g8 a).IsHomogeneous (S.d8 a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_homog S a
private lemma ArtSysR1.g8_eq_sum (S : ArtSysR1) (a : Fin 8) : S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_eq_sum S a
private lemma ArtSysR1.detQ8_natAdd (S : ArtSysR1) (j : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_natAdd S j
private lemma ArtSysR1.detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_castAdd S i
private lemma ArtSysR1.P_mul_detQ8_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (a : Fin 4 → Fin 8) :
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.P_mul_detQ8_homog S P hP a
private lemma ArtSysR1.isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.isUnit_g8_on_inter S hk0 hak
private lemma ArtSysR1.cov32_opensInter_isLocalization (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32) :
    let k0 := (ArtSysR1.e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.cov32_opensInter_isLocalization S α
private lemma ArtSysR1.matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a = secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_eq_of_isUnit S P k hW a hu
private lemma ArtSysR1.matScalar_res (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_res S P k hW hVW a hu
private lemma ArtSysR1.dtMulOmegaP3_matScalar_chart_change (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8) :
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.dtMulOmegaP3_matScalar_chart_change S P hP k ℓ hk hℓ a
private lemma ArtSysR1.matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matCocycle32_apply_eq_zero_of_ne S P hpq hne α

private lemma isUnit_inv_unique {R : Type*} [CommRing R] {x : R} (u₁ u₂ : IsUnit x) :
    u₁.unit⁻¹.1 = u₂.unit⁻¹.1 := by
  have h1 : u₁.unit = u₂.unit := Units.ext (u₁.unit_spec.trans u₂.unit_spec.symm)
  rw [h1]

private lemma kaehler_span_p3Open (k : Fin 4) (a : Sec sP3 (p3Open k)) :
    KaehlerDifferential.D K (Sec sP3 (p3Open k)) a ∈
      Submodule.span (Sec sP3 (p3Open k))
        (Set.range fun j : Fin 4 => KaehlerDifferential.D K (Sec sP3 (p3Open k))
          (p3ChartSecEquiv k (p3CoordAlg k j))) := by
  let A := Sec sP3 (p3Open k)
  let M := Submodule.span A (Set.range fun j : Fin 4 =>
    KaehlerDifferential.D K A (p3ChartSecEquiv k (p3CoordAlg k j)))
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]; exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M; rw [Derivation.map_algebraMap]; exact M.zero_mem }
  have ha : a = p3ChartSecEquiv k ((p3ChartSecEquiv k).symm a) := ((p3ChartSecEquiv k).apply_symm_apply a).symm
  rw [ha]
  have hmem := p3ChartRing_mem_adjoin k ((p3ChartSecEquiv k).symm a)
  refine Algebra.adjoin_induction ?_
    (fun c => by rw [AlgEquiv.commutes]; exact subA.algebraMap_mem c)
    (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
    (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hmem
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Vertical `d_dR` vanishes on every multiple of `omegaP3_P3 k` over any localization of `p3Open k`. -/
lemma totDiff_omegaP3_P3_of_isLocalization (k : Fin 4) {W : P3_K.Opens} (hW : W ≤ p3Open k)
    (g : Sec sP3 (p3Open k))
    (hloc : letI : Algebra (Sec sP3 (p3Open k)) (Sec sP3 W) := (secRes sP3 hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 W))
    (c : Sec sP3 W) :
    deRhamTotalDiff K (Sec sP3 W) (c • (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1) = 0 := by
  let A := Sec sP3 W
  let res := secRes sP3 hW
  let dy : Fin 4 → ExteriorAlgebra A (KaehlerDifferential K A) :=
    fun j => ExteriorAlgebra.ι A (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k j))))
  have hdy_k : dy k = 0 := by
    dsimp only [dy]; rw [p3CoordAlg_self, map_one, map_one, Derivation.map_one_eq_zero, map_zero]
  have hω_eq : (deRhamSecRes sP3 hW 3 (omegaP3_P3 k)).1 =
      ((-1 : K) ^ k.1) • (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) := by
    change deRhamAlgMap res (omegaP3_P3 k).1 = _
    change deRhamAlgMap res (((-1 : K) ^ k.1) • _) = _
    simp only [map_smul, map_mul, deRhamAlgMap_ι, kaehlerMap_D]
    rfl
  have hdy_sq : ∀ j : Fin 4, dy j * dy j = 0 := fun j => ExteriorAlgebra.ι_sq_zero _
  have hanti : ∀ x y : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    fun x y => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hkill_dy : ∀ j : Fin 4,
      dy j * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [hdy_k, zero_mul]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      subst hr
      fin_cases r
      · change dy (k.succAbove 0) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hdy_sq, zero_mul, zero_mul]
      · change dy (k.succAbove 1) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 1))))) _,
          neg_mul, mul_assoc (dy (k.succAbove 0)), hdy_sq, mul_zero, neg_zero, zero_mul]
      · change dy (k.succAbove 2) * (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0
        rw [← mul_assoc, ← mul_assoc, hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2))))) _,
          neg_mul, mul_assoc (dy (k.succAbove 0)), hanti (KaehlerDifferential.D K A (res (p3ChartSecEquiv k (p3CoordAlg k (k.succAbove 2))))) _,
          mul_neg, neg_neg, mul_assoc (dy (k.succAbove 0)), mul_assoc (dy (k.succAbove 1)),
          hdy_sq, mul_zero, mul_zero]
  have hD_kill : ∀ a : A,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) *
        (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    let Z : Submodule A (KaehlerDifferential K A) :=
      { carrier := {ω | ExteriorAlgebra.ι A ω *
          (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change ExteriorAlgebra.ι A (x + y) * _ = 0
          rw [map_add, add_mul, hx, hy, add_zero]
        smul_mem' := fun r {x} hx => by
          change ExteriorAlgebra.ι A (r • x) * _ = 0
          rw [map_smul, smul_mul_assoc, hx, smul_zero] }
    have hres_mem : ∀ x : Sec sP3 (p3Open k), KaehlerDifferential.D K A (res x) ∈ Z := by
      intro x
      have hx := kaehler_span_p3Open k x
      rw [← kaehlerMap_D res x]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; rw [kaehlerMap_D]; exact hkill_dy j
      · rw [map_zero]; exact Z.zero_mem
      · intro u v _ _ hu hv; rw [map_add]; exact Z.add_mem hu hv
      · intro r u _ hu; rw [kaehlerMap_smul]; exact Z.smul_mem (res r) hu
    intro a
    let _ : Algebra (Sec sP3 (p3Open k)) A := res.toRingHom.toAlgebra
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (M := Submonoid.powers g) (S := A) a
    have ha_eq : res s.1 * a = res x := by rw [mul_comm]; exact hxs
    have hDa := congrArg (KaehlerDifferential.D K A) ha_eq
    rw [Derivation.leibniz] at hDa
    have hs_unit : IsUnit (res s.1) := IsLocalization.map_units (S := A) s
    have hD_prod : res s.1 • KaehlerDifferential.D K A a ∈ Z := by
      have hsub : res s.1 • KaehlerDifferential.D K A a =
          KaehlerDifferential.D K A (res x) - a • KaehlerDifferential.D K A (res s.1) := by
        rw [← hDa]; abel
      rw [hsub]
      exact Z.sub_mem (hres_mem x) (Z.smul_mem a (hres_mem s.1))
    have hfinal := Z.smul_mem hs_unit.unit⁻¹.1 hD_prod
    rwa [smul_smul, hs_unit.val_inv_mul, one_smul] at hfinal
  have hd_dy : ∀ j : Fin 4, deRhamTotalDiff K A (dy j) = 0 := fun j =>
    deRhamTotalDiff_ι_D K A (res (p3ChartSecEquiv k (p3CoordAlg k j)))
  have hd_prod : deRhamTotalDiff K A (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2)) = 0 := by
    rw [deRhamTotalDiff_mul, deRhamTotalDiff_mul, hd_dy, hd_dy, hd_dy]; simp
  rw [hω_eq, smul_comm c ((-1 : K) ^ k.1), map_smul, deRhamTotalDiff_smul, hd_prod, smul_zero, add_zero]
  change ((-1 : K) ^ k.1) • (ExteriorAlgebra.ι A (KaehlerDifferential.D K A c) *
    (dy (k.succAbove 0) * dy (k.succAbove 1) * dy (k.succAbove 2))) = 0
  rw [hD_kill c, smul_zero]

lemma p3StdCover_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 4) :
    ∃ g : Sec sP3 (p3Open (α 0)),
      letI : Algebra (Sec sP3 (p3Open (α 0))) (Sec sP3 (opensInter p3StdCover.open_ α)) :=
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sP3 (opensInter p3StdCover.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_p3Open (α 0))
    (fun i => p3StdCover.open_ (α i))
    (fun i => ⟨p3ChartSecEquiv (α 0) (p3CoordAlg (α 0) (α i)), p3Open_inf_eq_basicOpen (α 0) (α i)⟩)
    (le_refl _)

lemma stdEulerScalar_eq_of_isUnit (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1 := by
  unfold stdEulerScalar
  exact dif_pos hu

lemma stdEulerScalar_res (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W V : P3_K.Opens}
    (hW : W ≤ p3Open k) (hVW : V ≤ W) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    secRes sP3 hVW (stdEulerScalar N e k hW α) = stdEulerScalar N e k (hVW.trans hW) α := by
  have hcomp : ∀ x, secRes sP3 hVW (secRes sP3 hW x) = secRes sP3 (hVW.trans hW) x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hVW hW) x
  have huV : ∀ r : Fin 4, IsUnit (secRes sP3 (hVW.trans hW) (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) := fun r => by
    rw [← hcomp, ← map_pow]; exact (hu r).map (secRes sP3 hVW).toRingHom
  rw [stdEulerScalar_eq_of_isUnit N e k hW α hu, stdEulerScalar_eq_of_isUnit N e k (hVW.trans hW) α huV,
    map_mul, map_mul, permDetR_map_algHom (secRes sP3 hVW), map_prod, map_prod]
  refine congrArg₂ (· * ·)
    (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [map_pow, hcomp]))
    (Finset.prod_congr rfl fun r _ => ?_)
  have hmul := congrArg (secRes sP3 hVW) (hu r).val_inv_mul
  rw [map_mul, map_pow, hcomp, map_one] at hmul
  exact (huV r).mul_right_cancel (hmul.trans (huV r).val_inv_mul.symm)

lemma stdEulerForm_chart_change {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) (k ℓ : Fin 4) {W : P3_K.Opens}
    (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) (α : Fin 4 → Fin 4) :
    stdEulerScalar N e ℓ hℓ α • deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      stdEulerScalar N e k hk α • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) := by
  rw [omegaP3_P3_chart_change k ℓ hk hℓ, smul_smul]
  congr 1
  obtain ⟨hL_inv0, hcoord0⟩ := p3Chart_overlap k ℓ
  have hW : W ≤ p3Open k ⊓ p3Open ℓ := le_inf hk hℓ
  have hck : ∀ x, secRes sP3 hW (secRes sP3 inf_le_left x) = secRes sP3 hk x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) x
  have hcℓ : ∀ x, secRes sP3 hW (secRes sP3 inf_le_right x) = secRes sP3 hℓ x :=
    fun x => AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) x
  set L := secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
  set Linv := secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
  have hL_inv : L * Linv = 1 := by
    have h := congrArg (secRes sP3 hW) hL_inv0
    simpa only [map_mul, map_one, hck, hcℓ] using h
  have hLinv_L : Linv * L = 1 := by rwa [mul_comm]
  have hL_unit : IsUnit L := ⟨⟨L, Linv, hL_inv, hLinv_L⟩, rfl⟩
  have hcoord : ∀ j : Fin 4, secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) := fun j => by
    have h := congrArg (secRes sP3 hW) (hcoord0 j)
    simpa only [map_mul, hck, hcℓ] using h
  have hu_iff : (∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N)) ↔
      (∀ r : Fin 4, IsUnit (secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) := by
    constructor
    · intro h r; have hr := h r; rw [hcoord (α r), mul_pow] at hr; exact (IsUnit.mul_iff.mp hr).2
    · intro h r; rw [hcoord (α r), mul_pow]; exact (hL_unit.pow N).mul (h r)
  by_cases huk : ∀ r : Fin 4, IsUnit (secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)
  · have huℓ : ∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N) := hu_iff.mpr huk
    rw [stdEulerScalar_eq_of_isUnit N e ℓ hℓ α huℓ, stdEulerScalar_eq_of_isUnit N e k hk α huk]
    have hnum : (∏ j : Fin 4, secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) ^ e j) =
        L ^ (4 * N - 4) * ∏ j : Fin 4, secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j := by
      simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
    have hinv : ∀ r : Fin 4, (huℓ r).unit⁻¹.1 = Linv ^ N * (huk r).unit⁻¹.1 := fun r => by
      apply (huℓ r).mul_right_cancel
      rw [(huℓ r).val_inv_mul, hcoord (α r), mul_pow]
      symm
      calc Linv ^ N * (huk r).unit⁻¹.1 *
            (L ^ N * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)
          = (Linv * L) ^ N *
              ((huk r).unit⁻¹.1 * secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N) := by
            rw [mul_pow]; ring
        _ = 1 := by rw [hLinv_L, one_pow, (huk r).val_inv_mul, mul_one]
    have hden : (∏ r : Fin 4, (huℓ r).unit⁻¹.1) =
        Linv ^ (4 * N) * ∏ r : Fin 4, (huk r).unit⁻¹.1 := by
      simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm N 4]
    rw [hnum, hden]
    have hLcancel : L ^ (4 * N - 4) * Linv ^ (4 * N) * L ^ 4 = 1 := by
      calc L ^ (4 * N - 4) * Linv ^ (4 * N) * L ^ 4
          = (L ^ (4 * N - 4) * L ^ 4) * Linv ^ (4 * N) := by ring
        _ = L ^ (4 * N) * Linv ^ (4 * N) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = (L * Linv) ^ (4 * N) := (mul_pow _ _ _).symm
        _ = 1 := by rw [hL_inv, one_pow]
    linear_combination
      ((permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hk (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (huk r).unit⁻¹.1) * hLcancel
  · have huℓ : ¬ ∀ r : Fin 4, IsUnit (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ (α r))) ^ N) :=
      fun h => huk (hu_iff.mp h)
    unfold stdEulerScalar
    simp only [huℓ, huk, ↓reduceDIte, zero_mul]

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3StdEulerAuxBundle where
  totDiff_omegaP3_P3_of_isLocalization := FptGysinBindP3.totDiff_omegaP3_P3_of_isLocalization
  p3StdCover_opensInter_isLocalization := FptGysinBindP3.p3StdCover_opensInter_isLocalization
  stdEulerScalar_eq_of_isUnit := FptGysinBindP3.stdEulerScalar_eq_of_isUnit
  stdEulerScalar_res := FptGysinBindP3.stdEulerScalar_res
  stdEulerForm_chart_change := FptGysinBindP3.stdEulerForm_chart_change
