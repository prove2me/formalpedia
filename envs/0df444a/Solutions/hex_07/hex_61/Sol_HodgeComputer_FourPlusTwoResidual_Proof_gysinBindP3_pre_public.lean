-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_pre_public
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:50:55.790697+00:00
-- url     : https://prove2.me/submissions/8f8713a7-ccfe-42e6-a73c-f2f4e34b4466

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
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

private lemma cechDiff_eq_zero_of_apply_eq_zero_P3 {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {m : ℕ} {V : Fin m → X.Opens} {p q : ℕ} {c : cechObj sX V p q}
    (hc : ∀ α, c α = 0) (α : Fin (q + 2) → Fin m) :
    cechDiff sX V p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

private lemma isUnit_inv_unique {R : Type*} [CommRing R] {x : R} (u₁ u₂ : IsUnit x) :
    u₁.unit⁻¹.1 = u₂.unit⁻¹.1 := by
  have h1 : u₁.unit = u₂.unit := Units.ext (u₁.unit_spec.trans u₂.unit_spec.symm)
  rw [h1]

lemma gensArtR1_homog (j : Fin 4) : (gensArtR1 j).IsHomogeneous (degsArt4 j) := by
  have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
    funext i; simp [zVars, zPolyToR1]
  fin_cases j
  · change (MvPolynomial.map zPolyToR1 (polyQ2 zVars)).IsHomogeneous 2
    rw [map_polyQ2, hz]; exact polyQ2_isHomogeneous zVarsR1
  · change (MvPolynomial.map zPolyToR1 (polyCurveH zVars)).IsHomogeneous 3
    rw [map_polyCurveH, hz]; exact polyCurveH_isHomogeneous zVarsR1
  · change (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)).IsHomogeneous 4
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 4) (3 : R1)).mul ((polyQ1_isHomogeneous zVarsR1).pow 2)
    rwa [zero_add] at h1
  · change (MvPolynomial.map zPolyToR1 (polyG2 zVars)).IsHomogeneous 4
    rw [map_polyG2, hz]; exact polyG2_isHomogeneous zVarsR1

lemma r1OneFormCocycle_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) :
    (r1OneFormCocycle c p q hpq : cechObj (curveU1.ι ≫ sC) curveU1Cover1.open_ p q) = 0 := by
  unfold r1OneFormCocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma r1OneFormCocycle_apply_eq_zero_of_ne (c : R1) {p q : ℕ} (hpq : PLift (p + q = 1))
    (hne : ¬ (p = 1 ∧ q = 0)) (α : Fin (q + 1) → Fin curveU1Cover1.m) :
    r1OneFormCocycle c p q hpq α = 0 :=
  congrFun (r1OneFormCocycle_eq_zero_of_ne c hpq hne) α

lemma r1OneFormCocycle_closed (c : R1) :
    (cechDeRhamBicomplex (curveU1.ι ≫ sC) curveU1Cover1).totD 1 (r1OneFormCocycle c) = 0 := by
  funext p q hpq
  have hpq' : p + q = 2 := hpq.down
  by_cases h20 : p = 2 ∧ q = 0
  · rcases h20 with ⟨rfl, rfl⟩
    funext α
    change deRhamDiff K _ 1 (r1OneFormCocycle c 1 0 ⟨rfl⟩ α) + 0 = 0
    rw [add_zero]
    unfold r1OneFormCocycle
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [← deRhamMap_diff]
    suffices hd0 : deRhamDiff K (Sec (curveU1.ι ≫ sC) ⊤) 1 (r1OneFormSec c) = 0 by
      rw [hd0, map_zero]
    apply Subtype.ext
    change deRhamTotalDiff K (Sec (curveU1.ι ≫ sC) ⊤)
      (r1SecEquiv c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (r1SecEquiv tParamR1))) = 0
    rw [deRhamTotalDiff_smul, deRhamTotalDiff_ι_D, smul_zero, add_zero]
    have hDc : KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv c) =
        r1SecEquiv (derR1 c) • KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1) := by
      change KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv.toAlgHom c) = _
      rw [← kaehlerMap_D r1SecEquiv.toAlgHom c, kaehler_D_R1 c, kaehlerMap_smul, kaehlerMap_D]; rfl
    change ExteriorAlgebra.ι _ (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv c)) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K (Sec (curveU1.ι ≫ sC) ⊤) (r1SecEquiv tParamR1)) = 0
    rw [hDc, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]
  · by_cases h11 : p = 1 ∧ q = 1
    · rcases h11 with ⟨rfl, rfl⟩
      funext α
      have h0 : r1OneFormCocycle c 0 1 ⟨rfl⟩ α = 0 :=
        r1OneFormCocycle_apply_eq_zero_of_ne c ⟨rfl⟩ (by decide) α
      change deRhamDiff K _ 0 (r1OneFormCocycle c 0 1 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (1 : ℕ) • cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 0
          (r1OneFormCocycle c 1 0 ⟨rfl⟩) α = 0
      rw [h0]
      simp only [map_zero, zero_add]
      suffices hcech : cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 1 0
          (r1OneFormCocycle c 1 0 ⟨rfl⟩) α = 0 by rw [hcech, smul_zero]
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
        deRhamSecRes (curveU1.ι ≫ sC) (opensInter_le_face curveU1Cover1.open_ α i) 1
          (r1OneFormCocycle c 1 0 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      rw [Fin.sum_univ_two]
      unfold r1OneFormCocycle
      rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_zsmul, neg_one_zsmul]
      simp_rw [← LinearMap.comp_apply, deRhamSecRes_comp]
      exact add_neg_cancel _
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q'
              (r1OneFormCocycle c 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (r1OneFormCocycle_apply_eq_zero_of_ne c ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec (curveU1.ι ≫ sC) (opensInter curveU1Cover1.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff (curveU1.ι ≫ sC) curveU1Cover1.open_ 0 q'
              (r1OneFormCocycle c 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' => omega

lemma sum_diagExpP3 {N : ℕ} (hN : 1 ≤ N) : ∑ j : Fin 4, diagExpP3 N j = 4 * N - 4 := by
  rw [Fin.sum_univ_four]
  simp only [diagExpP3_apply]
  omega

lemma isUnit_p3Coord_on_inter {k0 ℓ : Fin 4} {W : P3_K.Opens}
    (hk0 : W ≤ p3Open k0) (hℓ : W ≤ p3Open ℓ) :
    IsUnit (secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) := by
  obtain ⟨hL_inv, _⟩ := p3Chart_overlap k0 ℓ
  have hW : W ≤ p3Open k0 ⊓ p3Open ℓ := le_inf hk0 hℓ
  have hmul := congrArg (secRes sP3 hW) hL_inv
  rw [map_mul, map_one] at hmul
  have hc1 : secRes sP3 hW (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k0))) =
      secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k0)) :=
    AlgHom.congr_fun (secRes_comp sP3 hW inf_le_right) _
  have hc2 : secRes sP3 hW (secRes sP3 inf_le_left (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ))) =
      secRes sP3 hk0 (p3ChartSecEquiv k0 (p3CoordAlg k0 ℓ)) :=
    AlgHom.congr_fun (secRes_comp sP3 hW inf_le_left) _
  rw [hc1, hc2] at hmul
  exact ⟨⟨_, _, by rwa [mul_comm], hmul⟩, rfl⟩

lemma stdEulerScalar_eq_of_isUnit (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1 := by
  unfold stdEulerScalar
  exact dif_pos hu

lemma stdEulerCocycle_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) :
    (stdEulerCocycle N e p q hpq : cechObj sP3 p3StdCover.open_ p q) = 0 := by
  unfold stdEulerCocycle
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma stdEulerCocycle_apply_eq_zero_of_ne (N : ℕ) (e : Fin 4 →₀ ℕ) {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 3 ∧ q = 3)) (α : Fin (q + 1) → Fin p3StdCover.m) :
    stdEulerCocycle N e p q hpq α = 0 :=
  congrFun (stdEulerCocycle_eq_zero_of_ne N e hpq hne) α

lemma stdEulerCocycle_apply_id_eq {N : ℕ} (e : Fin 4 →₀ ℕ) :
    let hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
      opensInter_le p3StdCover.open_ id 0
    let hu : ∀ j : Fin 4, IsUnit (secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ N) :=
      fun j => (isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ id j)).pow N
    stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4) =
      ((∏ j : Fin 4, secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j)) ^ e j) *
        ∏ j : Fin 4, (hu j).unit⁻¹.1) • deRhamSecRes sP3 hk0 3 (omegaP3_P3 0) := by
  intro hk0 hu
  unfold stdEulerCocycle
  rw [dif_pos ⟨rfl, rfl⟩]; simp only [id_eq]
  rw [stdEulerScalar_eq_of_isUnit N e 0 hk0 id hu, permDetR_id, one_mul]

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3PublicPreBundle where
  gensArtR1_homog := FptGysinBindP3.gensArtR1_homog
  r1OneFormCocycle_eq_zero_of_ne := FptGysinBindP3.r1OneFormCocycle_eq_zero_of_ne
  r1OneFormCocycle_apply_eq_zero_of_ne := FptGysinBindP3.r1OneFormCocycle_apply_eq_zero_of_ne
  r1OneFormCocycle_closed := FptGysinBindP3.r1OneFormCocycle_closed
  sum_diagExpP3 := FptGysinBindP3.sum_diagExpP3
  isUnit_p3Coord_on_inter := FptGysinBindP3.isUnit_p3Coord_on_inter
  stdEulerCocycle_eq_zero_of_ne := FptGysinBindP3.stdEulerCocycle_eq_zero_of_ne
  stdEulerCocycle_apply_eq_zero_of_ne := FptGysinBindP3.stdEulerCocycle_apply_eq_zero_of_ne
  stdEulerCocycle_apply_id_eq := fun {_} e _ => FptGysinBindP3.stdEulerCocycle_apply_id_eq e
