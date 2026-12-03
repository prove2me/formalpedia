-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_avg
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:58:23.861155+00:00
-- url     : https://prove2.me/submissions/3bef1a47-a5df-4c7a-b206-7cf030e02893

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg
import Theorems.hex_6d.hex_dd.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_bridge_aux

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma secRes_secPullback_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a = _
  rw [Scheme.Hom.appLE_map]; rfl

private lemma secPullback_secRes_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a = _
  rw [Scheme.Hom.map_appLE]; rfl

private lemma secPullback_comp_apply {X Y Z : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sZ : Z ⟶ SpecK}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hVW : W ≤ f ⁻¹ᵁ V) (hWU : V ≤ g ⁻¹ᵁ U) (a : Sec sZ U) :
    secPullback hf hVW (secPullback hg hWU a) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hVW.trans (f.preimage_mono hWU)) a :=
  KunnethPullbackAux.appLE_appLE_apply f g U V W hWU hVW a

private lemma specMap_appLE_top {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
  Scheme.Hom.appLE_eq_app (Spec.map f)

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

private lemma idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_ι
private lemma idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₁
private lemma idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_π₂
private lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK
private lemma idOmegaU1_preimage_rectOpen (k : Fin 4) : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_preimage_rectOpen k
private lemma secPullback_idOmegaU1_fromR1 (k : Fin 4) (a : R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_fromR1 k a
private lemma secPullback_idOmegaU1_coordRect (k j : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_coordRect k j
private lemma secPullback_idOmegaU1_uRect (k : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) = zeta3K • uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_uRect k
private lemma secPullback_idOmegaU1_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.secPullback_idOmegaU1_dehom k P
private lemma deRhamPullback_idOmegaU1_omegaTK3Rect (k : Fin 4) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3 (omegaTK3Rect k) =
      zeta3K • omegaTK3Rect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.deRhamPullback_idOmegaU1_omegaTK3Rect k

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

private lemma ArtSysR1.matCocycle32_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totD 7 (S.matCocycle32 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.matCocycle32_closed S P hP
private lemma ArtSysR1.artCocycle16P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totD 7 (S.artCocycle16P3 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_closed S P hP
private lemma ArtSysR1.stdCocycle4P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_closed S P hP
private lemma ArtSysR1.artCocycle16P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter S.covArt16P3.open_ α
    let hk0 : W ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    S.artCocycle16P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (e16.symm (α r)).1.natAdd 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_apply_43 S P hP α
private lemma ArtSysR1.stdCocycle4P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 4) :
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_apply_43 S P hP α

private lemma ArtSysR1.artClassU1xP3_eq_artCocycle16P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.covArt16P3 7
        ((cechDeRhamComplex sU1xP3 S.covArt16P3).mkH 7 (S.artCocycle16P3 P) (S.artCocycle16P3_closed P hP)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.artClassU1xP3_eq_artCocycle16P3 S P hP
private lemma dehom_gensArtR1 (k j : Fin 4) : dehom k (gensArtR1 j) = cov6Gen (fRect k) (q5Rect k) (artIdx j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.dehom_gensArtR1 k j
private lemma testNumR1P3_isHomogeneous : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.testNumR1P3_isHomogeneous
private lemma dehom_testNumR1P3 (k : Fin 4) :
    dehom k testNumR1P3 = -(dehom k Q1_R1) * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * ftRect k 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.dehom_testNumR1P3 k
private lemma idOmegaU1_preimage_covArt16 (a : Fin 16) : idOmegaU1 ⁻¹ᵁ covArt16.open_ a = covArt16.open_ a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.idOmegaU1_preimage_covArt16 a
private lemma idPiU1_preimage_covArt16P3 (S : ArtSysR1) (hf : S.f = gensArtR1) (a : Fin 16) :
    idPiU1 ⁻¹ᵁ S.covArt16P3.open_ a = covArt16.open_ a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.idPiU1_preimage_covArt16P3 S hf a
private lemma deRhamPullback_idOmegaU1_dtMulOmegaTK4 (k : Fin 4) {V W : U1_x_TK.Opens}
    (hV : V ≤ rectOpen k) (hW : W ≤ rectOpen k) (hWV : W ≤ idOmegaU1 ⁻¹ᵁ V) (c : Sec sU1xTK V) :
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWV) 4 (dtMulOmegaTK4 k hV c) =
      dtMulOmegaTK4 k hW (zeta3K • secPullback idOmegaU1_comp_sU1xTK hWV c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.deRhamPullback_idOmegaU1_dtMulOmegaTK4 k hV hW hWV c
private lemma deRhamPullback_idPiU1_dtMulOmegaP3 (k : Fin 4) {V : U1_x_P3.Opens} {W : U1_x_TK.Opens}
    (hV : V ≤ rectP3 k) (hW : W ≤ rectOpen k) (hWV : W ≤ idPiU1 ⁻¹ᵁ V) (c : Sec sU1xP3 V) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 4 (dtMulOmegaP3 k hV c) =
      dtMulOmegaTK4 k hW (-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.deRhamPullback_idPiU1_dtMulOmegaP3 k hV hW hWV c

private lemma omega_avg_cubic_poly_alg {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (ζ : L) (hζ0 : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    (φ : A →ₐ[L] A) (C U Q1 P4 : A)
    (hC : φ C = C) (hU : φ U = ζ • U) (hQ1 : φ Q1 = Q1) (hP4 : φ P4 = P4) :
    C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) +
      ζ • φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) +
      ζ • φ (ζ • φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4))) =
    3 * U ^ 2 * (-(Q1 * P4 * C)) := by
  have hω_poly : φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) =
      ((ζ ^ 3) • U ^ 3 - (ζ ^ 2) • (U ^ 2 * Q1) + ζ • (U * Q1 ^ 2)) * P4 := by
    simp only [map_mul, map_add, map_sub, map_pow, hU, hQ1, hP4, smul_pow, smul_mul_assoc]
  have hω2_poly : φ (φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      ((ζ ^ 6) • U ^ 3 - (ζ ^ 4) • (U ^ 2 * Q1) + (ζ ^ 2) • (U * Q1 ^ 2)) * P4 := by
    rw [hω_poly]
    simp only [map_mul, map_add, map_sub, map_smul, map_pow, hU, hQ1, hP4,
      smul_pow, smul_mul_assoc, smul_smul]
    congr 2; congr 1
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
  have h1 : φ (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      C * φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) := by rw [map_mul, hC]
  have h2 : φ (C * φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) =
      C * φ (φ ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) := by rw [map_mul, hC]
  rw [map_smul, h1, h2, hω2_poly, hω_poly]
  have hsmul : ∀ (r : L) (x : A), r • x = algebraMap L A r * x := fun r x => Algebra.smul_def r x
  simp only [hsmul]
  have ha0 : algebraMap L A ζ ^ 2 + algebraMap L A ζ + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap L A), ← map_add, hζ0, map_zero]
  have ha3 : algebraMap L A ζ ^ 3 = 1 := by rw [← map_pow, hζ3, map_one]
  have ha4 : algebraMap L A (ζ ^ 4) = algebraMap L A ζ := by
    rw [show ζ ^ 4 = ζ ^ 3 * ζ by ring, hζ3, one_mul]
  have ha6 : algebraMap L A (ζ ^ 6) = 1 := by
    rw [show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, hζ3, one_pow, map_one]
  have ha2 : algebraMap L A (ζ ^ 2) = algebraMap L A ζ ^ 2 := map_pow _ _ _
  have ha3' : algebraMap L A (ζ ^ 3) = 1 := by rw [hζ3, map_one]
  rw [ha6, ha4, ha3', ha2]
  linear_combination
    C * P4 * ((U ^ 3 + U * Q1 ^ 2) * ha0 + (U * Q1 ^ 2 * algebraMap L A ζ - 2 * U ^ 2 * Q1) * ha3)

private lemma bridge6Art_omega_sum_apply_43_inj (S : ArtSysR1)
    (hf : S.f = gensArtR1) (α : Fin 4 → Fin 16)
    (hj : Function.Injective (fun r : Fin 4 => (e16.symm (α r)).1)) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    let W_P3 := opensInter S.covArt16P3.open_ α
    let hk0_P3 : W_P3 ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    let hWW_ω : W ≤ idOmegaU1 ⁻¹ᵁ W := fun _ hx =>
      (mem_opensInter _ _ _).mpr fun m =>
        (le_of_eq (idOmegaU1_preimage_covArt16 (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let hWW_π : W ≤ idPiU1 ⁻¹ᵁ W_P3 := fun _ hx =>
      (mem_opensInter _ _ _).mpr fun m =>
        (le_of_eq (idPiU1_preimage_covArt16P3 S hf (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let j : Fin 4 → Fin 4 := fun r => (e16.symm (α r)).1
    let huP3 : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) :=
      fun r => S.isUnit_g8_on_inter (ak := ((j r).natAdd 4, (e16.symm (α r)).2)) hk0_P3
        (opensInter_le S.covArt16P3.open_ α r)
    dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
          (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
          (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
            (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))))) =
      -(deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4
        (dtMulOmegaP3 k0 hk0_P3
          (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
            ∏ r : Fin 4, (huP3 r).unit⁻¹.1))) := by
  intro k0 W hk0 W_P3 hk0_P3 hWW_ω hWW_π j huP3
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
  have hσ_eq : ∀ r : Fin 4, σ r = j r := fun _ => rfl
  have hres_art_unit : ∀ c : Fin 4, IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c))) := by
    intro c
    have h1 := isUnit_cov6Gen_on_inter hk0 (opensInter_le covArt16.open_ α (σ.symm c))
    have hidx : (e16.symm (α (σ.symm c))).1 = c := by
      change j (σ.symm c) = c; rw [← hσ_eq]; exact σ.apply_symm_apply c
    simpa only [hidx] using h1
  have hu0 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 0) := hres_art_unit 0
  have hu1 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 1) := hres_art_unit 1
  have hu4 : IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) 4) := hres_art_unit 3
  have hu5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0)) := hres_art_unit 2
  have hbr_eval : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR (Sec sU1xTK W) j *
        (secRes sU1xTK hk0 (ftRect k0 1) *
          (secRes sU1xTK hk0 (fRect k0 3) * secRes sU1xTK hk0 (RRect k0)) *
          (hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1)) := by
    dsimp only [bridge6Scalar]
    rw [bridge6_art_of_injective (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 (q5Rect k0))
      (secRes sU1xTK hk0 (wuRect k0)) hj hu0 hu1 hu4 hu5]
    simp only [Function.comp_apply]; ring
  rw [deRhamPullback_idOmegaU1_dtMulOmegaTK4 k0 hk0 hk0 hWW_ω,
    deRhamPullback_idOmegaU1_dtMulOmegaTK4 k0 hk0 hk0 hWW_ω,
    deRhamPullback_idPiU1_dtMulOmegaP3 k0 hk0_P3 hk0 hWW_π]
  have hneg : ∀ x : Sec sU1xTK W, -(dtMulOmegaTK4 k0 hk0 (-x)) = dtMulOmegaTK4 k0 hk0 x := fun x => by
    rw [show -(dtMulOmegaTK4 k0 hk0 (-x)) = (-1 : ℤ) • dtMulOmegaTK4 k0 hk0 (-x) by rw [neg_one_zsmul],
      ← dtMulOmegaTK4_zsmul]; congr 1; simp
  rw [hneg, ← dtMulOmegaTK4_add, ← dtMulOmegaTK4_add]
  congr 1
  let φω := secPullback idOmegaU1_comp_sU1xTK hWW_ω
  let φπ := secPullback idPiU1_comp_sU1xP3 hWW_π
  have hω_res : ∀ x : Sec sU1xTK (rectOpen k0),
      φω (secRes sU1xTK hk0 x) =
        secRes sU1xTK hk0 (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k0).symm) x) :=
    fun x => (secPullback_secRes_apply idOmegaU1_comp_sU1xTK hk0 hWW_ω x).trans
      (secRes_secPullback_apply idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k0).symm) hk0 x).symm
  have hπ_res : ∀ x : Sec sU1xP3 (rectP3 k0),
      φπ (secRes sU1xP3 hk0_P3 x) =
        secRes sU1xTK hk0 (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k0).symm) x) :=
    fun x => (secPullback_secRes_apply idPiU1_comp_sU1xP3 hk0_P3 hWW_π x).trans
      (secRes_secPullback_apply idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k0).symm) hk0 x).symm
  have hω_dehom : ∀ Q : MvPolynomial (Fin 4) R1, φω (secRes sU1xTK hk0 (dehom k0 Q)) = secRes sU1xTK hk0 (dehom k0 Q) :=
    fun Q => by rw [hω_res, secPullback_idOmegaU1_dehom]
  have hω_u : φω (secRes sU1xTK hk0 (uRect k0)) = zeta3K • secRes sU1xTK hk0 (uRect k0) := by
    rw [hω_res, secPullback_idOmegaU1_uRect, map_smul]
  have hω_ft1 : φω (secRes sU1xTK hk0 (ftRect k0 1)) = secRes sU1xTK hk0 (ftRect k0 1) := by
    rw [ftRect_one_eq]; exact hω_dehom _
  have hω_art : ∀ c : Fin 4, φω (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c))) =
      secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx c)) := fun c => by
    rw [← dehom_gensArtR1]; exact hω_dehom _
  have hω_inv : ∀ c : Fin 4, φω (hres_art_unit c).unit⁻¹.1 = (hres_art_unit c).unit⁻¹.1 := fun c => by
    have h := congrArg φω (hres_art_unit c).val_inv_mul
    rw [map_mul, map_one, hω_art c] at h
    exact (hres_art_unit c).mul_right_cancel (h.trans (hres_art_unit c).val_inv_mul.symm)
  have hπ_dehom : ∀ Q : MvPolynomial (Fin 4) R1,
      φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 Q)) = secRes sU1xTK hk0 (dehom k0 Q) :=
    fun Q => by rw [hπ_res, secPullback_idPiU1_dehomP3]
  have hπ_inv : ∀ r : Fin 4, φπ (huP3 r).unit⁻¹.1 = (hres_art_unit (j r)).unit⁻¹.1 := fun r => by
    apply (hres_art_unit (j r)).mul_right_cancel
    rw [(hres_art_unit (j r)).val_inv_mul]
    have hgr : φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) =
        secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) (artIdx (j r))) := by
      rw [S.g8_natAdd, hf, hπ_dehom, dehom_gensArtR1]
    rw [← hgr, ← map_mul, (huP3 r).val_inv_mul, map_one]
  have hprod_inv : φπ (∏ r : Fin 4, (huP3 r).unit⁻¹.1) =
      hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1 := by
    rw [map_prod]
    simp_rw [hπ_inv]
    have hreind : ∏ r : Fin 4, (hres_art_unit (j r)).unit⁻¹.1 =
        ∏ c : Fin 4, (hres_art_unit c).unit⁻¹.1 :=
      Equiv.prod_comp σ (fun c => (hres_art_unit c).unit⁻¹.1)
    rw [hreind, Fin.prod_univ_four]
    have h0 : (hres_art_unit 0).unit⁻¹.1 = hu0.unit⁻¹.1 := rfl
    have h1 : (hres_art_unit 1).unit⁻¹.1 = hu1.unit⁻¹.1 := rfl
    have h2 : (hres_art_unit 2).unit⁻¹.1 = hu5.unit⁻¹.1 := rfl
    have h3 : (hres_art_unit 3).unit⁻¹.1 = hu4.unit⁻¹.1 := rfl
    rw [h0, h1, h2, h3]; ring
  set U := secRes sU1xTK hk0 (uRect k0)
  set Q1 := secRes sU1xTK hk0 (dehom k0 Q1_R1)
  set P4 := secRes sU1xTK hk0 (dehom k0 (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2))
  set FT := secRes sU1xTK hk0 (ftRect k0 1)
  set C := permDetR (Sec sU1xTK W) j * (FT * (hu0.unit⁻¹.1 * hu1.unit⁻¹.1 * hu4.unit⁻¹.1 * hu5.unit⁻¹.1))
  have hω_C : φω C = C := by
    dsimp only [C]
    rw [map_mul, permDetR_map_algHom, map_mul, hω_ft1, map_mul, map_mul, map_mul]
    have h0 : φω hu0.unit⁻¹.1 = hu0.unit⁻¹.1 := hω_inv 0
    have h1 : φω hu1.unit⁻¹.1 = hu1.unit⁻¹.1 := hω_inv 1
    have h4 : φω hu4.unit⁻¹.1 = hu4.unit⁻¹.1 := hω_inv 3
    have h5 : φω hu5.unit⁻¹.1 = hu5.unit⁻¹.1 := hω_inv 2
    rw [h0, h1, h4, h5]
  have hf3R : secRes sU1xTK hk0 (fRect k0 3) * secRes sU1xTK hk0 (RRect k0) =
      (U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4 := by
    dsimp only [fRect, RRect, U, Q1, P4]
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  have hbr_C : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) := by
    rw [hbr_eval, hf3R]; dsimp only [C]; ring
  have hω_Q1 : φω Q1 = Q1 := hω_dehom Q1_R1
  have hω_P4 : φω P4 = P4 := hω_dehom _
  rw [hbr_C]
  change C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4) +
      zeta3K • φω (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4)) +
      zeta3K • φω (zeta3K • φω (C * ((U ^ 3 - U ^ 2 * Q1 + U * Q1 ^ 2) * P4))) =
    3 * U ^ 2 * φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
      ∏ r : Fin 4, (huP3 r).unit⁻¹.1)
  have hRHS_eq : φπ (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
        ∏ r : Fin 4, (huP3 r).unit⁻¹.1) =
      -(Q1 * P4 * C) := by
    rw [map_mul (φπ), hprod_inv, hπ_dehom, map_mul, dehom_testNumR1P3,
      show dehom k0 (permDetR (MvPolynomial (Fin 4) R1) j) = permDetR (Sec sU1xTK (rectOpen k0)) j from
        permDetR_map (dehom k0) j,
      map_mul, map_mul, map_mul, map_neg, permDetR_map_algHom (secRes sU1xTK hk0) j]
    dsimp only [Q1, P4, FT, C]
    ring
  rw [hRHS_eq]
  exact omega_avg_cubic_poly_alg zeta3K zeta3K_sq_add_add_one zeta3K_cube φω C U Q1 P4
    hω_C hω_u hω_Q1 hω_P4

private lemma bridge6Art_omega_sum_apply_43_not_inj (S : ArtSysR1) (hf : S.f = gensArtR1)
    (α : Fin 4 → Fin 16) (hj : ¬ Function.Injective (fun r : Fin 4 => (e16.symm (α r)).1)) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    let W_P3 := opensInter S.covArt16P3.open_ α
    let hk0_P3 : W_P3 ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    let hWW_ω : W ≤ idOmegaU1 ⁻¹ᵁ W := by
      intro x hx; change idOmegaU1 x ∈ opensInter covArt16.open_ α; rw [mem_opensInter]; intro m
      exact (le_of_eq (idOmegaU1_preimage_covArt16 (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let hWW_π : W ≤ idPiU1 ⁻¹ᵁ W_P3 := by
      intro x hx; change idPiU1 x ∈ opensInter S.covArt16P3.open_ α; rw [mem_opensInter]; intro m
      exact (le_of_eq (idPiU1_preimage_covArt16P3 S hf (α m)).symm) (opensInter_le covArt16.open_ α m hx)
    let j : Fin 4 → Fin 4 := fun r => (e16.symm (α r)).1
    let huP3 : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) :=
      fun r => S.isUnit_g8_on_inter (ak := ((j r).natAdd 4, (e16.symm (α r)).2)) hk0_P3
        (opensInter_le S.covArt16P3.open_ α r)
    dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)))) +
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        (deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
          (dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))))) =
      -(deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4
        (dtMulOmegaP3 k0 hk0_P3
          (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
            ∏ r : Fin 4, (huP3 r).unit⁻¹.1))) := by
  intro k0 W hk0 W_P3 hk0_P3 hWW_ω hWW_π j huP3
  have hbr0 : bridge6Scalar k0 hk0 (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 := by
    dsimp only [bridge6Scalar]
    rw [bridge6_art_eq_zero_of_not_injective _ _ _ hj, mul_zero, zero_mul]
  have hpdet0 : permDetR (MvPolynomial (Fin 4) R1) j = 0 := permDetR_eq_zero_of_not_injective hj
  have hL0 : dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
      (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3))) = 0 := by
    rw [hbr0, dtMulOmegaTK4_zero]
  have hR0 : dtMulOmegaP3 k0 hk0_P3
      (secRes sU1xP3 hk0_P3 (dehomP3 k0 (testNumR1P3 * permDetR (MvPolynomial (Fin 4) R1) j)) *
        ∏ r : Fin 4, (huP3 r).unit⁻¹.1) = 0 := by
    rw [hpdet0, mul_zero, map_zero (dehomP3 k0), map_zero (secRes sU1xP3 hk0_P3), zero_mul, dtMulOmegaP3_zero]
  have hmω : deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4 0 = 0 := LinearMap.map_zero _
  have hmπ : deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4 0 = 0 := LinearMap.map_zero _
  rw [hL0, hR0, hmω, hmω, hmπ, add_zero, add_zero, neg_zero]

private lemma bridge6Art_omega_sum_apply_43 (S : ArtSysR1)
    (hf : S.f = gensArtR1)
    (hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4))
    (α : Fin 4 → Fin 16) :
    let bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7 :=
      (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle
    let Pω := pullbackChainMap idOmegaU1_comp_sU1xTK covArt16 covArt16 id
      (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm)
    let Pπ := pullbackChainMap idPiU1_comp_sU1xP3 covArt16 S.covArt16P3 id
      (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm)
    bridge6Art 4 3 ⟨rfl⟩ α +
      (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α +
      (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      -((Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α) := by
  intro bridge6Art Pω Pπ
  let k0 := (e16.symm (α 0)).2
  let W := opensInter covArt16.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
  let W_P3 := opensInter S.covArt16P3.open_ α
  have hk0_P3 : W_P3 ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
  have hWW_ω : W ≤ idOmegaU1 ⁻¹ᵁ W := by
    intro x hx
    change idOmegaU1 x ∈ opensInter covArt16.open_ α
    rw [mem_opensInter]
    intro m
    exact (le_of_eq (idOmegaU1_preimage_covArt16 (α m)).symm) (opensInter_le covArt16.open_ α m hx)
  have hWW_π : W ≤ idPiU1 ⁻¹ᵁ W_P3 := by
    intro x hx
    change idPiU1 x ∈ opensInter S.covArt16P3.open_ α
    rw [mem_opensInter]
    intro m
    exact (le_of_eq (idPiU1_preimage_covArt16P3 S hf (α m)).symm) (opensInter_le covArt16.open_ α m hx)
  have hb0 : bridge6Art 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1)) :=
    bridge6Cocycle_restrict_covArt16_apply α
  have hPω1 : (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4 (bridge6Art 4 3 ⟨rfl⟩ α) := rfl
  have hPω2 : (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idOmegaU1_comp_sU1xTK hWW_ω) 4
        ((Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α) := rfl
  have hPπ1 : (Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      deRhamMap (secPullback idPiU1_comp_sU1xP3 hWW_π) 4 (S.artCocycle16P3 testNumR1P3 4 3 ⟨rfl⟩ α) := rfl
  rw [hPω2, hPω1, hPπ1, hb0, S.artCocycle16P3_apply_43 testNumR1P3 hP α]
  let j : Fin 4 → Fin 4 := fun r => (e16.symm (α r)).1
  have huP3 : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0_P3 (dehomP3 k0 (S.g8 ((j r).natAdd 4)))) :=
    fun r => S.isUnit_g8_on_inter (ak := ((j r).natAdd 4, (e16.symm (α r)).2)) hk0_P3
      (opensInter_le S.covArt16P3.open_ α r)
  rw [S.matScalar_eq_of_isUnit testNumR1P3 k0 hk0_P3 (fun r => (j r).natAdd 4) huP3,
    S.detQ8_natAdd j]
  by_cases hj : Function.Injective j
  · exact bridge6Art_omega_sum_apply_43_inj S hf α hj
  · exact bridge6Art_omega_sum_apply_43_not_inj S hf α hj

private lemma mem_boundaries_of_sub_eq_zero {C : KComplex.{0, 0} K} {n : ℤ}
    {x y : C.cycles n} (h : x.1 = y.1) : x - y ∈ C.boundariesInCycles n := by
  have hxy : x = y := Subtype.ext h
  rw [hxy, sub_self]; exact zero_mem _

/-- **Master `ω_T`-Average Identity:**
In `H^7_{dR}(U₁ ×_K T_K / K)`,
`[bridge6] + idOmegaU1^* [bridge6] + (idOmegaU1^*)² [bridge6] = - idPiU1^* [artClassU1xP3 testNumR1P3]`! -/
private lemma bridge6Art_omega_sum_cochain (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    let br0 : (cechDeRhamComplex sU1xTK cov24).obj (Int.ofNat 7) := bridge6Cocycle
    let bridge6Art : (cechDeRhamComplex sU1xTK covArt16).obj (Int.ofNat 7) :=
      (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) br0
    let Pω := pullbackChainMap idOmegaU1_comp_sU1xTK covArt16 covArt16 id
      (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm)
    let Pπ := pullbackChainMap idPiU1_comp_sU1xP3 covArt16 S.covArt16P3 id
      (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm)
    bridge6Art + Pω.f (Int.ofNat 7) bridge6Art + Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) =
      -(Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3)) := by
  intro br0 bridge6Art Pω Pπ
  funext p q hpq
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    funext α
    exact bridge6Art_omega_sum_apply_43 S hf hP α
  · funext α
    have hbr0 : (bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
      have href := refinementMap_apply sU1xTK cov24 covArt16 ρArt hρArt 7 p q hpq bridge6Cocycle α
      change (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle p q hpq α = 0
      rw [href, bridge6Cocycle_apply_eq_zero_of_ne hpq h43]
      exact map_zero (deRhamSecRes sU1xTK _ p)
    have hart0 : S.artCocycle16P3 testNumR1P3 p q hpq α = 0 := by
      have href := refinementMap_apply sU1xP3 S.cov32 S.covArt16P3 ArtSysR1.ρArt S.hρArt 7 p q hpq
        (S.matCocycle32 testNumR1P3) α
      change (refinementMap sU1xP3 S.cov32 S.covArt16P3 ArtSysR1.ρArt S.hρArt).f (Int.ofNat 7)
        (S.matCocycle32 testNumR1P3) p q hpq α = 0
      rw [href, S.matCocycle32_apply_eq_zero_of_ne testNumR1P3 hpq h43]
      exact map_zero (deRhamSecRes sU1xP3 _ p)
    have hPω1 : (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
      change deRhamMap _ p ((bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α) = 0
      rw [hbr0, map_zero]
    have hPω2 : (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
          (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
      change deRhamMap _ p ((Pω.f (Int.ofNat 7) bridge6Art :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α) = 0
      rw [hPω1, map_zero]
    have hPπ1 : (Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
          (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α = 0 := by
      change deRhamMap _ p (S.artCocycle16P3 testNumR1P3 p q hpq α) = 0
      rw [hart0, map_zero]
    change (bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α +
        (Pω.f (Int.ofNat 7) bridge6Art : (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α +
        (Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) :
          (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α =
      -((Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3) :
        (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) p q hpq α)
    rw [hbr0, hPω1, hPω2, hPπ1, add_zero, add_zero, neg_zero]

theorem bridge6Class_omega_sum_eq_neg_idPiU1_artClass (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4) :
    bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (H_dR_pullback idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(H_dR_pullback idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 (by rw [hd]; exact testNumR1P3_isHomogeneous))) := by
  have hP : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) := by
    rw [hd]; exact testNumR1P3_isHomogeneous
  let br0 : (cechDeRhamComplex sU1xTK cov24).obj (Int.ofNat 7) := bridge6Cocycle
  let bridge6Art : (cechDeRhamComplex sU1xTK covArt16).obj (Int.ofNat 7) :=
    (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) br0
  have hbridge6Art_closed : (cechDeRhamComplex sU1xTK covArt16).d (Int.ofNat 7) bridge6Art = 0 := by
    have hcomm := LinearMap.congr_fun
      ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).comm (Int.ofNat 7)) br0
    have hzero : (cechDeRhamComplex sU1xTK cov24).d (Int.ofNat 7) br0 = 0 := bridge6Cocycle_closed
    change ((cechDeRhamComplex sU1xTK covArt16).d (Int.ofNat 7) ∘ₗ
      (refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7)) br0 = 0
    rw [hcomm, LinearMap.comp_apply, hzero, map_zero]
  have hbr_eq : bridge6Class = H_dR_equiv sU1xTK ⟨cov24⟩ covArt16 7
      ((cechDeRhamComplex sU1xTK covArt16).mkH 7 bridge6Art hbridge6Art_closed) := by
    have h1 := LinearEquiv.congr_fun
      (H_dR_equiv_comp_coverIso sU1xTK ⟨cov24⟩ cov24 covArt16 7)
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)
    refine h1.symm.trans ?_
    simp only [LinearEquiv.trans_apply]
    congr 1
    exact (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sU1xTK cov24 covArt16 ρArt hρArt 7)
      ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed)).symm
  let Pω := pullbackChainMap idOmegaU1_comp_sU1xTK covArt16 covArt16 id
    (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm)
  let Pπ := pullbackChainMap idPiU1_comp_sU1xP3 covArt16 S.covArt16P3 id
    (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm)
  have hcochain :
      bridge6Art + Pω.f (Int.ofNat 7) bridge6Art + Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) =
        -(Pπ.f (Int.ofNat 7) (S.artCocycle16P3 testNumR1P3)) :=
    bridge6Art_omega_sum_cochain S hf hP
  rw [hbr_eq, S.artClassU1xP3_eq_artCocycle16P3 testNumR1P3 hP]
  rw [H_dR_pullback_eq_pullbackChainMap idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ covArt16 covArt16 id
      (fun a => le_of_eq (idOmegaU1_preimage_covArt16 a).symm) 7,
    H_dR_pullback_eq_pullbackChainMap idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ covArt16 S.covArt16P3 id
      (fun a => le_of_eq (idPiU1_preimage_covArt16P3 S hf a).symm) 7]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ← map_add, ← map_neg]
  congr 1
  refine (Submodule.Quotient.eq _).mpr (mem_boundaries_of_sub_eq_zero ?_)
  let art16 : (cechDeRhamComplex sU1xP3 S.covArt16P3).obj (Int.ofNat 7) := S.artCocycle16P3 testNumR1P3
  change bridge6Art + Pω.f (Int.ofNat 7) bridge6Art + Pω.f (Int.ofNat 7) (Pω.f (Int.ofNat 7) bridge6Art) =
    Pπ.f (Int.ofNat 7) (-art16)
  rw [map_neg]
  exact hcochain

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3BridgeAvgBundle where
  artClassU1xP3_eq_artCocycle16P3 := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.artClassU1xP3_eq_artCocycle16P3
  artClassU1xP3_eq_stdCocycle4P3 := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.artClassU1xP3_eq_stdCocycle4P3
  testNumR1P3_isHomogeneous := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_aux.testNumR1P3_isHomogeneous
  bridge6Class_omega_sum_eq_neg_idPiU1_artClass := FptGysinBindP3.bridge6Class_omega_sum_eq_neg_idPiU1_artClass
