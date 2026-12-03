-- Prove2me | Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom
-- name    : HodgeComputerFPT_GysinBindP3_Geom
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:44:57.582207+00:00
-- url     : https://prove2.me/theorems/c5012432-5601-50db-a7c9-c4c779537698
-- title:
--   HodgeComputer definitions: GysinBindP3 Geom
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_Geom` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_9b.hex_14.Def_HodgeComputerFPT_GysinBindP3_Public

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

abbrev U1_x_P3 : Scheme.{0} := pullback (curveU1.ι ≫ sC) sP3

/-- Structure morphism `U₁ ×_K ℙ³_K ⟶ Spec K`. -/
def sU1xP3 : U1_x_P3 ⟶ SpecK := pullback.fst (curveU1.ι ≫ sC) sP3 ≫ (curveU1.ι ≫ sC)

/-- Product data `U₁ ×_K ℙ³_K` over `Spec K`. -/
def prodDataU1xP3 : KProdData (curveU1.ι ≫ sC) sP3 sU1xP3 :=
  KProdData.ofPullback (curveU1.ι ≫ sC) sP3

instance : U1_x_P3.IsSeparated := inferInstance

/-- Chart rectangle `U₁ × D_+(x_k)` in `U₁ ×_K ℙ³_K`. -/
abbrev rectP3 (k : Fin 4) : U1_x_P3.Opens :=
  prodRect prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)

lemma isAffineOpen_rectP3 (k : Fin 4) : IsAffineOpen (rectP3 k) :=
  prodDataU1xP3.rect_affine (curveU1Cover1.isAffine 0) (isAffineOpen_p3Open k)

lemma rectP3_eq_preimage (k : Fin 4) : rectP3 k = prodDataU1xP3.π₂ ⁻¹ᵁ p3Open k := by
  apply Opens.ext; ext x
  change (prodDataU1xP3.π₁ x ∈ (⊤ : curveU1.toScheme.Opens) ∧ prodDataU1xP3.π₂ x ∈ p3Open k) ↔ _
  simp

lemma iSup_rectP3_eq_top : ⨆ k : Fin 4, rectP3 k = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  have hx : prodDataU1xP3.π₂ x ∈ ⨆ k : Fin 4, p3Open k := by rw [iSup_p3Open_eq_top]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
  exact ⟨k, ⟨trivial, hk⟩⟩

/-- 4-open chart affine cover `{U₁ × D_+(x_k)}` of `U₁ ×_K ℙ³_K`. -/
abbrev rectP3Cover : FinAffineCover U1_x_P3 where
  m := 4
  open_ := rectP3
  isAffine := isAffineOpen_rectP3
  covers := iSup_rectP3_eq_top

def fromR1P3 (k : Fin 4) : R1 →ₐ[K] Sec sU1xP3 (rectP3 k) :=
  (secPullback prodDataU1xP3.h₁ (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).comp
    r1SecEquiv.toAlgHom

def fromP3 (k : Fin 4) : P3ChartRing k →ₐ[K] Sec sU1xP3 (rectP3 k) :=
  (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).comp
    (p3ChartSecEquiv k).toAlgHom

/-- Chart coordinate `x_j / x_k` on `rectP3 k`. -/
def coordP3 (k j : Fin 4) : Sec sU1xP3 (rectP3 k) := fromP3 k (p3CoordAlg k j)

def tP3 (k : Fin 4) : Sec sU1xP3 (rectP3 k) := fromR1P3 k tParamR1

/-- Dehomogenization ring hom `R₁[x₀,x₁,x₂,x₃] →+* Sec sU1xP3 (rectP3 k)`. -/
def dehomP3 (k : Fin 4) : MvPolynomial (Fin 4) R1 →+* Sec sU1xP3 (rectP3 k) :=
  MvPolynomial.eval₂Hom (fromR1P3 k).toRingHom (coordP3 k)

def idPiU1 : U1_x_TK ⟶ U1_x_P3 :=
  pullback.lift prodDataU1xTK.π₁ (prodDataU1xTK.π₂ ≫ piTK)
    (by rw [Category.assoc, piTK_comp_sP3, prodDataU1xTK.h₁, prodDataU1xTK.h₂])

lemma idPiU1_comp_π₁ : idPiU1 ≫ prodDataU1xP3.π₁ = prodDataU1xTK.π₁ :=
  pullback.lift_fst _ _ _

lemma idPiU1_comp_π₂ : idPiU1 ≫ prodDataU1xP3.π₂ = prodDataU1xTK.π₂ ≫ piTK :=
  pullback.lift_snd _ _ _

lemma idPiU1_comp_sU1xP3 : idPiU1 ≫ sU1xP3 = sU1xTK := by
  change idPiU1 ≫ (prodDataU1xP3.π₁ ≫ (curveU1.ι ≫ sC)) = sU1xTK
  rw [← Category.assoc, idPiU1_comp_π₁, prodDataU1xTK.h₁]

private lemma omegaGraded_ofBase (p : MvPolynomial (Fin 4) K) :
    omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) p) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) p := by
  apply CyclicGradRing.ext <;> simp [omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.ofBase]

/-- Chart automorphism `TKChartRing k →+* TKChartRing k` induced by `omegaGraded`. -/
def omegaAwayMap (k : Fin 4) : TKChartRing k →+* TKChartRing k :=
  HomogeneousLocalization.map omegaGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, omegaGraded_ofBase]⟩)

private lemma omegaGraded_irrelevant_le :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map omegaGraded := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := omegaGraded_bijective.2 y
  refine Ideal.mem_map_of_mem omegaGraded.toRingHom ?_
  have hy0 : GradedRing.proj TKGrad 0 (omegaGraded x) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff TKGrad (omegaGraded x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant TKGrad
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose TKGrad (omegaGraded x) 0 =
      ⟨omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH),
        omegaGraded.map_mem (DirectSum.decompose TKGrad x 0).2⟩ := by
    have hsum : omegaGraded x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
        omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose TKGrad x]
      exact map_sum omegaGraded _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => TKGrad i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose TKGrad (omegaGraded x) 0 =
        ∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv TKGrad) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]; rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose TKGrad x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0' : DirectSum.decompose TKGrad x 0 = 0 := DFinsupp.notMem_support_iff.mp h0
      have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
        congrArg Subtype.val hx0'
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 :
          TKGrad 0).1 = omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad
            (omegaGraded (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 :
          TKGrad 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => Subtype.ext ?_
        exact DirectSum.decompose_of_mem_ne TKGrad
          (omegaGraded.map_mem (DirectSum.decompose TKGrad x d).2) (fun h => h0 (h ▸ hd))
      rw [hsum0]; rfl
  have h0eq : omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have hval : (DirectSum.decompose TKGrad (omegaGraded x) 0 : CyclicGradRing K FptSymbols.genericH) =
        omegaGraded (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) :=
      congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy0
  have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
    omegaGraded_bijective.1 (h0eq.trans (map_zero omegaGraded).symm)
  simpa [GradedRing.proj_apply] using hx0

/-- `Proj.awayι ≫ omegaTK` formula on each standard chart `k : Fin 4`. -/
lemma awayι_comp_omegaTK (k : Fin 4) :
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ omegaTK =
      Spec.map (CommRingCat.ofHom (omegaAwayMap k)) ≫
        Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
          (ofBase_X_mem_TKGrad k) Nat.zero_lt_one := by
  have h1 := Proj.awayι_comp_map omegaGraded omegaGraded_irrelevant_le
    Nat.zero_lt_one (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k)
  have hfix : omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) := omegaGraded_ofBase _
  have hgen : ∀ (y : CyclicGradRing K FptSymbols.genericH) (hy : y ∈ TKGrad 1)
      (heq : omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) = y)
      (hsub : Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ≤
        (Submonoid.powers y).comap omegaGraded.toRingHom),
      Proj.awayι TKGrad y hy Nat.zero_lt_one ≫ Proj.map omegaGraded omegaGraded_irrelevant_le =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map omegaGraded hsub)) ≫
          Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
            (ofBase_X_mem_TKGrad k) Nat.zero_lt_one := by
    intro y hy heq hsub; subst heq; exact h1
  exact hgen _ (ofBase_X_mem_TKGrad k) hfix _

lemma omegaTK_comp_sTK_P3_geom : omegaTK ≫ sTK = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (k : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ (omegaTK ≫ sTK) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ sTK
  rw [← Category.assoc, awayι_comp_omegaTK k, Category.assoc, sTK,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h0 : HomogeneousLocalization.fromZeroRingHom TKGrad
      (Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) (tkZeroEquiv c) =
      HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv c, den := 1, den_mem := one_mem _ } := rfl
  change (omegaAwayMap k (HomogeneousLocalization.fromZeroRingHom TKGrad _ (tkZeroEquiv c))).val =
    (HomogeneousLocalization.fromZeroRingHom TKGrad _ (tkZeroEquiv c)).val
  rw [h0, omegaAwayMap, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  · exact omegaGraded_ofBase (MvPolynomial.C c)
  · exact Subtype.ext (map_one omegaGraded)

def prodIdOmegaCxTK : C_x_TK ⟶ C_x_TK :=
  pullback.lift (pullback.fst sC sTK) (pullback.snd sC sTK ≫ omegaTK)
    (by rw [Category.assoc, omegaTK_comp_sTK_P3_geom, pullback.condition])

/-- `id × ω_T : U₁ ×_K T_K ⟶ U₁ ×_K T_K` restricted from `C ×_K T_K`. -/
def idOmegaU1 : U1_x_TK ⟶ U1_x_TK :=
  IsOpenImmersion.lift U1_x_TK_open.ι (U1_x_TK_open.ι ≫ prodIdOmegaCxTK) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change prodDataCxTK.π₁ (prodIdOmegaCxTK (U1_x_TK_open.ι x)) ∈ curveU1
    have h1 : prodDataCxTK.π₁ (prodIdOmegaCxTK (U1_x_TK_open.ι x)) =
        prodDataCxTK.π₁ (U1_x_TK_open.ι x) := by
      change (prodIdOmegaCxTK ≫ pullback.fst sC sTK) (U1_x_TK_open.ι x) = _
      rw [prodIdOmegaCxTK, pullback.lift_fst]; rfl
    rw [h1]
    have hx : U1_x_TK_open.ι x ∈ (U1_x_TK_open : Set C_x_TK) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
    exact hx)

def omegaP3Rect (k : Fin 4) : deRhamSec sU1xP3 (rectP3 k) 3 :=
  deRhamMap (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
    3 (omegaP3_P3 k)

def dtMulOmegaP3 (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : Sec sU1xP3 W) :
    deRhamSec sU1xP3 W 4 :=
  ⟨ExteriorAlgebra.ι (Sec sU1xP3 W) (KaehlerDifferential.D K (Sec sU1xP3 W) (secRes sU1xP3 hW (tP3 k))) *
      (c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1), by
    have h1 : ExteriorAlgebra.ι (Sec sU1xP3 W)
        (KaehlerDifferential.D K (Sec sU1xP3 W) (secRes sU1xP3 hW (tP3 k))) ∈
        ⋀[Sec sU1xP3 W]^1 (KaehlerDifferential K (Sec sU1xP3 W)) := by simp
    have h3 : c • (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).1 ∈
        ⋀[Sec sU1xP3 W]^3 (KaehlerDifferential K (Sec sU1xP3 W)) :=
      Submodule.smul_mem _ c (deRhamSecRes sU1xP3 hW 3 (omegaP3Rect k)).2
    exact SetLike.GradedMul.mul_mem h1 h3⟩

structure GysinBindP3Part1Bundle : Prop where
  p3Chart_overlap : ∀ k ℓ : Fin 4,
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j)))
  fromR1P3_eq_on_overlap : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1),
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a)
  coordP3_self : ∀ k : Fin 4, coordP3 k k = 1
  dehomP3_X : ∀ (k j : Fin 4), dehomP3 k (MvPolynomial.X j) = coordP3 k j
  dehomP3_X_self : ∀ k : Fin 4, dehomP3 k (MvPolynomial.X k) = 1
  dehomP3_C : ∀ (k : Fin 4) (a : R1), dehomP3 k (MvPolynomial.C a) = fromR1P3 k a
  coordP3_overlap : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ),
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j))
  dehomP3_homog_trans : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
      {d : ℕ} {P : MvPolynomial (Fin 4) R1}, P.IsHomogeneous d →
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P)
  piTK_preimage_p3Open : ∀ k : Fin 4, piTK ⁻¹ᵁ p3Open k = tkOpen4 k
  idPiU1_preimage_rectP3 : ∀ k : Fin 4, idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k
  secPullback_piTK_p3Chart : ∀ (k : Fin 4) (a : P3ChartRing k),
    secPullback piTK_comp_sP3 (le_of_eq (piTK_preimage_p3Open k).symm) (p3ChartSecEquiv k a) =
      tkChartSecEquiv k (ofBaseAwayP3 k a)
  secPullback_idPiU1_fromR1P3 : ∀ (k : Fin 4) (a : R1),
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) =
      fromR1 k a
  secPullback_idPiU1_coordP3 : ∀ (k j : Fin 4),
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) =
      coordRect k j
  secPullback_idPiU1_dehomP3 : ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) R1),
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) =
      dehom k P

structure GysinBindP3OmegaTkBundle : Prop where
  awayι_comp_omegaTK : ∀ k : Fin 4,
    Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one ≫ omegaTK =
      Spec.map (CommRingCat.ofHom (omegaAwayMap k)) ≫
        Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
          (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  omegaTK_comp_sTK_P3 : omegaTK ≫ sTK = sTK
  omegaTK_preimage_tkOpen4 : ∀ k : Fin 4, omegaTK ⁻¹ᵁ tkOpen4 k = tkOpen4 k
  secPullback_omegaTK_tkChart : ∀ (k : Fin 4) (a : TKChartRing k),
    secPullback omegaTK_comp_sTK_P3 (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) (tkChartSecEquiv k a) =
      tkChartSecEquiv k (omegaAwayMap k a)
  idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK
  idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁
  idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK
  idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK
  idOmegaU1_preimage_rectOpen : ∀ k : Fin 4, idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k
  secPullback_idOmegaU1_fromR1 : ∀ (k : Fin 4) (a : R1),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) =
      fromR1 k a
  secPullback_idOmegaU1_fromTK : ∀ (k : Fin 4) (a : TKChartRing k),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromTK k a) =
      fromTK k (omegaAwayMap k a)
  secPullback_idOmegaU1_coordRect : ∀ (k j : Fin 4),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) =
      coordRect k j
  secPullback_idOmegaU1_uRect : ∀ k : Fin 4,
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) =
      zeta3K • uRect k
  secPullback_idOmegaU1_dehom : ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) R1),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) =
      dehom k P

structure GysinBindP3OmegaBundle : Prop where
  idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK
  idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁
  idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK
  idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK
  idOmegaU1_preimage_rectOpen : ∀ k : Fin 4, idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k
  secPullback_idOmegaU1_fromR1 : ∀ (k : Fin 4) (a : R1),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) =
      fromR1 k a
  secPullback_idOmegaU1_coordRect : ∀ (k j : Fin 4),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) =
      coordRect k j
  secPullback_idOmegaU1_uRect : ∀ k : Fin 4,
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) =
      zeta3K • uRect k
  secPullback_idOmegaU1_dehom : ∀ (k : Fin 4) (P : MvPolynomial (Fin 4) R1),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) =
      dehom k P
  secPullback_idOmegaU1_z5Rect : ∀ (k : Fin 4) (s : Fin 5),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (z5Rect k s) =
      (if s = 4 then zeta3K else 1) • z5Rect k s
  secPullback_idOmegaU1_v5Rect : ∀ (k : Fin 4) (s : Fin 5),
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (v5Rect k s) =
      (if s = 4 then zeta3K else 1) • v5Rect k s
  deRhamPullback_idOmegaU1_omegaTK3Rect : ∀ k : Fin 4,
    deRhamMap (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)) 3
        (omegaTK3Rect k) =
      zeta3K • omegaTK3Rect k

universe u

structure GysinBindP3EulerChartBundle : Prop where
  omegaP3Rect_val : ∀ k : Fin 4,
    (omegaP3Rect k).1 =
      ((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 0))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 1))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (coordP3 k (k.succAbove 2))))
  euler3_chart_change : ∀ {A : Type u} [CommRing A] [Algebra K A]
    (k ℓ : Fin 4) (x y : Fin 4 → A) (L : A),
    x k = 1 → y ℓ = 1 → (∀ j : Fin 4, y j = L * x j) →
    ((-1 : K) ^ ℓ.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (y (ℓ.succAbove 2)))) =
      (L ^ 4) • (((-1 : K) ^ k.1) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 0))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 1))) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (x (k.succAbove 2)))))
  omegaP3_P3_chart_change : ∀ (k ℓ : Fin 4) {W : P3_K.Opens} (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ),
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) •
        deRhamSecRes sP3 hk 3 (omegaP3_P3 k)
  omegaP3Rect_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ),
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k)
  deRhamPullback_idPiU1_omegaP3Rect : ∀ (k : Fin 4) (hle : rectOpen k ≤ idPiU1 ⁻¹ᵁ rectP3 k),
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hle) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k)

structure GysinBindP3EulerDiffBundle : Prop where
  omegaP3_P3_chart_change : ∀ (k ℓ : Fin 4) {W : P3_K.Opens} (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ),
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) •
        deRhamSecRes sP3 hk 3 (omegaP3_P3 k)
  omegaP3Rect_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ),
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k)
  deRhamPullback_idPiU1_omegaP3Rect : ∀ (k : Fin 4) (hle : rectOpen k ≤ idPiU1 ⁻¹ᵁ rectP3 k),
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hle) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k)
  dtMulOmegaP3_res : ∀ (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (c : Sec sU1xP3 W),
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) =
      dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c)
  dtMulOmegaP3_chart_change : ∀ (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    (c : Sec sU1xP3 W),
    dtMulOmegaP3 ℓ hℓ c = dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4)
  dtMulOmegaP3_zero : ∀ (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k), dtMulOmegaP3 k hW 0 = 0
  dtMulOmegaP3_add : ∀ (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c₁ c₂ : Sec sU1xP3 W),
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂
  dtMulOmegaP3_zsmul : ∀ (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (n : ℤ) (c : Sec sU1xP3 W),
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c
  dtMulOmegaP3_sum : ∀ {ι : Type u} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (c : ι → Sec sU1xP3 W),
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i)
  p3ChartRing_mem_adjoin : ∀ (k : Fin 4) (x : P3ChartRing k),
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k))
  totDiff_dtMulOmegaP3_of_isLocalization : ∀ (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (g : Sec sU1xP3 (rectP3 k)),
    (letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) := (secRes sU1xP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xP3 W)) →
    ∀ (c : Sec sU1xP3 W), deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0

end FptGysinBindP3


