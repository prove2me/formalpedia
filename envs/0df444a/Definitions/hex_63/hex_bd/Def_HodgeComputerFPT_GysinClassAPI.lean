-- Prove2me | Definitions.hex_63.hex_bd.Def_HodgeComputerFPT_GysinClassAPI
-- name    : HodgeComputerFPT_GysinClassAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:30:28.669155+00:00
-- url     : https://prove2.me/theorems/63bdf7d8-a6e8-5e93-8368-0fb7b11e5910
-- title:
--   # Part 3: Dehomogenization, the 6 Local Sections `fRect`, and the 20-Open Cover `cov20` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinClassAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinClass.lean

import Definitions.hex_60.hex_71.Def_HodgeComputerFPT_GysinClass_Charts
import Theorems.hex_4b.hex_1e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinClass_tkChart_overlap

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap FptCech

namespace FptGysinClass

private lemma secRes_secPullback {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a =
    (f.appLE U W (hWV.trans hVU)).hom a
  rw [Scheme.Hom.appLE_map]

private lemma secPullback_secRes {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a =
    (f.appLE U W (hWU'.trans (f.preimage_mono hU))).hom a
  rw [Scheme.Hom.map_appLE]

private lemma curveU1Hom_comp_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  have h0 : curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
    curveOpenCover.ι_glueMorphisms _ _ false
  rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
  rfl

lemma tkChart_overlap (k ℓ : Fin 4) :
    let W := tkOpen4 k ⊓ tkOpen4 ℓ
    let hk : W ≤ tkOpen4 k := inf_le_left
    let hℓ : W ≤ tkOpen4 ℓ := inf_le_right
    let resk := secRes sTK hk
    let resℓ := secRes sTK hℓ
    let L := resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ k))
    let Linv := resk (tkChartSecEquiv k (tkCoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ j)) =
      L * resk (tkChartSecEquiv k (tkCoordAlg k j))) ∧
    resℓ (tkChartSecEquiv ℓ (tkUAlg ℓ)) =
      L ^ 2 * resk (tkChartSecEquiv k (tkUAlg k)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinClass_tkChart_overlap k ℓ

/-! ## Part 3: Dehomogenization, the 6 Local Sections `fRect`, and the 20-Open Cover `cov20` -/

/-- The 4 affine coordinates `x_j / x_k` on `rectOpen k`. -/
def coordRect (k j : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromTK k (tkCoordAlg k j)

/-- The dehomogenized cubic coordinate `u / x_k²` on `rectOpen k`. -/
def uRect (k : Fin 4) : Sec sU1xTK (rectOpen k) :=
  fromTK k (tkUAlg k)

/-- Dehomogenization ring hom `MvPolynomial (Fin 4) R₁ →+* Sec sU1xTK (rectOpen k)`. -/
def dehom (k : Fin 4) : MvPolynomial (Fin 4) R1 →+* Sec sU1xTK (rectOpen k) :=
  MvPolynomial.eval₂Hom (fromR1 k).toRingHom (coordRect k)

lemma dehom_X (k j : Fin 4) : dehom k (MvPolynomial.X j) = coordRect k j :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma dehom_X_self (k : Fin 4) : dehom k (MvPolynomial.X k) = 1 := by
  rw [dehom_X, coordRect, tkCoordAlg_self, map_one]

lemma dehom_C (k : Fin 4) (a : R1) : dehom k (MvPolynomial.C a) = fromR1 k a :=
  MvPolynomial.eval₂Hom_C _ _ a

lemma dehom_map_K (k : Fin 4) (P : MvPolynomial (Fin 4) K) :
    dehom k (MvPolynomial.map (algebraMap K R1) P) =
      fromTK k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P) := by
  rw [dehom, MvPolynomial.eval₂Hom_map_hom]
  change MvPolynomial.eval₂ ((fromR1 k).toRingHom.comp (algebraMap K R1)) (coordRect k) P =
    (fromTK k).toRingHom (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P)
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (fromR1 k).toRingHom.comp (algebraMap K R1) =
      (fromTK k).toRingHom.comp (algebraMap K (TKChartRing k)) := by
    apply RingHom.ext; intro c
    change fromR1 k (algebraMap K R1 c) = fromTK k (algebraMap K (TKChartRing k) c)
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [hcomp]
  rfl

lemma uRect_cube_add_psiPoly (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (psiPoly zVarsR1) = 0 := by
  rw [psiPoly_zVarsR1_eq_genericH, dehom_map_K, uRect, ← map_pow, ← map_add,
    tkUAlg_cube_add_H k, map_zero]

/-- The 6 weight-`(2, 3, 2, 4, 4, 3)` local sections on `rectOpen k`:
`(Q₂, h, u + Q₁, u² - u Q₁ + Q₁², g₂, A - B)`. -/
def fRect (k : Fin 4) : Fin 6 → Sec sU1xTK (rectOpen k)
  | ⟨0, _⟩ => dehom k Q2_R1
  | ⟨1, _⟩ => dehom k h_R1
  | ⟨2, _⟩ => uRect k + dehom k Q1_R1
  | ⟨3, _⟩ => (uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2
  | ⟨4, _⟩ => dehom k g2_R1
  | ⟨5, _⟩ => dehom k (A_R1 - B_R1)

/-- The fundamental weighted-homogeneous relation `f₂ f₃ + f₀ f₄ + f₁ f₅ = 0` on `rectOpen k`! -/
lemma fRect_rel (k : Fin 4) :
    fRect k 2 * fRect k 3 + fRect k 0 * fRect k 4 + fRect k 1 * fRect k 5 = 0 := by
  change (uRect k + dehom k Q1_R1) *
      ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) +
      dehom k Q2_R1 * dehom k g2_R1 + dehom k h_R1 * dehom k (A_R1 - B_R1) = 0
  have hpsi : dehom k (psiPoly zVarsR1) =
      (dehom k Q1_R1) ^ 3 + dehom k Q2_R1 * dehom k g2_R1 +
        dehom k h_R1 * dehom k (A_R1 - B_R1) := by
    have hpol : psiPoly zVarsR1 =
        Q1_R1 ^ 3 + Q2_R1 * g2_R1 + h_R1 * (A_R1 - B_R1) := by
      dsimp only [psiPoly, Q1_R1, Q2_R1, g2_R1, h_R1, A_R1, B_R1, polyCurveH]
      ring
    rw [hpol, map_add, map_add, map_pow, map_mul, map_mul]
  have h0 := uRect_cube_add_psiPoly k
  rw [hpsi] at h0
  linear_combination h0

/-- Weighted transition `fRect ℓ i = L^{w_i} * fRect k i` on any open `W ≤ rectOpen k ⊓ rectOpen ℓ`. -/
lemma fRect_trans (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) :
    ∃ L : (Sec sU1xTK W)ˣ, ∀ i : Fin 6,
      secRes sU1xTK hℓ (fRect ℓ i) = L.1 ^ gysinWt i * secRes sU1xTK hk (fRect k i) := by
  have hov := tkChart_overlap k ℓ
  have hW_tk : W ≤ prodDataU1xTK.π₂ ⁻¹ᵁ (tkOpen4 k ⊓ tkOpen4 ℓ) := by
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage k, ← rectOpen_eq_preimage ℓ]
    exact le_inf hk hℓ
  let pb := secPullback prodDataU1xTK.h₂ hW_tk
  let L0 : Sec sU1xTK W := pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ (tkCoordAlg ℓ k)))
  let Linv0 : Sec sU1xTK W := pb (secRes sTK inf_le_left (tkChartSecEquiv k (tkCoordAlg k ℓ)))
  have hmul1 : L0 * Linv0 = 1 := by
    dsimp only [L0, Linv0]; rw [← map_mul, hov.1, map_one]
  let L : (Sec sU1xTK W)ˣ := ⟨L0, Linv0, hmul1, mul_comm L0 Linv0 ▸ hmul1⟩
  have hpb_k : ∀ a : TKChartRing k,
      secRes sU1xTK hk (fromTK k a) = pb (secRes sTK inf_le_left (tkChartSecEquiv k a)) := fun a => by
    have h1 := secRes_secPullback prodDataU1xTK.h₂
      (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) hk (tkChartSecEquiv k a)
    have h2 := secPullback_secRes prodDataU1xTK.h₂
      (inf_le_left : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 k) hW_tk (tkChartSecEquiv k a)
    exact h1.trans h2.symm
  have hpb_ℓ : ∀ b : TKChartRing ℓ,
      secRes sU1xTK hℓ (fromTK ℓ b) = pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ b)) := fun b => by
    have h1 := secRes_secPullback prodDataU1xTK.h₂
      (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 ℓ)) hℓ (tkChartSecEquiv ℓ b)
    have h2 := secPullback_secRes prodDataU1xTK.h₂
      (inf_le_right : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 ℓ) hW_tk (tkChartSecEquiv ℓ b)
    exact h1.trans h2.symm
  have hcoord : ∀ j : Fin 4,
      secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j) := fun j => by
    dsimp only [coordRect]
    rw [hpb_ℓ, hpb_k, hov.2.1 j, map_mul]
  have hu : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k) := by
    dsimp only [uRect]
    rw [hpb_ℓ, hpb_k, hov.2.2, map_mul, map_pow]
  have hdehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P) := by
    intro d P hP
    rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j ∈ m.support, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    rw [dehom, dehom, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
      map_mul, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [fromR1_eq_on_overlap k ℓ hk hℓ (P.coeff m)]
    have hprod : secRes sU1xTK hℓ (m.prod fun j e => coordRect ℓ j ^ e) =
        L.1 ^ d * secRes sU1xTK hk (m.prod fun j e => coordRect k j ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
      have hterm : ∀ j ∈ m.support,
          secRes sU1xTK hℓ (coordRect ℓ j ^ m j) =
            L.1 ^ m j * secRes sU1xTK hk (coordRect k j ^ m j) := fun j _ => by
        rw [map_pow, map_pow, hcoord j, mul_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  refine ⟨L, fun i => ?_⟩
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  fin_cases i
  · exact hdehom Q2_R1 hQ2
  · exact hdehom h_R1 hh
  · change secRes sU1xTK hℓ (uRect ℓ + dehom ℓ Q1_R1) =
      L.1 ^ 2 * secRes sU1xTK hk (uRect k + dehom k Q1_R1)
    rw [map_add, map_add, hu, hdehom Q1_R1 hQ1]; ring
  · change secRes sU1xTK hℓ ((uRect ℓ) ^ 2 - uRect ℓ * dehom ℓ Q1_R1 + (dehom ℓ Q1_R1) ^ 2) =
      L.1 ^ 4 * secRes sU1xTK hk ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2)
    simp only [map_add, map_sub, map_mul, map_pow, hu, hdehom Q1_R1 hQ1]; ring
  · exact hdehom g2_R1 hg2
  · exact hdehom (A_R1 - B_R1) hAB

/-- On each rectangle `rectOpen k`, the 5 sections `fRect k 0 .. fRect k 4` generate the unit ideal! -/
lemma one_mem_span_fRect (k : Fin 4) :
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun r : Fin 5 => fRect k r.castSucc) := by
  set I := Ideal.span (Set.range fun r : Fin 5 => fRect k r.castSucc)
  have hf0 : dehom k Q2_R1 ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hf1 : dehom k h_R1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hf2 : uRect k + dehom k Q1_R1 ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hf3 : (uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2 ∈ I :=
    Ideal.subset_span ⟨3, rfl⟩
  have hf4 : dehom k g2_R1 ∈ I := Ideal.subset_span ⟨4, rfl⟩
  have h3Q1 : (3 : Sec sU1xTK (rectOpen k)) * (dehom k Q1_R1) ^ 2 ∈ I := by
    have hid : (3 : Sec sU1xTK (rectOpen k)) * (dehom k Q1_R1) ^ 2 =
        ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2) -
        (uRect k - 2 * dehom k Q1_R1) * (uRect k + dehom k Q1_R1) := by ring
    rw [hid]
    exact Ideal.sub_mem I hf3 (Ideal.mul_mem_left I _ hf2)
  have hgen : ∀ j : Fin 4, dehom k (MvPolynomial.map zPolyToR1 (gensArtZPoly j)) ∈ I := by
    intro j
    have hz : (fun i : Fin 45 => zPolyToR1 (zVars i)) = zVarsR1 := by
      funext i; simp [zVars, zPolyToR1]
    fin_cases j
    · change dehom k (MvPolynomial.map zPolyToR1 (polyQ2 zVars)) ∈ I
      rw [map_polyQ2, hz]; exact hf0
    · change dehom k (MvPolynomial.map zPolyToR1 (polyCurveH zVars)) ∈ I
      rw [map_polyCurveH, hz]; exact hf1
    · have hmap3 : MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2) =
          MvPolynomial.C (3 : R1) * Q1_R1 ^ 2 := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ofNat, map_pow, map_polyQ1, hz]
        rfl
      change dehom k (MvPolynomial.map zPolyToR1 ((3 : ZPoly) • (polyQ1 zVars) ^ 2)) ∈ I
      rw [hmap3, map_mul, map_pow, dehom_C, map_ofNat]
      exact h3Q1
    · change dehom k (MvPolynomial.map zPolyToR1 (polyG2 zVars)) ∈ I
      rw [map_polyG2, hz]; exact hf4
  -- Apply `deg37_Art_of_unit` to the monomial `X k ^ 37`!
  let e : FptMonomials.Exp := Finsupp.single k 37
  have he : e 0 + e 1 + e 2 + e 3 = 37 := by
    fin_cases k <;> simp [e]
  obtain ⟨q, _, hq⟩ := deg37_Art_of_unit zPolyToR1 isUnit_zPolyToR1_deltaArt e he
  have h1 : dehom k (MvPolynomial.monomial e (1 : R1)) = 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, dehom_C, map_one, one_mul, Finsupp.prod_single_index (by simp),
      map_pow, dehom_X_self, one_pow]
  rw [← h1, hq, map_sum]
  exact Ideal.sum_mem I fun j _ => by
    rw [map_mul]
    exact Ideal.mul_mem_left I _ (hgen j)

/-- Helper: if `1 ∈ Ideal.span (Set.range s)` in `Γ(X, U)` for an affine open `U`, then
`⨆ r, X.basicOpen (s r) = U`. -/
lemma iSup_basicOpen_eq_of_one_mem {X : Scheme.{0}} {sX : X ⟶ SpecK} {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ}
    (s : Fin n → Sec sX U) (h1 : (1 : Sec sX U) ∈ Ideal.span (Set.range s)) :
    ⨆ r : Fin n, X.basicOpen (secToΓ sX U (s r)) = U := by
  have htop : Ideal.span (Set.range (fun r : Fin n => secToΓ sX U (s r))) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hsup := hU.iSup_basicOpen_eq_self_iff.mpr htop
  refine le_antisymm (iSup_le fun r => X.basicOpen_le _) ?_
  refine hsup.symm.le.trans (iSup_le fun ⟨f, hf⟩ => ?_)
  rcases hf with ⟨r, rfl⟩
  exact le_iSup_of_le r (le_refl _)

/-- Fixed index equivalences `Fin 5 × Fin 4 ≃ Fin 20` and `Fin 3 × Fin 4 ≃ Fin 12`. -/
abbrev e20 : Fin 5 × Fin 4 ≃ Fin 20 := finProdFinEquiv
abbrev e12 : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv

/-- The 20 basic affine opens `O_{r, k} = basicOpen (fRect k r) ⊆ rectOpen k` on `U₁ ×_K T_K`. -/
def open20 (rk : Fin 5 × Fin 4) : U1_x_TK.Opens :=
  U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen rk.2) (fRect rk.2 rk.1.castSucc))

lemma open20_le_rectOpen (rk : Fin 5 × Fin 4) : open20 rk ≤ rectOpen rk.2 :=
  U1_x_TK.basicOpen_le _

lemma isAffineOpen_open20 (rk : Fin 5 × Fin 4) : IsAffineOpen (open20 rk) :=
  (isAffineOpen_rectOpen rk.2).basicOpen _

lemma isUnit_fRect_on_open20 (rk : Fin 5 × Fin 4) :
    IsUnit (secRes sU1xTK (open20_le_rectOpen rk) (fRect rk.2 rk.1.castSucc)) := by
  let hloc := (isAffineOpen_rectOpen rk.2).isLocalization_basicOpen
    (secToΓ sU1xTK (rectOpen rk.2) (fRect rk.2 rk.1.castSucc))
  let _ : Algebra (Sec sU1xTK (rectOpen rk.2)) (Sec sU1xTK (open20 rk)) :=
    (secRes sU1xTK (open20_le_rectOpen rk)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (fRect rk.2 rk.1.castSucc) (Sec sU1xTK (open20 rk)) := hloc
  exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK (open20 rk)) (fRect rk.2 rk.1.castSucc)

/-- The 20-open affine cover `cov20` of `U₁ ×_K T_K` indexed by `Fin 20 ≃ Fin 5 × Fin 4`. -/
abbrev cov20 : FinAffineCover U1_x_TK where
  m := 20
  open_ a := open20 (e20.symm a)
  isAffine a := isAffineOpen_open20 (e20.symm a)
  covers := by
    rw [eq_top_iff, ← iSup_rectOpen_eq_top]
    refine iSup_le fun k => ?_
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectOpen k)
      (fun r : Fin 5 => fRect k r.castSucc) (one_mem_span_fRect k)]
    refine iSup_le fun r => ?_
    refine le_iSup_of_le (e20 (r, k)) ?_
    rw [Equiv.symm_apply_apply]
    exact le_refl _

/-! ## Part 4: Instantiating `FiveOpenGysinData` and the Supported Class `[M']` -/

/-- The concrete `FiveOpenGysinData` instance on `U₁ ×_K T_K` with cover `cov20`! -/
def gysinDataU1xTK : FiveOpenGysinData sU1xTK cov20 where
  tag a := (e20.symm a).1
  f a i := secRes sU1xTK (open20_le_rectOpen (e20.symm a))
    (fRect (e20.symm a).2 i)
  rel a := by
    simp only [← map_mul, ← map_add, fRect_rel, map_zero]
  unit_tag a := isUnit_fRect_on_open20 (e20.symm a)
  trans a b W ha hb := by
    let ra := e20.symm a
    let rb := e20.symm b
    obtain ⟨L, hL⟩ := fRect_trans ra.2 rb.2
      (ha.trans (open20_le_rectOpen ra)) (hb.trans (open20_le_rectOpen rb))
    refine ⟨L, fun i => ?_⟩
    have h1 := AlgHom.congr_fun (secRes_comp sU1xTK hb (open20_le_rectOpen rb)) (fRect rb.2 i)
    have h2 := AlgHom.congr_fun (secRes_comp sU1xTK ha (open20_le_rectOpen ra)) (fRect ra.2 i)
    exact h1.trans ((hL i).trans (congrArg (L.1 ^ gysinWt i * ·) h2.symm))

/-- The open complement `W_{M'} = ⋃_{r < 3, k < 4} O_{r, k} = D_+(Q₂) ∪ D_+(h) ∪ D_+(u + Q₁)`
of the norm-contact family `M'` inside `U₁ ×_K T_K`. -/
def WM'_open : U1_x_TK.Opens :=
  ⨆ rk : Fin 3 × Fin 4, open20 (rk.1.castLE (by omega), rk.2)

/-- The open subscheme `W_{M'}` of `U₁ ×_K T_K`. -/
abbrev WM' : Scheme.{0} := WM'_open.toScheme

/-- Structure morphism `W_{M'} ⟶ Spec K`. -/
def sWM' : WM' ⟶ SpecK := WM'_open.ι ≫ sU1xTK

instance : WM'.IsSeparated := inferInstance

/-- The 12-open affine cover of `W_{M'}` induced by `{O_{r, k} : r < 3, k < 4}`. -/
abbrev covWM' : FinAffineCover WM' where
  m := 12
  open_ a :=
    let rk : Fin 3 × Fin 4 := e12.symm a
    WM'_open.ι ⁻¹ᵁ open20 (rk.1.castLE (by omega), rk.2)
  isAffine a := by
    let rk : Fin 3 × Fin 4 := e12.symm a
    have hle : open20 (rk.1.castLE (by omega), rk.2) ≤ WM'_open :=
      le_iSup_of_le rk (le_refl _)
    rw [← WM'_open.ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι WM'_open,
      inf_eq_right.mpr hle]
    exact isAffineOpen_open20 _
  covers := by
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hx : WM'_open.ι x ∈ WM'_open := x.2
    obtain ⟨rk, hrk⟩ := Opens.mem_iSup.mp hx
    refine ⟨e12 rk, ?_⟩
    change WM'_open.ι x ∈ open20 ((e12.symm (e12 rk)).1.castLE _, (e12.symm (e12 rk)).2)
    rw [Equiv.symm_apply_apply]
    exact hrk

/-- Refinement map `ρWM' : Fin 12 → Fin 20` embedding `covWM'` into `cov20` on tags `< 3`. -/
def ρWM' (a : Fin 12) : Fin 20 :=
  let rk : Fin 3 × Fin 4 := e12.symm a
  e20 (rk.1.castLE (by decide : 3 ≤ 5), rk.2)

lemma hρWM' (a : Fin 12) : covWM'.open_ a ≤ WM'_open.ι ⁻¹ᵁ cov20.open_ (ρWM' a) := by
  dsimp only [covWM', cov20, ρWM']
  rw [Equiv.symm_apply_apply]

lemma htagWM' (a : Fin 12) : (gysinDataU1xTK.tag (ρWM' a)).1 < 3 := by
  dsimp only [gysinDataU1xTK, ρWM']
  rw [Equiv.symm_apply_apply]
  exact (e12.symm a).1.2

/-- **The Canonical Supported Gysin Class `[M'] ∈ H⁴_{M'}(U₁ ×_K T_K / K)`!** -/
def gysinClassM' : H_dR_support (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov20⟩ ⟨covWM'⟩ 4 :=
  gysinDataU1xTK.supportClass rfl ⟨cov20⟩ ⟨covWM'⟩ covWM' ρWM' hρWM' htagWM'

/-- The image of `[M']` in ordinary `H⁴_{dR}(U₁ ×_K T_K / K)` is represented by the explicit
20-open cocycle `gysinDataU1xTK.cocycle`! -/
lemma gysinClassM'_to_H_dR :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov20⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov20⟩ cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
  gysinDataU1xTK.supportClass_to_H_dR rfl ⟨cov20⟩ ⟨covWM'⟩ covWM' ρWM' hρWM' htagWM'

/-- Handy membership criterion for `W_{M'}`: for any polynomial `P ∈ R₁[x₀,x₁,x₂,x₃]`
lying in `Ideal.span {Q2_R1, h_R1}`, its basic open `D_+(dehom k P) ⊆ rectOpen k` is contained in `WM'_open`! -/
lemma basicOpen_dehom_le_WM'_of_mem_ideal (k : Fin 4) (P : MvPolynomial (Fin 4) R1)
    (hP : P ∈ Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1))) :
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (dehom k P)) ≤ WM'_open := by
  rw [Ideal.mem_span_pair] at hP
  obtain ⟨A, B, hAB⟩ := hP
  set D := U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (dehom k P))
  have hD_le : D ≤ rectOpen k := U1_x_TK.basicOpen_le _
  have hD_aff : IsAffineOpen D := (isAffineOpen_rectOpen k).basicOpen _
  have huP : IsUnit (secRes sU1xTK hD_le (dehom k P)) := by
    let hloc := (isAffineOpen_rectOpen k).isLocalization_basicOpen
      (secToΓ sU1xTK (rectOpen k) (dehom k P))
    let _ : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK D) :=
      (secRes sU1xTK hD_le).toRingHom.toAlgebra
    have _ : IsLocalization.Away (dehom k P) (Sec sU1xTK D) := hloc
    exact IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK D) (dehom k P)
  let s : Fin 2 → Sec sU1xTK D :=
    ![secRes sU1xTK hD_le (dehom k Q2_R1), secRes sU1xTK hD_le (dehom k h_R1)]
  have h1 : (1 : Sec sU1xTK D) ∈ Ideal.span (Set.range s) := by
    have hP_mem : secRes sU1xTK hD_le (dehom k P) ∈ Ideal.span (Set.range s) := by
      have hAB' : secRes sU1xTK hD_le (dehom k P) =
          secRes sU1xTK hD_le (dehom k A) * s 0 + secRes sU1xTK hD_le (dehom k B) * s 1 := by
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← map_mul, ← map_add, ← hAB]
      rw [hAB']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    have htop := Ideal.eq_top_of_isUnit_mem _ hP_mem huP
    rw [htop]; trivial
  have hcov := iSup_basicOpen_eq_of_one_mem hD_aff s h1
  rw [← hcov]
  refine iSup_le fun r => ?_
  have hres : U1_x_TK.basicOpen (secToΓ sU1xTK D (s r)) =
      D ⊓ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (if r = 0 then dehom k Q2_R1 else dehom k h_R1)) := by
    fin_cases r
    · exact Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) (dehom k Q2_R1)) (homOfLE hD_le).op
    · exact Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) (dehom k h_R1)) (homOfLE hD_le).op
  rw [hres]
  fin_cases r
  · exact inf_le_right.trans (le_iSup_of_le ((0 : Fin 3), k) (le_refl _))
  · exact inf_le_right.trans (le_iSup_of_le ((1 : Fin 3), k) (le_refl _))

end FptGysinClass


