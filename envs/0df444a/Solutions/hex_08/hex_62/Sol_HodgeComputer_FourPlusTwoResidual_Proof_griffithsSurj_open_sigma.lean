-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_sigma
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:01:04.591433+00:00
-- url     : https://prove2.me/submissions/c86d8d9f-42a5-4523-ac1c-6216ba2aa789

import Definitions.hex_33.hex_b8.Def_HodgeComputerFPT_GriffithsSurj_OpenChain

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenSigmaProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

omit [CharZero K] in
private lemma deRhamAlgMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (x : DeRhamAlg K A) :
    deRhamAlgMap f₁ (deRhamAlgMap f₂ x) = deRhamAlgMap g₁ (deRhamAlgMap g₂ x) := by
  change ((deRhamAlgMap f₁).comp (deRhamAlgMap f₂)) x = ((deRhamAlgMap g₁).comp (deRhamAlgMap g₂)) x
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, h]

omit [CharZero K] in
private lemma deRhamAlgMap_u_smul_comm {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {hA : A} {hB : B} (φ : CubicExt hA →ₐ[K] CubicExt hB) (ψ : A →ₐ[K] B)
    (hu : φ CubicExt.uElem = CubicExt.uElem)
    (hbase : φ.comp (CubicExt.ofBase (K := K) (h := hA)) = (CubicExt.ofBase (K := K) (h := hB)).comp ψ)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (deRhamAlgMap ψ x) := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, hu,
      deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA))
        (CubicExt.ofBase (K := K) (h := hB)) ψ hbase x, ← Algebra.smul_def]

/-- `K`-algebra endomorphism of `CubicExt (toPolyLoc H H)` induced by `sigmaPolyLoc H hσH` when `σ(H) = H`. -/
private def sigmaCubicLoc (hσH : sigmaPoly K H = H) :
    CubicExt (toPolyLoc H H) →ₐ[K] CubicExt (toPolyLoc H H) where
  toFun x := ⟨sigmaPolyLoc H hσH x.p0, sigmaPolyLoc H hσH x.p1, sigmaPolyLoc H hσH x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2]
  commutes' c := by
    apply CubicExt.ext
    · exact (sigmaPolyLoc H hσH).toAlgHom.commutes c
    · exact map_zero (sigmaPolyLoc H hσH)
    · exact map_zero (sigmaPolyLoc H hσH)
  map_mul' x y := by
    have hHfix : sigmaPolyLoc H hσH (toPolyLoc H H) = toPolyLoc H H :=
      (sigmaPolyLoc_toPolyLoc H hσH H).trans (congrArg (toPolyLoc H) hσH)
    apply CubicExt.ext <;>
      simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hHfix]

omit [CharZero K] in
private lemma sigmaGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)]
    (hσH : sigmaP3Poly K H = H) (c : K) :
    sigmaGraded K H hσH (tkZeroEquiv K H c : CubicExt H) = (tkZeroEquiv K H c : CubicExt H) := by
  apply CubicExt.ext
  · exact (sigmaP3Poly K).toAlgHom.commutes c
  · exact map_zero (sigmaP3Poly K)
  · exact map_zero (sigmaP3Poly K)

lemma openTHToCubicLoc_sigma (hS : SmoothSextic K H) (hσH : sigmaPoly K H = H) :
    let hσH' : sigmaP3Poly K H = H := by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH
    (openTHToCubicLoc hS.isHomog).comp (sigmaOpenTHAlg hS hσH') =
      (sigmaCubicLoc hσH).comp (openTHToCubicLoc hS.isHomog) := by
  intro hσH'
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hS.isHomog).surjective s
  have hfix : sigmaGraded K H hσH' (ofBaseGraded K H H) = ofBaseGraded K H H := by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH']
  have hdeg := (ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog)
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (sigmaGraded K H hσH')
    (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH') (sigmaGraded_bijective K H hσH'))
    (sigmaGraded_zeroEquiv hσH')
    (sigmaTK_comp_sT K H hS.isHomog hσH') hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge z
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((sigmaGraded K H hσH').map_mem hdeg) (by omega) hfix.symm
    ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z))
  have hcast_id : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm)
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
          (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z := by
    have haux : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) a),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm)
          ((awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom w) = w := by
      intro a b hab; subst hab; intro w; rfl
    exact haux hfix _
  rw [hcast_id] at hcast
  have hσ_sec : sigmaOpenTHAlg hS hσH' (openTHAwayEquiv hS.isHomog z) =
      openTHAwayEquiv hS.isHomog
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
            (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z)) := by
    let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega) z
    let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
            (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H) z))
    have hle_σ : Proj.basicOpen (cyclicGrading K H) (sigmaGraded K H hσH' (ofBaseGraded K H H)) ≤
        sigmaTK K H hS.isHomog hσH' ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
      (Proj.map_preimage_basicOpen _ _ _).ge
    have hcast' : secPullback (sigmaTK_comp_sT K H hS.isHomog hσH') hle_σ y1 =
        secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
      hmap.trans hcast
    have h1 := congrArg (secRes (sT K H hS.isHomog)
      (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
    have hcomp_L : (secPullback (sigmaTK_comp_sT K H hS.isHomog hσH')
        (by rw [openTH_eq_basicOpen hS.isHomog, sigmaTK, Proj.map_preimage_basicOpen, hfix])).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog))) =
        (secRes (sT K H hS.isHomog)
          (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secPullback (sigmaTK_comp_sT K H hS.isHomog hσH') hle_σ) := by
      rw [secPullback_comp_secRes, secRes_comp_secPullback]
    have hcomp_R : (secRes (sT K H hS.isHomog)
        (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
        secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog)) :=
      secRes_comp _ _ _
    exact ((congrArg (fun φ => φ y1) hcomp_L).trans h1).trans (congrArg (fun φ => φ y2) hcomp_R)
  change valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (sigmaOpenTHAlg hS hσH' (openTHAwayEquiv hS.isHomog z))) =
    sigmaCubicLoc hσH (valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (openTHAwayEquiv hS.isHomog z)))
  rw [hσ_sec]
  erw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) hdeg
  have hmk_σ : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx)) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n (sigmaGraded K H hσH' x)
        ((sigmaGraded K H hσH').map_mem hx) := by
    apply HomogeneousLocalization.val_injective
    have hcast_mk : ∀ {a b : CubicExt H} (hab : a = b) (ha : a ∈ cyclicGrading K H 6)
        (hb : b ∈ cyclicGrading K H 6) (y : CubicExt H) (hy : y ∈ cyclicGrading K H (n • 6)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha n y hy) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hb n y hy := by
      intro a b hab; subst hab; intro _ _ _ _; rfl
    have hproj : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (sigmaGraded K H hσH')
        (sigmaGraded_zeroEquiv hσH') (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((sigmaGraded K H hσH').map_mem hdeg) n
          (sigmaGraded K H hσH' x) ((sigmaGraded K H hσH').map_mem hx) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hproj, hcast_mk hfix ((sigmaGraded K H hσH').map_mem hdeg) hdeg]
  rw [hmk_σ, valToCubicLoc_mk, valToCubicLoc_mk]
  apply CubicExt.ext <;>
    simp [sigmaGraded, sigmaCubicAut, sigmaCubicLoc, map_mul, map_pow, sigmaPolyLoc_invH,
      sigmaPolyLoc_toPolyLoc, sigmaPoly_eq_sigmaP3Poly]

/-- `openZetaToEulerChain` intertwines `sigmaOpenTHAlg` with `sigmaEulerChain`! -/
lemma openZetaToEulerChain_sigma (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hσω : deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1 ∈
      eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1, hσω⟩ =
      (sigmaEulerChain H hS.isHomog hσH).f (Int.ofNat p) (openZetaToEulerFun hS ζ hζ p ω) := by
  let hσH' : sigmaP3Poly K H = H := by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH
  apply Subtype.ext; apply Subtype.ext
  apply (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).injective
  let x := (openZetaToEulerFun hS ζ hζ p ω).1.1
  have hL : ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p
      (openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS hσH') p ω.1, hσω⟩).1.1).1 :
        deRhamModule K (CubicExt (toPolyLoc H H)) p).1 =
      deRhamAlgMap (openTHToCubicLoc hS.isHomog) (deRhamAlgMap (sigmaOpenTHAlg hS hσH') ω.1.1) :=
    congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS hσH') p ω.1, hσω⟩))
  have hbase : deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1.1 =
      CubicExt.uElem (h := toPolyLoc H H) •
        deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x.1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  apply Subtype.ext; apply Subtype.ext
  refine hL.trans ?_
  refine (deRhamAlgMap_square (openTHToCubicLoc hS.isHomog) (sigmaOpenTHAlg hS hσH')
    (sigmaCubicLoc hσH) (openTHToCubicLoc hS.isHomog) (openTHToCubicLoc_sigma hS hσH) ω.1.1).trans ?_
  refine (congrArg (deRhamAlgMap (sigmaCubicLoc hσH)) hbase).trans ?_
  exact deRhamAlgMap_u_smul_comm (sigmaCubicLoc hσH) (sigmaPolyLoc H hσH).toAlgHom
    (by apply CubicExt.ext <;> simp [sigmaCubicLoc, CubicExt.uElem])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [sigmaCubicLoc, CubicExt.ofBase])
    x.1

end OpenSigmaProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenSigmaProp.{u} where
  openZetaToEulerChain_sigma := @FptGriffithsSurj.openZetaToEulerChain_sigma.{u}
