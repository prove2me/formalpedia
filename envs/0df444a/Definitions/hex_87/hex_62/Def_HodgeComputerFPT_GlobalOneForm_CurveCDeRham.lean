-- Prove2me | Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham
-- name    : HodgeComputerFPT_GlobalOneForm_CurveCDeRham
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:17:44.286666+00:00
-- url     : https://prove2.me/theorems/8762d134-279b-509e-aa05-b3d32ea9e6c2
-- title:
--   HodgeComputer definitions: GlobalOneForm CurveCDeRham
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_CurveCDeRham` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

universe u

section CurveCDeRhamDefs

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace GlueTwoAffineData

noncomputable def secEquivOfOpenImmersion {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {B : Type} [CommRing B] [Algebra K B]
    (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι]
    (hιs : ι ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    {V : X.Opens} (hV : ι.opensRange = V) :
    HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B := by
  have hImg : ι ''ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens) = V := by
    rw [← hV]; apply Opens.ext; ext x; simp [Scheme.Hom.opensRange]
  let e1 : Γ(X, V) ≅ Γ(Spec (CommRingCat.of B), ⊤) :=
    X.presheaf.mapIso (eqToIso hImg).op ≪≫ ι.appIso ⊤
  let e2 : Γ(X, V) ≅ CommRingCat.of B := e1 ≪≫ Scheme.ΓSpecIso (CommRingCat.of B)
  refine
    { toRingEquiv := e2.commRingCatIsoToRingEquiv
      commutes' := fun c => ?_ }
  change (X.presheaf.map (eqToHom hImg).op ≫ (ι.appIso ⊤).hom ≫
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom
    ((sX.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) = algebraMap K B c
  rw [ι.appIso_hom' ⊤]
  have he0 : V ≤ sX ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h1 : sX.appLE ⊤ V he0 ≫ X.presheaf.map (eqToHom hImg).op ≫
      ι.appLE (ι ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq ι ⊤).ge =
      (ι ≫ sX).appTop := by
    rw [Subsingleton.elim (eqToHom hImg) (homOfLE hImg.le), ← Category.assoc,
      Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
    rfl
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (ι ≫ sX).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom c = algebraMap K B c := by
    rw [hιs]
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K B))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom = CommRingCat.ofHom (algebraMap K B) := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [hSpec]; rfl
  rw [← h1] at h2
  simpa only [← Category.assoc, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using h2

lemma secEquivOfOpenImmersion_apply {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {B : Type} [CommRing B] [Algebra K B]
    (ι : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion ι]
    (hιs : ι ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    {V : X.Opens} (hV : ι.opensRange = V)
    (hImg : ι ''ᵁ ⊤ = V) (x : HodgeComputer.CechDeRham.Sec sX V) :
    secEquivOfOpenImmersion sX ι hιs hV x =
      (X.presheaf.map (eqToHom hImg).op ≫
        ι.appLE (ι ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq ι ⊤).ge ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom x := by
  change (X.presheaf.map (eqToHom hImg).op ≫ (ι.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom x = _
  rw [ι.appIso_hom' ⊤]

end GlueTwoAffineData

lemma kaehlerMap_toAlgHom_eq {K D L : Type} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    (ω : KaehlerDifferential K D) :
    HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K D L) ω = KaehlerDifferential.map K K D L ω := by
  have hmem : ω ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun a x _ hx => by
      rw [HodgeComputer.CechDeRham.kaehlerMap_smul, map_smul, hx, IsScalarTower.coe_toAlgHom', algebraMap_smul]) hmem
  rintro _ ⟨a, rfl⟩
  rw [HodgeComputer.CechDeRham.kaehlerMap_D, KaehlerDifferential.map_D]; rfl

private theorem not_maximal_bot_of_integral_over_poly {K O L : Type*} [Field K]
    [CommRing O] [IsDomain O] [Algebra K O] [Algebra (Polynomial K) O]
    [IsScalarTower K (Polynomial K) O]
    [Field L] [Algebra (Polynomial K) L] [Algebra O L] [IsScalarTower (Polynomial K) O L]
    (ht_inj : Function.Injective (algebraMap (Polynomial K) L))
    (hO_int : ∀ x : O, IsIntegral (Polynomial K) x) :
    ¬ (⊥ : Ideal O).IsMaximal := by
  intro hmax
  let _ : Field (O ⧸ (⊥ : Ideal O)) := Ideal.Quotient.field (⊥ : Ideal O)
  let xO : O := algebraMap (Polynomial K) O Polynomial.X
  have hxO_ne : xO ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (ht_inj (by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
      change algebraMap O L xO = algebraMap (Polynomial K) L 0
      rw [h0, map_zero, map_zero]))
  have hmk_ne : Ideal.Quotient.mk (⊥ : Ideal O) xO ≠ 0 := fun h0 =>
    hxO_ne (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (⊥ : Ideal O) xO)⁻¹
  have hxu : xO * u = 1 := by
    have h1 : Ideal.Quotient.mk (⊥ : Ideal O) (xO * u - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hu, mul_inv_cancel₀ hmk_ne, sub_self]
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  obtain ⟨P, hPmon, hPu⟩ := hO_int u
  have hPu' : Polynomial.aeval u P = 0 := by rwa [Polynomial.aeval_def]
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon hd0
    rw [hP1, map_one] at hPu'
    exact one_ne_zero hPu'
  let Q : Polynomial K := 1 + ∑ i ∈ Finset.range d, P.coeff i * Polynomial.X ^ (d - i)
  have hQ0 : algebraMap (Polynomial K) L Q = 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) O L]
    have hO0 : algebraMap (Polynomial K) O Q = 0 := by
      have h1 : xO ^ d * Polynomial.aeval u P = 0 := by rw [hPu', mul_zero]
      rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ, hPmon.coeff_natDegree,
        map_add, map_sum, map_one, one_mul, map_pow, Polynomial.aeval_X, mul_add] at h1
      have hxd : xO ^ d * u ^ d = 1 := by rw [← mul_pow, hxu, one_pow]
      have hsum : xO ^ d * ∑ i ∈ Finset.range d, Polynomial.aeval u (Polynomial.C (P.coeff i) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range d, algebraMap (Polynomial K) O (P.coeff i * Polynomial.X ^ (d - i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
        have hxi : xO ^ d * u ^ i = xO ^ (d - i) := by
          calc xO ^ d * u ^ i = xO ^ (d - i) * (xO ^ i * u ^ i) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hid]
            _ = xO ^ (d - i) := by rw [← mul_pow, hxu, one_pow, mul_one]
        calc xO ^ d * (algebraMap (Polynomial K) O (P.coeff i) * u ^ i)
            = algebraMap (Polynomial K) O (P.coeff i) * (xO ^ d * u ^ i) := by ring
          _ = algebraMap (Polynomial K) O (P.coeff i) * xO ^ (d - i) := by rw [hxi]
      rw [hxd, hsum] at h1
      simpa only [Q, map_add, map_one, map_sum, add_comm] using h1
    rw [hO0, map_zero]
  have hQeq0 : Q = 0 := ht_inj (hQ0.trans (map_zero _).symm)
  have hev0 := congrArg (Polynomial.evalRingHom (0 : K)) hQeq0
  simp only [Q, map_add, map_one, map_sum, map_mul, map_pow, map_zero, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at hev0
  have hsum0 : ∑ i ∈ Finset.range d, Polynomial.eval 0 (P.coeff i) * (0 : K) ^ (d - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hpos : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    rw [zero_pow hpos, mul_zero]
  rw [hsum0, add_zero] at hev0
  exact one_ne_zero hev0

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

/-- **15-Line Local-to-Global Vanishing of `Ω²_{O/K}`:**
If `O` is a `K`-algebra whose Kähler differentials are locally free of rank 1 at every maximal ideal `v`,
then `deRhamModule K O 2 = 0`! -/
theorem deRhamModule_two_eq_zero_of_local_rank_one {K O : Type u} [CommRing K] [CommRing O] [Algebra K O]
    (hloc : ∀ (v : Ideal O) (hv : v.IsMaximal),
      have := hv.isPrime
      Nonempty (Module.Basis (Fin 1) (Localization.AtPrime v) (KaehlerDifferential K (Localization.AtPrime v))))
    (x : HodgeComputer.CechDeRham.deRhamModule K O 2) : x = 0 := by
  classical
  apply Subtype.ext
  change x.1 = 0
  let ann : Ideal O :=
    { carrier := { a : O | a • x.1 = 0 }
      add_mem' := fun {a b} ha hb => by
        change (a + b) • x.1 = 0
        change a • x.1 = 0 at ha
        change b • x.1 = 0 at hb
        rw [add_smul, ha, hb, add_zero]
      zero_mem' := by change (0 : O) • x.1 = 0; rw [zero_smul]
      smul_mem' := fun r {a} ha => by
        change (r * a) • x.1 = 0
        change a • x.1 = 0 at ha
        rw [mul_smul, ha, smul_zero] }
  have hann_top : ann = ⊤ := by
    by_contra hne
    obtain ⟨v, hv_max, hv_le⟩ := Ideal.exists_le_maximal ann hne
    have : v.IsPrime := hv_max.isPrime
    obtain ⟨bv⟩ := hloc v hv_max
    let Ov := Localization.AtPrime v
    have hlocK : IsLocalizedModule v.primeCompl
        ((KaehlerDifferential.map K K O Ov).restrictScalars O) :=
      isLocalizedModule_kaehler (K := K) (A := O) (B := Ov) v.primeCompl
    -- Lift `bv 0` to `u₀ / s₀` with `u₀ : Ω¹_{O/K}`, `s₀ ∉ v`:
    obtain ⟨⟨u₀, s₀⟩, hu₀⟩ := IsLocalizedModule.surj v.primeCompl
      ((KaehlerDifferential.map K K O Ov).restrictScalars O) (bv 0)
    -- Every `ω : Ω¹_{O/K}` satisfies `∃ s ∉ v, ∃ p : O, s • ω = p • u₀`!
    have hmul_u0 : ∀ ω : KaehlerDifferential K O, ∃ (s : v.primeCompl) (p : O), s.1 • ω = p • u₀ := by
      intro ω
      let r : Ov := bv.repr (KaehlerDifferential.map K K O Ov ω) 0
      have hω_eq : KaehlerDifferential.map K K O Ov ω = r • bv 0 := by
        have hsum := bv.sum_repr (KaehlerDifferential.map K K O Ov ω)
        rw [Fin.sum_univ_one] at hsum
        exact hsum.symm
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj v.primeCompl r
      have hscaled : KaehlerDifferential.map K K O Ov ((t.1 * s₀.1) • ω) =
          KaehlerDifferential.map K K O Ov (a • u₀) := by
        rw [map_smul, map_smul, hω_eq, ← algebraMap_smul Ov, ← algebraMap_smul Ov]
        have ht : algebraMap O Ov t.1 • (r • bv 0) = algebraMap O Ov a • bv 0 := by
          rw [smul_smul, mul_comm (algebraMap O Ov t.1) r, hat]
        have hs : algebraMap O Ov s₀.1 • bv 0 = KaehlerDifferential.map K K O Ov u₀ := by
          simpa [Submonoid.smul_def, ← algebraMap_smul Ov] using hu₀
        calc algebraMap O Ov (t.1 * s₀.1) • (r • bv 0)
            = algebraMap O Ov s₀.1 • (algebraMap O Ov t.1 • (r • bv 0)) := by
                rw [map_mul, mul_comm, mul_smul]
          _ = algebraMap O Ov s₀.1 • (algebraMap O Ov a • bv 0) := by rw [ht]
          _ = algebraMap O Ov a • (algebraMap O Ov s₀.1 • bv 0) := smul_comm _ _ _
          _ = algebraMap O Ov a • KaehlerDifferential.map K K O Ov u₀ := by rw [hs]
          _ = a • KaehlerDifferential.map K K O Ov u₀ := algebraMap_smul Ov a _
      have hsub0 : ((KaehlerDifferential.map K K O Ov).restrictScalars O)
          ((t.1 * s₀.1) • ω - a • u₀) = 0 := by
        change KaehlerDifferential.map K K O Ov ((t.1 * s₀.1) • ω - a • u₀) = 0
        rw [map_sub, hscaled, sub_self]
      obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff v.primeCompl
        ((KaehlerDifferential.map K K O Ov).restrictScalars O)).mp hsub0
      refine ⟨c * (t * s₀), c.1 * a, ?_⟩
      have hc' : c.1 • ((t.1 * s₀.1) • ω) - c.1 • (a • u₀) = 0 := by
        simpa [Submonoid.smul_def, smul_sub] using hc
      simpa only [Submonoid.coe_mul, mul_smul] using sub_eq_zero.mp hc'
    -- Any element of `(range ι)^2` is annihilated by some `s ∈ v.primeCompl`!
    have hkill2 : ∀ y ∈ (LinearMap.range (ExteriorAlgebra.ι O (M := KaehlerDifferential K O))) ^ 2,
        ∃ s : v.primeCompl, s.1 • y = 0 := by
      intro y hy
      rw [pow_two] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        obtain ⟨ω₁, rfl⟩ := LinearMap.mem_range.mp ha
        obtain ⟨ω₂, rfl⟩ := LinearMap.mem_range.mp hb
        obtain ⟨s₁, p₁, h1⟩ := hmul_u0 ω₁
        obtain ⟨s₂, p₂, h2⟩ := hmul_u0 ω₂
        refine ⟨s₁ * s₂, ?_⟩
        change (s₁.1 * s₂.1) • (ExteriorAlgebra.ι O ω₁ * ExteriorAlgebra.ι O ω₂) = 0
        calc (s₁.1 * s₂.1) • (ExteriorAlgebra.ι O ω₁ * ExteriorAlgebra.ι O ω₂)
            = (s₁.1 • ExteriorAlgebra.ι O ω₁) * (s₂.1 • ExteriorAlgebra.ι O ω₂) := by
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          _ = ExteriorAlgebra.ι O (s₁.1 • ω₁) * ExteriorAlgebra.ι O (s₂.1 • ω₂) := by
                rw [map_smul, map_smul]
          _ = ExteriorAlgebra.ι O (p₁ • u₀) * ExteriorAlgebra.ι O (p₂ • u₀) := by rw [h1, h2]
          _ = (p₁ * p₂) • (ExteriorAlgebra.ι O u₀ * ExteriorAlgebra.ι O u₀) := by
                rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, smul_zero]
      · intro a b ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        refine ⟨s₁ * s₂, ?_⟩
        calc (s₁ * s₂).1 • (a + b) = s₂.1 • (s₁.1 • a) + s₁.1 • (s₂.1 • b) := by
              rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, smul_comm s₁.1 s₂.1 a]
          _ = 0 := by rw [hs₁, hs₂, smul_zero, smul_zero, add_zero]
    obtain ⟨s, hs⟩ := hkill2 x.1 x.2
    exact s.2 (hv_le hs)
  have h1 : (1 : O) ∈ ann := by rw [hann_top]; trivial
  simpa only [ann, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, one_smul] using h1

theorem o0_deRhamModule_two_eq_zero (x : HodgeComputer.CechDeRham.deRhamModule K O0Ring 2) : x = 0 :=
  deRhamModule_two_eq_zero_of_local_rank_one (fun v hv => by
    have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := O0Ring) (L := LGamma)
      tParamL_transcendental (fun a => IsIntegral.of_finite (Polynomial K) a) (h0 ▸ hv)
    exact ⟨o0_dvr_kaehlerBasis v hv_ne⟩) x

theorem oInf_deRhamModule_two_eq_zero (x : HodgeComputer.CechDeRham.deRhamModule K OInfRing 2) : x = 0 :=
  deRhamModule_two_eq_zero_of_local_rank_one (fun v hv => by
    have hv_ne : v ≠ ⊥ := fun h0 => not_maximal_bot_of_integral_over_poly (K := K) (O := OInfRing) (L := LGammaInf)
      tParamL_inv_transcendental (fun a => IsIntegral.of_finite (Polynomial K) a) (h0 ▸ hv)
    exact ⟨oInf_dvr_kaehlerBasis v hv_ne⟩) x

/-- Canonical 2-open affine cover `{V₀, V_∞}` of `curveC`. -/
noncomputable def covCurveC : HodgeComputer.CechDeRham.FinAffineCover curveC where
  m := 2
  open_ i := if i = 0 then curveOpen false else curveOpen true
  isAffine i := by fin_cases i <;> simp [isAffineOpen_curveOpen]
  covers := by
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hcov : x ∈ ⨆ b : Bool, curveOpen b := by rw [iSup_curveOpen_eq_top]; trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hcov
    cases b
    · exact ⟨0, by simpa using hb⟩
    · exact ⟨1, by simpa using hb⟩

theorem hCurveC_cov : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC) := ⟨covCurveC⟩

/-- Canonical 1-open affine cover `{⊤}` of `curveU1.toScheme`. -/
noncomputable def covCurveU1 : HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme where
  m := 1
  open_ _ := ⊤
  isAffine _ := by
    rw [← curveU1.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Opens.opensRange_ι]
    exact isAffineOpen_curveU1
  covers := by
    apply Opens.ext; ext x; simp

theorem hCurveU1_cov : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme) := ⟨covCurveU1⟩

/-- Section equivalence `Sec sC (curveOpen false) ≃ₐ[K] O0Ring`. -/
noncomputable def secEquivCurve0 : HodgeComputer.CechDeRham.Sec sC (curveOpen false) ≃ₐ[K] O0Ring :=
  GlueTwoAffineData.secEquivOfOpenImmersion sC (curveGlueData.ι false)
    (curveOpenCover.ι_glueMorphisms _ _ false) rfl

/-- Section equivalence `Sec sC (curveOpen true) ≃ₐ[K] OInfRing`. -/
noncomputable def secEquivCurveInf : HodgeComputer.CechDeRham.Sec sC (curveOpen true) ≃ₐ[K] OInfRing :=
  GlueTwoAffineData.secEquivOfOpenImmersion sC (curveGlueData.ι true)
    (curveOpenCover.ι_glueMorphisms _ _ true) rfl

private lemma curveU1Hom_comp_sC :
    curveU1Hom ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K R1)) := by
  have h0 : curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
    curveOpenCover.ι_glueMorphisms _ _ false
  rw [curveU1Hom, Category.assoc, h0, ← Spec.map_comp]
  congr 1

/-- Section equivalence `Sec sC curveU1 ≃ₐ[K] R1`. -/
noncomputable def secEquivCurveU1Open : HodgeComputer.CechDeRham.Sec sC curveU1 ≃ₐ[K] R1 :=
  GlueTwoAffineData.secEquivOfOpenImmersion sC curveU1Hom curveU1Hom_comp_sC rfl

/-- Compatibility of `secEquivCurve0` and `secEquivCurveU1Open` with restriction `curveU1 ≤ curveOpen false`. -/
lemma secEquivCurveU1Open_res (x : HodgeComputer.CechDeRham.Sec sC (curveOpen false)) :
    secEquivCurveU1Open (HodgeComputer.CechDeRham.secRes sC curveU1_le_curveOpen_false x) =
      algebraMap O0Ring R1 (secEquivCurve0 x) := by
  have hImgU1 : curveU1Hom ''ᵁ ⊤ = curveU1 := by
    apply Opens.ext; ext y; simp [curveU1, Scheme.Hom.opensRange]
  have hImg0 : curveGlueData.ι false ''ᵁ ⊤ = curveOpen false := by
    apply Opens.ext; ext y; simp [curveOpen, Scheme.Hom.opensRange]
  rw [show secEquivCurveU1Open (HodgeComputer.CechDeRham.secRes sC curveU1_le_curveOpen_false x) = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC curveU1Hom curveU1Hom_comp_sC rfl hImgU1 _,
      show secEquivCurve0 x = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC (curveGlueData.ι false)
          (curveOpenCover.ι_glueMorphisms _ _ false) rfl hImg0 x]
  let fLoc := Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1))
  have hle : curveU1Hom ''ᵁ ⊤ ≤ curveGlueData.ι false ''ᵁ ⊤ := by
    rw [hImgU1, hImg0]; exact curveU1_le_curveOpen_false
  have hnat : curveC.presheaf.map (homOfLE curveU1_le_curveOpen_false).op ≫
      curveC.presheaf.map (eqToHom hImgU1).op ≫
      curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveU1Hom ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of R1)).hom =
      curveC.presheaf.map (eqToHom hImg0).op ≫
      (curveGlueData.ι false).appLE (curveGlueData.ι false ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (curveGlueData.ι false) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom ≫ CommRingCat.ofHom (algebraMap O0Ring R1) := by
    have hcomp : (curveGlueData.ι false).appLE (curveGlueData.ι false ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (curveGlueData.ι false) ⊤).ge ≫ fLoc.appTop =
        curveC.presheaf.map (homOfLE hle).op ≫
          curveU1Hom.appLE (curveU1Hom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveU1Hom ⊤).ge := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
      exact Scheme.Hom.appLE_comp_appLE fLoc (curveGlueData.ι false) _ _ _ _ _
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom ≫ CommRingCat.ofHom (algebraMap O0Ring R1) =
        fLoc.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R1)).hom := by
      rw [← Scheme.ΓSpecIso_naturality]
    rw [hSpec, ← Category.assoc ((curveGlueData.ι false).appLE _ _ _), hcomp]
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hnat

/-- The overlap open immersion `ι₀∞ : Spec O0AwayT ⟶ curveC` with range `curveOpen false ⊓ curveOpen true`. -/
private noncomputable def curveOverlapHom : Spec (CommRingCat.of O0AwayT) ⟶ curveC :=
  Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫ curveGlueData.ι false

private lemma curveOverlapHom_eq_right :
    curveOverlapHom =
      Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫ curveGlueData.ι true := by
  exact (curveGlueData.glue_condition false true).symm

private instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT))) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization tO0

private instance : IsOpenImmersion curveOverlapHom :=
  @AlgebraicGeometry.IsOpenImmersion.comp _ _ _ _ _ inferInstance (curveGlueData.ι_isOpenImmersion false)

private lemma opensRange_curveOverlapHom :
    curveOverlapHom.opensRange = curveOpen false ⊓ curveOpen true := by
  have hpb := curveGlueData.vPullbackConeIsLimit false true
  let iso := Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) hpb
  have hfst : iso.inv ≫ Limits.pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) =
      curveGlueData.f false true :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  apply Opens.ext; ext x
  change x ∈ Set.range curveOverlapHom.base ↔ x ∈ curveOpen false ∧ x ∈ curveOpen true
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨(Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT))).base z, rfl⟩, ?_⟩
    rw [curveOverlapHom_eq_right]
    exact ⟨(Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT))).base z, rfl⟩
  · rintro ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩
    obtain ⟨w, hwl, _⟩ := Scheme.Pullback.exists_preimage_pullback y₀ y₁ (hy₀.trans hy₁.symm)
    refine ⟨iso.hom.base w, ?_⟩
    have hcomp : iso.hom ≫ curveOverlapHom =
        Limits.pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) ≫ curveGlueData.ι false := by
      change iso.hom ≫ curveGlueData.f false true ≫ curveGlueData.ι false = _
      rw [← hfst, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc curveOverlapHom.base (iso.hom.base w) = (iso.hom ≫ curveOverlapHom).base w := rfl
      _ = (Limits.pullback.fst (curveGlueData.ι false) (curveGlueData.ι true) ≫ curveGlueData.ι false).base w := by
            rw [hcomp]
      _ = (curveGlueData.ι false).base ((Limits.pullback.fst (curveGlueData.ι false) (curveGlueData.ι true)).base w) := rfl
      _ = (curveGlueData.ι false).base y₀ := congrArg (curveGlueData.ι false).base hwl
      _ = x := hy₀

/-- Section equivalence `Sec sC (curveOpen false ⊓ curveOpen true) ≃ₐ[K] O0AwayT`. -/
noncomputable def secEquivCurve0Inf :
    HodgeComputer.CechDeRham.Sec sC (curveOpen false ⊓ curveOpen true) ≃ₐ[K] O0AwayT :=
  GlueTwoAffineData.secEquivOfOpenImmersion sC curveOverlapHom
    (by
      have h0 : curveGlueData.ι false ≫ sC = Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) :=
        curveOpenCover.ι_glueMorphisms _ _ false
      rw [curveOverlapHom, Category.assoc, h0, ← Spec.map_comp]
      congr 1)
    opensRange_curveOverlapHom

lemma secEquivCurve0Inf_res_left (x : HodgeComputer.CechDeRham.Sec sC (curveOpen false)) :
    secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC inf_le_left x) =
      algebraMap O0Ring O0AwayT (secEquivCurve0 x) := by
  have hImg01 : curveOverlapHom ''ᵁ ⊤ = curveOpen false ⊓ curveOpen true := by
    rw [← opensRange_curveOverlapHom]; apply Opens.ext; ext y; simp [Scheme.Hom.opensRange]
  have hImg0 : curveGlueData.ι false ''ᵁ ⊤ = curveOpen false := by
    apply Opens.ext; ext y; simp [curveOpen, Scheme.Hom.opensRange]
  rw [show secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC inf_le_left x) = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC curveOverlapHom _ opensRange_curveOverlapHom hImg01 _,
      show secEquivCurve0 x = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC (curveGlueData.ι false)
          (curveOpenCover.ι_glueMorphisms _ _ false) rfl hImg0 x]
  let f0 := Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT))
  have hle : curveOverlapHom ''ᵁ ⊤ ≤ curveGlueData.ι false ''ᵁ ⊤ := by
    rw [hImg01, hImg0]; exact inf_le_left
  have hnat : curveC.presheaf.map (homOfLE (inf_le_left : curveOpen false ⊓ curveOpen true ≤ curveOpen false)).op ≫
      curveC.presheaf.map (eqToHom hImg01).op ≫
      curveOverlapHom.appLE (curveOverlapHom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveOverlapHom ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of O0AwayT)).hom =
      curveC.presheaf.map (eqToHom hImg0).op ≫
      (curveGlueData.ι false).appLE (curveGlueData.ι false ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (curveGlueData.ι false) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom ≫ CommRingCat.ofHom (algebraMap O0Ring O0AwayT) := by
    have hcomp : (curveGlueData.ι false).appLE (curveGlueData.ι false ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (curveGlueData.ι false) ⊤).ge ≫ f0.appTop =
        curveC.presheaf.map (homOfLE hle).op ≫
          curveOverlapHom.appLE (curveOverlapHom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveOverlapHom ⊤).ge := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
      exact Scheme.Hom.appLE_comp_appLE f0 (curveGlueData.ι false) _ _ _ _ _
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom ≫ CommRingCat.ofHom (algebraMap O0Ring O0AwayT) =
        f0.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of O0AwayT)).hom := by
      rw [← Scheme.ΓSpecIso_naturality]
    rw [hSpec, ← Category.assoc ((curveGlueData.ι false).appLE _ _ _), hcomp]
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hnat

lemma secEquivCurve0Inf_res_right (x : HodgeComputer.CechDeRham.Sec sC (curveOpen true)) :
    secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC inf_le_right x) =
      overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT (secEquivCurveInf x)) := by
  have hImg01 : curveOverlapHom ''ᵁ ⊤ = curveOpen false ⊓ curveOpen true := by
    rw [← opensRange_curveOverlapHom]; apply Opens.ext; ext y; simp [Scheme.Hom.opensRange]
  have hImg1 : curveGlueData.ι true ''ᵁ ⊤ = curveOpen true := by
    apply Opens.ext; ext y; simp [curveOpen, Scheme.Hom.opensRange]
  rw [show secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC inf_le_right x) = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC curveOverlapHom _ opensRange_curveOverlapHom hImg01 _,
      show secEquivCurveInf x = _ from
        GlueTwoAffineData.secEquivOfOpenImmersion_apply sC (curveGlueData.ι true)
          (curveOpenCover.ι_glueMorphisms _ _ true) rfl hImg1 x]
  let gR : OInfRing →+* O0AwayT := overlapEquiv.symm.toRingHom.comp (algebraMap OInfRing OInfAwayT)
  let f1 := Spec.map (CommRingCat.ofHom gR)
  have hf1_eq : curveOverlapHom = f1 ≫ curveGlueData.ι true := by
    rw [curveOverlapHom_eq_right, ← Category.assoc, ← Spec.map_comp]; rfl
  have hle : curveOverlapHom ''ᵁ ⊤ ≤ curveGlueData.ι true ''ᵁ ⊤ := by
    rw [hImg01, hImg1]; exact inf_le_right
  have hnat : curveC.presheaf.map (homOfLE (inf_le_right : curveOpen false ⊓ curveOpen true ≤ curveOpen true)).op ≫
      curveC.presheaf.map (eqToHom hImg01).op ≫
      curveOverlapHom.appLE (curveOverlapHom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveOverlapHom ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of O0AwayT)).hom =
      curveC.presheaf.map (eqToHom hImg1).op ≫
      (curveGlueData.ι true).appLE (curveGlueData.ι true ''ᵁ ⊤) ⊤
        (Scheme.Hom.preimage_image_eq (curveGlueData.ι true) ⊤).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of OInfRing)).hom ≫ CommRingCat.ofHom gR := by
    have hcomp : (curveGlueData.ι true).appLE (curveGlueData.ι true ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (curveGlueData.ι true) ⊤).ge ≫ f1.appTop =
        curveC.presheaf.map (homOfLE hle).op ≫
          curveOverlapHom.appLE (curveOverlapHom ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq curveOverlapHom ⊤).ge := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
      have hEq : ∀ {f g : Spec (CommRingCat.of O0AwayT) ⟶ curveC} (h : f = g)
          (U : curveC.Opens) (V : (Spec (CommRingCat.of O0AwayT)).Opens)
          (ef : V ≤ f ⁻¹ᵁ U) (eg : V ≤ g ⁻¹ᵁ U), f.appLE U V ef = g.appLE U V eg := by
        intro f g h; subst h; intros; rfl
      exact (Scheme.Hom.appLE_comp_appLE f1 (curveGlueData.ι true) _ _ _ _ _).trans
        (hEq hf1_eq.symm _ _ _ _)
    have hSpec : (Scheme.ΓSpecIso (CommRingCat.of OInfRing)).hom ≫ CommRingCat.ofHom gR =
        f1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of O0AwayT)).hom := by
      rw [← Scheme.ΓSpecIso_naturality]
    rw [hSpec, ← Category.assoc ((curveGlueData.ι true).appLE _ _ _), hcomp]
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hnat

/-- Canonical 0-form `a ↦ algebraMap a ∈ Ω⁰_{A/K}`. -/
noncomputable def deRham0OfVal {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (a : A) :
    HodgeComputer.CechDeRham.deRhamModule K A 0 :=
  ⟨algebraMap A (ExteriorAlgebra A (KaehlerDifferential K A)) a, by
    change algebraMap A (ExteriorAlgebra A (KaehlerDifferential K A)) a ∈
      (LinearMap.range (ExteriorAlgebra.ι A)) ^ 0
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨a, rfl⟩⟩

lemma deRham0OfVal_injective {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    Function.Injective (deRham0OfVal (K := K) (A := A)) := fun a b hab =>
  (ExteriorAlgebra.algebraMap_inj (R := A) (M := KaehlerDifferential K A) a b).mp (congrArg Subtype.val hab)

lemma deRham0_surj {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (x : HodgeComputer.CechDeRham.deRhamModule K A 0) : ∃ a : A, deRham0OfVal a = x := by
  have hx : x.1 ∈ (LinearMap.range (ExteriorAlgebra.ι A)) ^ 0 := x.2
  rw [pow_zero, Submodule.mem_one] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, Subtype.ext ha⟩

/-- Canonical 1-form `ω ↦ ι ω ∈ Ω¹_{A/K}`. -/
noncomputable def deRham1OfKaehler {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (ω : KaehlerDifferential K A) : HodgeComputer.CechDeRham.deRhamModule K A 1 :=
  ⟨ExteriorAlgebra.ι A ω, by simp⟩

lemma deRham1OfKaehler_injective {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    Function.Injective (deRham1OfKaehler (K := K) (A := A)) := fun ω₁ ω₂ h =>
  (ExteriorAlgebra.ι_inj A ω₁ ω₂).mp (congrArg Subtype.val h)

lemma deRham1_surj {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (x : HodgeComputer.CechDeRham.deRhamModule K A 1) : ∃ ω : KaehlerDifferential K A, deRham1OfKaehler ω = x := by
  have hx : x.1 ∈ (LinearMap.range (ExteriorAlgebra.ι A)) ^ 1 := x.2
  rw [pow_one, LinearMap.mem_range] at hx
  obtain ⟨ω, hω⟩ := hx
  exact ⟨ω, Subtype.ext hω⟩

lemma deRhamDiff_zero_deRham0OfVal {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (a : A) :
    HodgeComputer.CechDeRham.deRhamDiff K A 0 (deRham0OfVal a) = deRham1OfKaehler (KaehlerDifferential.D K A a) :=
  Subtype.ext (HodgeComputer.CechDeRham.deRhamTotalDiff_algebraMap K A a)

lemma deRhamMap_zero_deRham0OfVal {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) :
    HodgeComputer.CechDeRham.deRhamMap f 0 (deRham0OfVal a) = deRham0OfVal (f a) :=
  Subtype.ext (by rw [HodgeComputer.CechDeRham.deRhamMap_coe]; exact HodgeComputer.CechDeRham.deRhamAlgMap_algebraMap f a)

lemma deRhamMap_one_deRham1OfKaehler {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (ω : KaehlerDifferential K A) :
    HodgeComputer.CechDeRham.deRhamMap f 1 (deRham1OfKaehler ω) = deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap f ω) :=
  Subtype.ext (by simp [HodgeComputer.CechDeRham.deRhamMap_coe, deRham1OfKaehler, HodgeComputer.CechDeRham.deRhamAlgMap_ι])

/-- `K`-algebra hom `O0AwayT →ₐ[K] LGamma`. -/
noncomputable def o0AwayTToLGammaAlg : O0AwayT →ₐ[K] LGamma where
  __ := o0AwayTToLGamma
  commutes' c := by
    change o0AwayTToLGamma (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)) = algebraMap K LGamma c
    rw [o0AwayTToLGamma, IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply K O0Ring LGamma]

/-- `K`-algebra hom `OInfAwayT →ₐ[K] LGammaInf`. -/
noncomputable def oInfAwayTToLGammaInfAlg : OInfAwayT →ₐ[K] LGammaInf where
  __ := oInfAwayTToLGammaInf
  commutes' c := by
    change oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c)) =
      algebraMap K LGammaInf c
    rw [oInfAwayTToLGammaInf, IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]

lemma o0AwayTToLGammaAlg_comp_overlap_symm (a : OInfRing) :
    o0AwayTToLGammaAlg (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT a)) =
      lGammaAlgEquivInf.symm (algebraMap OInfRing LGammaInf a) := by
  apply lGammaAlgEquivInf.injective
  rw [lGammaAlgEquivInf.apply_symm_apply]
  change lGammaEquivInf (o0AwayTToLGamma (overlapEquiv.symm (algebraMap OInfRing OInfAwayT a))) = _
  rw [← oInfAwayTToLGammaInf_overlapHom]
  have heq : overlapHom (overlapEquiv.symm (algebraMap OInfRing OInfAwayT a)) =
      algebraMap OInfRing OInfAwayT a := overlapEquiv.apply_symm_apply _
  rw [heq]
  exact IsLocalization.Away.lift_eq tOInf _ a

lemma o0AwayT_kaehler_map_injective :
    Function.Injective (HodgeComputer.CechDeRham.kaehlerMap o0AwayTToLGammaAlg) := by
  intro ω₁ ω₂ h
  suffices h0 : ∀ ω : KaehlerDifferential K O0AwayT,
      HodgeComputer.CechDeRham.kaehlerMap o0AwayTToLGammaAlg ω = 0 → ω = 0 by
    exact sub_eq_zero.mp (h0 (ω₁ - ω₂) (by rw [map_sub, h, sub_self]))
  intro ω hω
  have hloc : IsLocalizedModule (Submonoid.powers tO0)
      ((KaehlerDifferential.map K K O0Ring O0AwayT).restrictScalars O0Ring) :=
    isLocalizedModule_kaehler (K := K) (A := O0Ring) (B := O0AwayT) (Submonoid.powers tO0)
  obtain ⟨⟨u, ⟨_, k, rfl⟩⟩, hu⟩ := IsLocalizedModule.surj (Submonoid.powers tO0)
    ((KaehlerDifferential.map K K O0Ring O0AwayT).restrictScalars O0Ring) ω
  have htu : (algebraMap O0Ring O0AwayT tO0) ^ k • ω = KaehlerDifferential.map K K O0Ring O0AwayT u := by
    rw [← map_pow, algebraMap_smul O0AwayT (tO0 ^ k) ω]
    exact hu
  have hmapL : KaehlerDifferential.map K K O0Ring LGamma u = 0 := by
    have hcomp : o0AwayTToLGammaAlg.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
        IsScalarTower.toAlgHom K O0Ring LGamma :=
      AlgHom.ext fun a => by
        change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a
        exact IsLocalization.Away.lift_eq tO0 _ a
    have h1 := congrArg (HodgeComputer.CechDeRham.kaehlerMap o0AwayTToLGammaAlg) htu
    rw [HodgeComputer.CechDeRham.kaehlerMap_smul, hω, smul_zero, ← kaehlerMap_toAlgHom_eq, ← LinearMap.comp_apply,
      ← HodgeComputer.CechDeRham.kaehlerMap_comp, hcomp, kaehlerMap_toAlgHom_eq] at h1
    exact h1.symm
  have hu0 : u = 0 := o0_kaehler_map_injective (by rw [hmapL, map_zero])
  rw [hu0, map_zero] at htu
  have hunit : IsUnit ((algebraMap O0Ring O0AwayT tO0) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit (S := O0AwayT) tO0).pow k
  calc ω = (hunit.unit⁻¹.1 * (algebraMap O0Ring O0AwayT tO0) ^ k) • ω := by
        rw [hunit.val_inv_mul, one_smul]
    _ = hunit.unit⁻¹.1 • ((algebraMap O0Ring O0AwayT tO0) ^ k • ω) := mul_smul _ _ _
    _ = 0 := by rw [htu, smul_zero]

/-- Section equivalence `Sec (curveU1.ι ≫ sC) ⊤ ≃ₐ[K] R1`. -/
noncomputable def secEquivCurveU1Top :
    HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (⊤ : curveU1.toScheme.Opens) ≃ₐ[K] R1 := by
  have hImg : curveU1.ι ''ᵁ (⊤ : curveU1.toScheme.Opens) = curveU1 := by
    apply Opens.ext; ext y; simp [Scheme.Opens.opensRange_ι]
  let eIso : Γ(curveU1.toScheme, ⊤) ≅ Γ(curveC, curveU1) :=
    (curveU1.ι.appIso ⊤).symm ≪≫ curveC.presheaf.mapIso (eqToIso hImg.symm).op
  let eTopOpen : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (⊤ : curveU1.toScheme.Opens) ≃ₐ[K] HodgeComputer.CechDeRham.Sec sC curveU1 :=
    { toRingEquiv := eIso.commRingCatIsoToRingEquiv
      commutes' := fun c => by
        have he1 : (⊤ : curveU1.toScheme.Opens) ≤ (curveU1.ι ≫ sC) ⁻¹ᵁ ⊤ := fun _ _ => trivial
        have he2 : curveU1 ≤ sC ⁻¹ᵁ ⊤ := fun _ _ => trivial
        have hcomp : (curveU1.ι ≫ sC).appLE ⊤ ⊤ he1 ≫ (curveU1.ι.appIso ⊤).inv ≫
            curveC.presheaf.map (eqToHom hImg.symm).op = sC.appLE ⊤ curveU1 he2 := by
          rw [Subsingleton.elim (eqToHom hImg.symm) (homOfLE hImg.symm.le),
            Scheme.Hom.comp_appLE_assoc]
          have he1' : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ (sC ⁻¹ᵁ ⊤) := fun _ _ => trivial
          change sC.app ⊤ ≫ curveU1.ι.appLE (sC ⁻¹ᵁ ⊤) ⊤ he1' ≫
            (curveU1.ι.appIso ⊤).inv ≫ curveC.presheaf.map (homOfLE hImg.symm.le).op =
            sC.appLE ⊤ curveU1 he2
          rw [Scheme.Hom.appLE_appIso_inv_assoc, Scheme.Hom.app_eq_appLE,
            Scheme.Hom.appLE_map_assoc, Scheme.Hom.appLE_map]
        have happ := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hcomp
        exact happ }
  exact eTopOpen.trans secEquivCurveU1Open

lemma secEquivCurveU1Top_pullback
    (hle : (⊤ : curveU1.toScheme.Opens) ≤ curveU1.ι ⁻¹ᵁ curveOpen false)
    (x : HodgeComputer.CechDeRham.Sec sC (curveOpen false)) :
    secEquivCurveU1Top (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hle x) =
      algebraMap O0Ring R1 (secEquivCurve0 x) := by
  have hImg : curveU1.ι ''ᵁ (⊤ : curveU1.toScheme.Opens) = curveU1 := by
    apply Opens.ext; ext y; simp [Scheme.Opens.opensRange_ι]
  rw [← secEquivCurveU1Open_res]
  unfold secEquivCurveU1Top
  dsimp only [AlgEquiv.trans_apply]
  refine congrArg secEquivCurveU1Open ?_
  have hcomp : curveU1.ι.appLE (curveOpen false) ⊤ hle ≫ (curveU1.ι.appIso ⊤).inv ≫
      curveC.presheaf.map (eqToHom hImg.symm).op =
      curveC.presheaf.map (homOfLE curveU1_le_curveOpen_false).op := by
    rw [Subsingleton.elim (eqToHom hImg.symm) (homOfLE hImg.symm.le),
      Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp, ← op_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) hcomp

lemma curveC_inter_eq_0 (α : Fin 1 → Fin 2) (h : α 0 = 0) :
    covCurveC.inter α = curveOpen false := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen false
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 0) covCurveC.open_ α x]
  exact ⟨fun hx => by simpa [covCurveC, h] using hx 0,
    fun hx m => by fin_cases m; simpa [covCurveC, h] using hx⟩

lemma curveC_inter_eq_1 (α : Fin 1 → Fin 2) (h : α 0 = 1) :
    covCurveC.inter α = curveOpen true := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen true
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 0) covCurveC.open_ α x]
  exact ⟨fun hx => by simpa [covCurveC, h] using hx 0,
    fun hx m => by fin_cases m; simpa [covCurveC, h] using hx⟩

lemma curveC_inter_eq_01 (α : Fin 2 → Fin 2) (h0 : α 0 = 0) (h1 : α 1 = 1) :
    covCurveC.inter α = curveOpen false ⊓ curveOpen true := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 1) covCurveC.open_ α x, Opens.mem_inf]
  exact ⟨fun hx => ⟨by simpa [covCurveC, h0] using hx 0, by simpa [covCurveC, h1] using hx 1⟩,
    fun ⟨hx0, hx1⟩ m => by fin_cases m <;> simp [covCurveC, h0, h1, hx0, hx1]⟩

lemma curveC_inter_eq_10 (α : Fin 2 → Fin 2) (h0 : α 0 = 1) (h1 : α 1 = 0) :
    covCurveC.inter α = curveOpen false ⊓ curveOpen true := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen false ⊓ curveOpen true
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 1) covCurveC.open_ α x, Opens.mem_inf]
  exact ⟨fun hx => ⟨by simpa [covCurveC, h1] using hx 1, by simpa [covCurveC, h0] using hx 0⟩,
    fun ⟨hx0, hx1⟩ m => by fin_cases m <;> simp [covCurveC, h0, h1, hx0, hx1]⟩

lemma curveC_inter_eq_00 (α : Fin 2 → Fin 2) (h0 : α 0 = 0) (h1 : α 1 = 0) :
    covCurveC.inter α = curveOpen false := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen false
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 1) covCurveC.open_ α x]
  exact ⟨fun hx => by simpa [covCurveC, h0] using hx 0,
    fun hx m => by fin_cases m <;> simp [covCurveC, h0, h1, hx]⟩

lemma curveC_inter_eq_11 (α : Fin 2 → Fin 2) (h0 : α 0 = 1) (h1 : α 1 = 1) :
    covCurveC.inter α = curveOpen true := by
  apply Opens.ext; ext x
  change x ∈ HodgeComputer.CechDeRham.opensInter covCurveC.open_ α ↔ x ∈ curveOpen true
  rw [HodgeComputer.CechDeRham.mem_opensInter (q := 1) covCurveC.open_ α x]
  exact ⟨fun hx => by simpa [covCurveC, h0] using hx 0,
    fun hx m => by fin_cases m <;> simp [covCurveC, h0, h1, hx]⟩

noncomputable def secEqAlgEquiv {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U = V) : HodgeComputer.CechDeRham.Sec sX U ≃ₐ[K] HodgeComputer.CechDeRham.Sec sX V :=
  h ▸ AlgEquiv.refl

lemma deRhamMap_comp_apply {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) (x : HodgeComputer.CechDeRham.deRhamModule K A p) :
    HodgeComputer.CechDeRham.deRhamMap g p (HodgeComputer.CechDeRham.deRhamMap f p x) = HodgeComputer.CechDeRham.deRhamMap (g.comp f) p x := by
  rw [HodgeComputer.CechDeRham.deRhamMap_comp, LinearMap.comp_apply]

lemma deRhamMap_id_apply {A : Type} [CommRing A] [Algebra K A] (p : ℕ)
    (x : HodgeComputer.CechDeRham.deRhamModule K A p) :
    HodgeComputer.CechDeRham.deRhamMap (AlgHom.id K A) p x = x := by
  rw [HodgeComputer.CechDeRham.deRhamMap_id, LinearMap.id_apply]

lemma deRhamMap_injective_of_algEquiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    Function.Injective (HodgeComputer.CechDeRham.deRhamMap e.toAlgHom p) := by
  intro x y h
  have h1 := congrArg (HodgeComputer.CechDeRham.deRhamMap e.symm.toAlgHom p) h
  rw [deRhamMap_comp_apply, deRhamMap_comp_apply] at h1
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A :=
    AlgHom.ext fun a => e.symm_apply_apply a
  simpa only [hid, deRhamMap_id_apply] using h1

lemma deRhamSecRes_face_congr {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (cov : HodgeComputer.CechDeRham.FinAffineCover X) {q p : ℕ}
    (F : (α : Fin (q + 1) → Fin cov.m) → HodgeComputer.CechDeRham.deRhamSec sX (HodgeComputer.CechDeRham.opensInter cov.open_ α) p)
    {U : X.Opens} {γ₁ γ₂ : Fin (q + 1) → Fin cov.m} (hγ : γ₁ = γ₂)
    (h₁ : U ≤ HodgeComputer.CechDeRham.opensInter cov.open_ γ₁) (h₂ : U ≤ HodgeComputer.CechDeRham.opensInter cov.open_ γ₂) :
    HodgeComputer.CechDeRham.deRhamSecRes sX h₁ p (F γ₁) = HodgeComputer.CechDeRham.deRhamSecRes sX h₂ p (F γ₂) := by
  subst hγ; rfl

noncomputable def curveC_global_oneForm_cochain
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totObj 1 := fun p q _ =>
  match p, q with
  | 1, 0 => fun (α : Fin 1 → Fin covCurveC.m) =>
      if h0 : (α 0).1 = 0 then
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 α (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) 1
          (deRham1OfKaehler ω₀)
      else
        have h1 : (α 0 : Fin 2) = (1 : Fin 2) := by
          have hlt : (α 0).1 < 2 := (α 0).isLt
          apply Fin.ext; change (α 0).1 = 1; omega
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 α h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) 1
          (deRham1OfKaehler ωInf)
  | _, _ => 0

/-- Bundled closedness of `curveC_global_oneForm_cochain` and injectivity of `H¹_dR(C) → H¹_dR(U₁)`. -/
structure CurveCDeRhamBundle : Prop where
  curveC_global_oneForm_cochain_closed :
    ∀ (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing),
      KaehlerDifferential.map K K O0Ring LGamma ω₀ =
        HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom
          (KaehlerDifferential.map K K OInfRing LGammaInf ωInf) →
      (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1
        (curveC_global_oneForm_cochain ω₀ ωInf) = 0

end CurveCDeRhamDefs

end FptGlobalOneForm


