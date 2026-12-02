-- Prove2me | Definitions.hex_8a.hex_df.Def_HodgeComputerFPT_Cyclic_Global
-- name    : HodgeComputerFPT_Cyclic_Global
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:47.112067+00:00
-- url     : https://prove2.me/theorems/8adfc5ad-bb5a-5781-b66d-5b56ea952261
-- title:
--   HodgeComputer definitions: Cyclic Global
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_Global` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_b0.hex_e3.Def_HodgeComputerFPT_Cyclic_Threefold
import Theorems.hex_4b.hex_72.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_threefold_core

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

lemma sigmaP3_comp_sP3 (R : Type u) [CommRing R] : sigmaP3 R ≫ sP3 R = sP3 R :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.sigmaP3_comp_sP3 R

section ThreefoldGlobalDefs

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

lemma iSup_tkOpen4_eq_top : ⨆ i : Fin 4, tkOpen4 K H hH i = ⊤ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.iSup_tkOpen4_eq_top K H hH

/-- Standard 4-open affine cover `{D_+(ofBase x_i)}` of `CyclicThreefold K H hH`. -/
def tkStdCover : FinAffineCover (CyclicThreefold K H hH) where
  m := 4
  open_ := tkOpen4 K H hH
  isAffine := isAffineOpen_tkOpen4 K H hH
  covers := iSup_tkOpen4_eq_top K H hH

/-- Scheme `OpenCover` of `CyclicThreefold K H hH` by the 4 `Proj.awayι` charts. -/
abbrev tkOpen4Cover : (CyclicThreefold K H hH).OpenCover :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  { I₀ := Fin 4
    X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i))))
    f := fun i => Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
      (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun _ => by change IsOpenImmersion (Proj.awayι (cyclicGrading K H) _ _ _); infer_instance⟩
      have hx : x ∈ ⨆ i : Fin 4, tkOpen4 K H hH i := by rw [iSup_tkOpen4_eq_top K H hH]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      have hrange : (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one).opensRange =
          tkOpen4 K H hH i :=
        Proj.opensRange_awayι (cyclicGrading K H) _ _ _
      rw [← hrange] at hi
      exact ⟨i, hi⟩ }

/-- Degree-3 branched covering morphism `π : CyclicThreefold K H hH ⟶ ℙ³_K`. -/
def piTK : CyclicThreefold K H hH ⟶ P3 K :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (tkOpen4Cover K H hH).glueMorphisms
    (fun (i : Fin 4) =>
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one)
    (fun (i j : Fin 4) => HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.piTK_glue_compat K H hH i j)

lemma awayι_comp_piTK (i : Fin 4) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one ≫ piTK K H hH =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one :=
  (tkOpen4Cover K H hH).ι_glueMorphisms _ _ i

lemma omegaTK_pow_three (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ =
      𝟙 (CyclicThreefold K H hH) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.omegaTK_pow_three K H hH ζ hζ

lemma sigmaTK_sq (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sigmaTK K H hH hσH = 𝟙 (CyclicThreefold K H hH) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.sigmaTK_sq K H hH hσH

lemma omegaTK_comm_sigmaTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H) :
    omegaTK K H hH ζ hζ ≫ sigmaTK K H hH hσH = sigmaTK K H hH hσH ≫ omegaTK K H hH ζ hζ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.omegaTK_comm_sigmaTK K H hH ζ hζ hσH

lemma uInAway_cube (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (uInAway K H hH i G hG) ^ 3 =
      -(projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
        (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) (hInAway K H hH i G hG)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.uInAway_cube K H hH i G hG

/-- Forward `K`-algebra map `CubicExt (hInAway i G) →ₐ[K] ProjSecAway (tkZeroEquiv K H) (ofBase (x_i · G))`. -/
def tkAwayXiGMap (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG) →ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let π := projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
    (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G)
  let u := uInAway K H hH i G hG
  { toFun := fun x => π x.p0 + π x.p1 * u + π x.p2 * u ^ 2
    map_one' := by simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
    map_mul' := fun x y => by
      have hu3 : u ^ 3 = -(π (hInAway K H hH i G hG)) := uInAway_cube K H hH i G hG
      have hu4 : u ^ 4 = -(π (hInAway K H hH i G hG)) * u := by
        calc u ^ 4 = u ^ 3 * u := by ring
          _ = -(π (hInAway K H hH i G hG)) * u := by rw [hu3]
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul]
      symm
      calc (π x.p0 + π x.p1 * u + π x.p2 * u ^ 2) * (π y.p0 + π y.p1 * u + π y.p2 * u ^ 2)
          = (π x.p0 * π y.p0 + (π x.p1 * π y.p2 + π x.p2 * π y.p1) * u ^ 3) +
            (π x.p0 * π y.p1 + π x.p1 * π y.p0) * u + π x.p2 * π y.p2 * u ^ 4 +
            (π x.p0 * π y.p2 + π x.p1 * π y.p1 + π x.p2 * π y.p0) * u ^ 2 := by ring
        _ = (π x.p0 * π y.p0 - π (hInAway K H hH i G hG) * (π x.p1 * π y.p2 + π x.p2 * π y.p1)) +
            (π x.p0 * π y.p1 + π x.p1 * π y.p0 - π (hInAway K H hH i G hG) * (π x.p2 * π y.p2)) * u +
            (π x.p0 * π y.p2 + π x.p1 * π y.p1 + π x.p2 * π y.p0) * u ^ 2 := by
            rw [hu3, hu4]; ring
    map_zero' := by simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
    map_add' := fun x y => by
      simp only [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add]; ring
    commutes' := fun c => by
      change π (algebraMap K _ c) + π 0 * u + π 0 * u ^ 2 = algebraMap K _ c
      simp [AlgHom.commutes] }

end ThreefoldGlobalDefs

section SmoothGlobalDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

lemma pderiv_isHomog_five (hH : H.IsHomogeneous 6) (j : Fin 4) :
    (MvPolynomial.pderiv j H).IsHomogeneous 5 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.pderiv_isHomog_five hH j

lemma euler_identity_poly {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k P = (d : K) • P :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.euler_identity_poly P hP

lemma w16Factor_mem (hH : H.IsHomogeneous 6) (p : Fin 4 × Fin 4) :
    w16Factor H p ∈ P3Grad K (w16FactorDeg p) := by
  unfold w16Factor w16FactorDeg; split_ifs <;> [exact hH; exact pderiv_isHomog_five hH p.2]

lemma w16Poly_mem (hH : H.IsHomogeneous 6) (a : Fin 16) :
    w16Poly H a ∈ P3Grad K (w16PolyDeg a) :=
  SetLike.mul_mem_graded (mem_P3Grad_X K (w16Pair a).1) (w16Factor_mem hH (w16Pair a))

lemma smoothCover16_covers (hS : SmoothSextic K H) :
    (⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a)) = ⊤ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, u}.smoothCover16_covers hS

/-- The 16-open smooth/étale affine cover `W_{i,j}` of `ℙ³_K` associated to a smooth sextic `H`. -/
abbrev smoothCover16 (hS : SmoothSextic K H) : FinAffineCover (P3 K) :=
  { m := 16
    open_ := fun a => Proj.basicOpen (P3Grad K) (w16Poly H a)
    isAffine := fun a => Proj.isAffineOpen_basicOpen (P3Grad K) (w16Poly H a)
      (w16Poly_mem hS.isHomog a) (w16PolyDeg_pos a)
    covers := smoothCover16_covers hS }

/-- The open affine subscheme `π⁻¹ U_H = D_+(ofBase H) ⊂ CyclicThreefold K H hH`. -/
def openTH (hH : H.IsHomogeneous 6) : (CyclicThreefold K H hH).Opens :=
  piTK K H hH ⁻¹ᵁ p3OpenH K H

/-- Structure morphism `sTH : (openTH hH).toScheme ⟶ Spec K`. -/
def sTH (hH : H.IsHomogeneous 6) : (openTH hH).toScheme ⟶ Spec (CommRingCat.of K) :=
  (openTH hH).ι ≫ sT K H hH

/-- Named `Nonempty` cover witness for `CyclicThreefold`. -/
theorem tkHasFinAffineCover (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6) :
    Nonempty (FinAffineCover (CyclicThreefold K H hH)) :=
  ⟨tkStdCover K H hH⟩

section Order3GlobalDefs

variable {C D : KComplex.{u, v} K}

lemma reynoldsProj_mem_eigen (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) (x : C.obj n) :
    (reynoldsProj ω μ).f n x ∈ eigenSubmodule C ω μ n :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core.{u, v}.reynoldsProj_mem_eigen ω hω3 μ hμ3 n x

/-- Chain map `C → eigenComplex C ω μ` given by `reynoldsProj ω μ`. -/
def reynoldsToEigen (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) : KChainMap C (eigenComplex C ω μ) where
  f n :=
    { toFun := fun x => ⟨(reynoldsProj ω μ).f n x, reynoldsProj_mem_eigen ω hω3 μ hμ3 n x⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm n := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ((reynoldsProj ω μ).comm n) x)

lemma reynoldsToEigen_comp_incl (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) :
    (reynoldsToEigen ω hω3 μ hμ3).comp (eigenIncl C ω μ) = KChainMap.id (eigenComplex C ω μ) := by
  apply KChainMap.ext; intro n; apply LinearMap.ext; rintro ⟨x, hx⟩
  apply Subtype.ext
  have hx1 : ω.f n x = μ • x := (mem_eigenSubmodule_iff C ω μ n x).mp hx
  have hx2 : ω.f n (ω.f n x) = μ ^ 2 • x := by rw [hx1, map_smul, hx1, smul_smul, sq]
  change (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) = x
  rw [hx2, hx1, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring, show μ * μ ^ 2 = μ ^ 3 by ring,
      hμ3, one_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hsum : x + x + x = (3 : K) • x := by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-- For an order-3 chain endomorphism `ω` (`ω³ = id`) and `μ³ = 1`, `H^n(C[μ]) ≃ₗ[K] ker(ω^* - μ)`! -/
def eigenComplex_H_equiv_ker (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) :
    (eigenComplex C ω μ).H n ≃ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) := by
  let fwd : (eigenComplex C ω μ).H n →ₗ[K] LinearMap.ker (ω.mapH n - μ • LinearMap.id) :=
    { toFun := fun z =>
        ⟨(eigenIncl C ω μ).mapH n z, by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
          obtain ⟨⟨⟨x, hx⟩, hdx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          have hx1 : ω.f n x = μ • x := (mem_eigenSubmodule_iff C ω μ n x).mp hx
          have hcyc_x : x ∈ C.cycles n := by
            rw [KComplex.cycles, LinearMap.mem_ker]
            exact congrArg Subtype.val hdx
          have hcyc : ω.f n x ∈ C.cycles n := by
            rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
                LinearMap.comp_apply, LinearMap.mem_ker.mp hcyc_x, map_zero]
          change Submodule.Quotient.mk (⟨ω.f n x, hcyc⟩ : C.cycles n) =
            μ • Submodule.Quotient.mk (⟨x, hcyc_x⟩ : C.cycles n)
          rw [← Submodule.Quotient.mk_smul]
          exact congrArg (Submodule.Quotient.mk (p := C.boundariesInCycles n)) (Subtype.ext hx1)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let bwd : LinearMap.ker (ω.mapH n - μ • LinearMap.id) →ₗ[K] (eigenComplex C ω μ).H n :=
    (reynoldsToEigen ω hω3 μ hμ3).mapH n ∘ₗ Submodule.subtype _
  have hleft : ∀ z, bwd (fwd z) = z := fun z => by
    change ((reynoldsToEigen ω hω3 μ hμ3).mapH n ∘ₗ (eigenIncl C ω μ).mapH n) z = z
    rw [← KChainMap.mapH_comp, reynoldsToEigen_comp_incl ω hω3 μ hμ3, KChainMap.mapH_id, LinearMap.id_apply]
  have hright : ∀ y, fwd (bwd y) = y := fun ⟨y, hy⟩ => by
    apply Subtype.ext
    have hy1 : ω.mapH n y = μ • y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have hy2 : ω.mapH n (ω.mapH n y) = μ ^ 2 • y := by rw [hy1, map_smul, hy1, smul_smul, sq]
    change (eigenIncl C ω μ).mapH n ((reynoldsToEigen ω hω3 μ hμ3).mapH n y) = y
    rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp]
    have hcomp : (eigenIncl C ω μ).comp (reynoldsToEigen ω hω3 μ hμ3) = reynoldsProj ω μ := rfl
    rw [hcomp]
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hrey : (reynoldsProj ω μ).mapH n (Submodule.Quotient.mk ⟨x, hx⟩) =
        (3 : K)⁻¹ • (Submodule.Quotient.mk ⟨x, hx⟩ +
          μ ^ 2 • ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩) +
          μ • ω.mapH n (ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩))) := by
      have h1 : ω.f n x ∈ C.cycles n := by
        rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
            LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
      have h2 : ω.f n (ω.f n x) ∈ C.cycles n := by
        rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
            LinearMap.comp_apply, LinearMap.mem_ker.mp h1, map_zero]
      have hsum_cyc : (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) ∈ C.cycles n :=
        Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hx (Submodule.smul_mem _ _ h1))
          (Submodule.smul_mem _ _ h2))
      have hm1 : ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩) = Submodule.Quotient.mk ⟨ω.f n x, h1⟩ := rfl
      have hm2 : ω.mapH n (ω.mapH n (Submodule.Quotient.mk ⟨x, hx⟩)) =
          Submodule.Quotient.mk ⟨ω.f n (ω.f n x), h2⟩ := rfl
      change Submodule.Quotient.mk (⟨(3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)), hsum_cyc⟩ :
          C.cycles n) = _
      rw [hm2, hm1, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
      rfl
    rw [hrey, hy2, hy1, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring,
        show μ * μ ^ 2 = μ ^ 3 by ring, hμ3, one_smul]
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hsum : ∀ v : C.H n, v + v + v = (3 : K) • v := fun v => by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

end Order3GlobalDefs

end SmoothGlobalDefs

/-- Bundled `piTK` / `omegaTK` / `sigmaTK` scheme-morphism and `smoothCover16` theorems. -/
structure CyclicPiSchemeProp : Prop where
  piTK_comp_sP3 : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6), piTK K H hH ≫ sP3 K = sT K H hH
  omegaTK_comp_piTK : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    omegaTK K H hH ζ hζ ≫ piTK K H hH = piTK K H hH
  omegaTK_comp_sT : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    omegaTK K H hH ζ hζ ≫ sT K H hH = sT K H hH
  sigmaTK_comp_piTK : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (hσH : sigmaP3Poly K H = H),
    sigmaTK K H hH hσH ≫ piTK K H hH = piTK K H hH ≫ sigmaP3 K
  sigmaTK_comp_sT : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (hσH : sigmaP3Poly K H = H),
    sigmaTK K H hH hσH ≫ sT K H hH = sT K H hH
  piTK_preimage_basicOpen : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) {d : ℕ} (_hd : 0 < d) (F : MvPolynomial (Fin 4) K) (_hF : F ∈ P3Grad K d),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F)
  isAffineOpen_piTK_preimage_basicOpen : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) {d : ℕ} (_hd : 0 < d) (F : MvPolynomial (Fin 4) K) (_hF : F ∈ P3Grad K d),
    IsAffineOpen (piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F)
  projBasicOpenSecEquiv_piTK : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) {d : ℕ} (hd : 0 < d) (F : MvPolynomial (Fin 4) K) (hF : F ∈ P3Grad K d)
    (hpi : piTK K H hH ≫ sP3 K = sT K H hH)
    (hpre : letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
      piTK K H hH ⁻¹ᵁ Proj.basicOpen (P3Grad K) F =
        Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H F))
    (z : ProjSecAway (p3ZeroEquiv K) F),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    secPullback hpi (le_of_eq hpre.symm)
        (projBasicOpenSecEquiv (p3ZeroEquiv K) hF hd z) =
      projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hF) hd
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
          (ofBaseGraded_zeroEquiv K H) F z)
  smoothCover16T_isAffine : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (a : Fin 16),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    IsAffineOpen (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)))
  smoothCover16T_covers : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (⨆ a : Fin 16, Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) = ⊤
  smoothCover16TH_isAffine : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (a : Fin 16),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    IsAffineOpen ((openTH hS.isHomog).ι ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a)))
  smoothCover16TH_covers : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (⨆ a : Fin 16, (openTH hS.isHomog).ι ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H a))) = ⊤
  w16InterTail_mem : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (_hH : H.IsHomogeneous 6) {q : ℕ} (α : Fin (q + 1) → Fin 16),
    w16InterTail H α ∈ P3Grad K (w16InterTailDeg α)
  smoothCover16_inter_eq : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16),
    (smoothCover16 hS).inter α =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α)
  smoothCover16T_inter_eq : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
    (⨅ k : Fin (q + 1), Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (w16Poly H (α k)))) =
      Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))

/-- Bundled Universal `CubicExt` Chart Isomorphism & Localization theorems (Part 5d). -/
structure CyclicUnivChartProp : Prop where
  tkAwayXiGMap_bijective : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e),
    Function.Bijective (tkAwayXiGMap K H hH i G hG)
  tkAwayXiGMap_ofBase : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGMap K H hH i G hG (CubicExt.ofBase (K := K) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a
  tkAwayXiGMap_deckAut : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
        (tkAwayXiGMap K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ)
        (ofBaseGraded K H (MvPolynomial.X i * G))
        (tkAwayXiGMap K H hH i G hG x)
  tkAwayXiGMap_awayMap_H : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (tkAwayXiGMap K H hH i G hG x) =
      tkAwayXiGMap K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH))
        (CubicExt.cast
          (CubicExt.map (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH)
            (mul_assoc (MvPolynomial.X i) G H).symm) x)
          (by
            apply HomogeneousLocalization.val_injective
            dsimp only [hInAway]
            rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [OneMemClass.coe_one, one_mul]
            ring))
  isLocalization_away_hInAway : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e),
    letI : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
    IsLocalization.Away (hInAway K H hH i G hG)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H)))

end FptCyclicHomotopy


