-- Prove2me | Definitions.hex_f1.hex_e6.Def_HodgeComputerFPT_PurityThreefold_ChartBases2
-- name    : HodgeComputerFPT_PurityThreefold_ChartBases2
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:49:36.329088+00:00
-- url     : https://prove2.me/theorems/f1e60aba-0643-5704-9ebd-603f0b7354e1
-- title:
--   HodgeComputer definitions: PurityThreefold ChartBases2
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_ChartBases2` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_96.hex_29.Def_HodgeComputerFPT_PurityThreefold_ChartBases

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

namespace CyclicAffine3

section ChartBases

variable {K : Type u} [Field K] [CharZero K] (h : Poly3 K)

private lemma omegaBasisR2_span_alg {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module S M] (a0 a1 a2 b0 b1 b2 c0 c1 c2 p1 p2 u : S) (d0 d1 d2 : M) :
    (a0 • d0 + b0 • d1 + c0 • d2) +
      (p1 • d2 + u • (a1 • d0 + b1 • d1 + c1 • d2)) +
      (p2 • (((2 : S) * u) • d2) + u ^ 2 • (a2 • d0 + b2 • d1 + c2 • d2)) =
    (a0 + a1 * u + a2 * u ^ 2) • d0 +
      (b0 + b1 * u + b2 * u ^ 2) • d1 +
      (c0 + (c1 * u + p1) + (c2 * u ^ 2 + (2 : S) * (p2 * u))) • d2 := by
  simp only [smul_add, add_smul, smul_smul]
  have h1 : u * a1 = a1 * u := mul_comm _ _
  have h2 : u ^ 2 * a2 = a2 * u ^ 2 := mul_comm _ _
  have h3 : u * b1 = b1 * u := mul_comm _ _
  have h4 : u ^ 2 * b2 = b2 * u ^ 2 := mul_comm _ _
  have h5 : u * c1 = c1 * u := mul_comm _ _
  have h6 : u ^ 2 * c2 = c2 * u ^ 2 := mul_comm _ _
  have h7 : p2 * ((2 : S) * u) = (2 : S) * (p2 * u) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  abel

private lemma omegaBasisR2_hq_alg {S : Type u} [CommRing S] {M : Type u} [AddCommGroup M] [Module S M]
    (q0 q1 q2 h0 h1 invh2 u3 : S) (d0 d1 d2 : M) :
    q0 • d0 + q1 • d1 + q2 • ((-(invh2 * h0)) • d0 + (-(invh2 * h1)) • d1 + (-(invh2 * u3)) • d2) =
    (q0 - invh2 * h0 * q2) • d0 + (q1 - invh2 * h1 * q2) • d1 + (-(invh2 * u3 * q2)) • d2 := by
  simp only [smul_add, neg_smul, smul_neg, smul_smul, sub_smul]
  rw [show q2 * (invh2 * h0) = invh2 * h0 * q2 by ring,
      show q2 * (invh2 * h1) = invh2 * h1 * q2 by ring,
      show q2 * (invh2 * u3) = invh2 * u3 * q2 by ring]
  abel

omit [CharZero K] in
private lemma kaehler_D_sq {S : Type u} [CommRing S] [Algebra K S] (x : S) :
    KaehlerDifferential.D K S (x ^ 2) = ((2 : S) * x) • KaehlerDifferential.D K S x := by
  rw [sq, Derivation.leibniz, two_mul, add_smul]

omit [CharZero K] in
private lemma kaehler_D_cube {S : Type u} [CommRing S] [Algebra K S] (x : S) :
    KaehlerDifferential.D K S (x ^ 3) = ((3 : S) * x ^ 2) • KaehlerDifferential.D K S x := by
  rw [show x ^ 3 = x ^ 2 * x by ring, Derivation.leibniz, kaehler_D_sq, smul_smul, ← add_smul]
  congr 1; ring

omit [CharZero K] in
private lemma omegaR2_hh2_unit :
    IsUnit (algebraMap (CyclicAffine3 K h) (Localization.Away (ofBase (h := h) h.derivative))
      (ofBase (poly3PDeriv K 2 h))) := by
  rw [poly3PDeriv_two_eq]
  exact IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) h.derivative)

omit [CharZero K] in
private def omegaR2_invh2 : Localization.Away (ofBase (h := h) h.derivative) :=
  ((omegaR2_hh2_unit h).unit⁻¹ : (Localization.Away (ofBase (h := h) h.derivative))ˣ)

omit [CharZero K] in
private lemma omegaR2_hinvh2 :
    algebraMap (CyclicAffine3 K h) (Localization.Away (ofBase (h := h) h.derivative))
      (ofBase (poly3PDeriv K 2 h)) * omegaR2_invh2 h = 1 :=
  Units.mul_inv (omegaR2_hh2_unit h).unit

omit [CharZero K] in
private lemma omegaR2_hsc {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (c : K) (q : Poly3 K) :
    algebraMap (CyclicAffine3 K h) S (ofBase (c • q)) =
    algebraMap K S c * algebraMap (CyclicAffine3 K h) S (ofBase q) := by
  rw [map_smul, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (IsScalarTower.algebraMap_apply K (CyclicAffine3 K h) S c).symm

omit [CharZero K] in
private def omegaR2_E0_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1) :
    Derivation K (CyclicAffine3 K h) S :=
  let ι := algebraMap (CyclicAffine3 K h) S
  mkDeriv (fun q => ι (ofBase (poly3PDeriv K 0 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 q)))
    (fun p q => by simp only [map_add]; ring)
    (fun c p => by rw [poly3PDeriv_smul, poly3PDeriv_smul, omegaR2_hsc, omegaR2_hsc, Algebra.smul_def]; ring)
    (fun p q => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
    0
    (by
      rw [mul_zero, zero_eq_neg]
      calc ι (ofBase (poly3PDeriv K 0 h)) -
            invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 h))
          = ι (ofBase (poly3PDeriv K 0 h)) *
              (1 - ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by ring
        _ = 0 := by rw [hinvh2, sub_self, mul_zero])

omit [CharZero K] in
private def omegaR2_E1_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1) :
    Derivation K (CyclicAffine3 K h) S :=
  let ι := algebraMap (CyclicAffine3 K h) S
  mkDeriv (fun q => ι (ofBase (poly3PDeriv K 1 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 q)))
    (fun p q => by simp only [map_add]; ring)
    (fun c p => by rw [poly3PDeriv_smul, poly3PDeriv_smul, omegaR2_hsc, omegaR2_hsc, Algebra.smul_def]; ring)
    (fun p q => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
    0
    (by
      rw [mul_zero, zero_eq_neg]
      calc ι (ofBase (poly3PDeriv K 1 h)) -
            invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 h))
          = ι (ofBase (poly3PDeriv K 1 h)) *
              (1 - ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by ring
        _ = 0 := by rw [hinvh2, sub_self, mul_zero])

omit [CharZero K] in
private def omegaR2_Eu_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1) :
    Derivation K (CyclicAffine3 K h) S :=
  let ι := algebraMap (CyclicAffine3 K h) S
  mkDeriv (fun q => -(invh2 * ((3 : S) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 q))))
    (fun p q => by simp only [map_add]; ring)
    (fun c p => by rw [poly3PDeriv_smul, omegaR2_hsc, Algebra.smul_def]; ring)
    (fun p q => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
    1
    (by
      rw [mul_one, neg_neg]
      calc (3 : S) * (ι uGen) ^ 2
          = (3 : S) * (ι uGen) ^ 2 * (ι (ofBase (poly3PDeriv K 2 h)) * invh2) := by
              rw [hinvh2, mul_one]
        _ = invh2 * ((3 : S) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 h)) := by ring)

omit [CharZero K] in
private lemma omegaR2_hDy2_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1) :
    let ι := algebraMap (CyclicAffine3 K h) S
    KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) =
      (-(invh2 * ι (ofBase (poly3PDeriv K 0 h)))) • KaehlerDifferential.D K S (ι (ofBase (poly3Y0 K))) +
      (-(invh2 * ι (ofBase (poly3PDeriv K 1 h)))) • KaehlerDifferential.D K S (ι (ofBase (poly3Y1 K))) +
      (-(invh2 * ((3 : S) * (ι uGen) ^ 2))) • KaehlerDifferential.D K S (ι uGen) := by
  dsimp only
  let ι : CyclicAffine3 K h →+* S := algebraMap (CyclicAffine3 K h) S
  let φ : Poly3 K →ₐ[K] S := (IsScalarTower.toAlgHom K (CyclicAffine3 K h) S).comp ofBase
  let d0 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι (ofBase (poly3Y0 K)))
  let d1 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι (ofBase (poly3Y1 K)))
  let d2 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι uGen)
  have hcube : KaehlerDifferential.D K S ((ι uGen) ^ 3) = -(KaehlerDifferential.D K S (ι (ofBase h))) := by
    rw [← map_pow, uGen_cube, map_neg, map_neg]
  have hpow3 : KaehlerDifferential.D K S ((ι uGen) ^ 3) = ((3 : S) * (ι uGen) ^ 2) • d2 :=
    kaehler_D_cube (ι uGen)
  have hdh : KaehlerDifferential.D K S (ι (ofBase h)) =
      ι (ofBase (poly3PDeriv K 0 h)) • d0 + ι (ofBase (poly3PDeriv K 1 h)) • d1 +
      ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) :=
    kaehlerD_poly3_pderiv φ h
  have hsolve : ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) =
      -(ι (ofBase (poly3PDeriv K 0 h)) • d0 + ι (ofBase (poly3PDeriv K 1 h)) • d1 +
        ((3 : S) * (ι uGen) ^ 2) • d2) := by
    have hsum0 : ι (ofBase (poly3PDeriv K 0 h)) • d0 + ι (ofBase (poly3PDeriv K 1 h)) • d1 +
        ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) +
        ((3 : S) * (ι uGen) ^ 2) • d2 = 0 := by
      rw [← hdh, ← hpow3, hcube, add_neg_cancel]
    exact eq_neg_of_add_eq_zero_left (by rw [← hsum0]; abel)
  calc KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K)))
      = (1 : S) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) := (one_smul _ _).symm
    _ = (invh2 * ι (ofBase (poly3PDeriv K 2 h))) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) := by
        rw [mul_comm, hinvh2]
    _ = invh2 • (ι (ofBase (poly3PDeriv K 2 h)) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K)))) :=
        mul_smul _ _ _
    _ = invh2 • -(ι (ofBase (poly3PDeriv K 0 h)) • d0 + ι (ofBase (poly3PDeriv K 1 h)) • d1 +
          ((3 : S) * (ι uGen) ^ 2) • d2) := by rw [hsolve]
    _ = _ := by
        rw [smul_neg, smul_add, smul_add, neg_add, neg_add, smul_smul, smul_smul, smul_smul,
          ← neg_smul, ← neg_smul, ← neg_smul]

omit [CharZero K] in
private lemma omegaR2_hspan_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1)
    (r : CyclicAffine3 K h) :
    let E0 := omegaR2_E0_gen h invh2 hinvh2
    let E1 := omegaR2_E1_gen h invh2 hinvh2
    let Eu := omegaR2_Eu_gen h invh2 hinvh2
    KaehlerDifferential.D K S (algebraMap (CyclicAffine3 K h) S r) =
      ∑ j : Fin 3, ![E0, E1, Eu] j r •
        KaehlerDifferential.D K S
          (algebraMap (CyclicAffine3 K h) S (![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen] j)) := by
  dsimp only
  let ι : CyclicAffine3 K h →+* S := algebraMap (CyclicAffine3 K h) S
  let φ : Poly3 K →ₐ[K] S := (IsScalarTower.toAlgHom K (CyclicAffine3 K h) S).comp ofBase
  let E0 := omegaR2_E0_gen h invh2 hinvh2
  let E1 := omegaR2_E1_gen h invh2 hinvh2
  let Eu := omegaR2_Eu_gen h invh2 hinvh2
  let d0 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι (ofBase (poly3Y0 K)))
  let d1 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι (ofBase (poly3Y1 K)))
  let d2 : KaehlerDifferential K S := KaehlerDifferential.D K S (ι uGen)
  have hE0_b : ∀ q, E0 (ofBase q) = ι (ofBase (poly3PDeriv K 0 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 0 h)) * ι (ofBase (poly3PDeriv K 2 q)) := fun _ => mkDeriv_ofBase ..
  have hE1_b : ∀ q, E1 (ofBase q) = ι (ofBase (poly3PDeriv K 1 q)) -
      invh2 * ι (ofBase (poly3PDeriv K 1 h)) * ι (ofBase (poly3PDeriv K 2 q)) := fun _ => mkDeriv_ofBase ..
  have hEu_b : ∀ q, Eu (ofBase q) = -(invh2 * ((3 : S) * (ι uGen) ^ 2) * ι (ofBase (poly3PDeriv K 2 q))) :=
    fun _ => mkDeriv_ofBase ..
  have hE0_r : E0 r = E0 (ofBase r.p0) + E0 (ofBase r.p1) * ι uGen + E0 (ofBase r.p2) * (ι uGen) ^ 2 := by
    rw [hE0_b, hE0_b, hE0_b]; dsimp only [E0, omegaR2_E0_gen]; rw [mkDeriv_apply]; ring
  have hE1_r : E1 r = E1 (ofBase r.p0) + E1 (ofBase r.p1) * ι uGen + E1 (ofBase r.p2) * (ι uGen) ^ 2 := by
    rw [hE1_b, hE1_b, hE1_b]; dsimp only [E1, omegaR2_E1_gen]; rw [mkDeriv_apply]; ring
  have hEu_r : Eu r = Eu (ofBase r.p0) + (Eu (ofBase r.p1) * ι uGen + ι (ofBase r.p1)) +
      (Eu (ofBase r.p2) * (ι uGen) ^ 2 + (2 : S) * (ι (ofBase r.p2) * ι uGen)) := by
    rw [hEu_b, hEu_b, hEu_b]; dsimp only [Eu, omegaR2_Eu_gen]; rw [mkDeriv_apply]; ring
  have hq : ∀ q : Poly3 K, KaehlerDifferential.D K S (ι (ofBase q)) =
      E0 (ofBase q) • d0 + E1 (ofBase q) • d1 + Eu (ofBase q) • d2 := fun q => by
    have h0 : KaehlerDifferential.D K S (ι (ofBase q)) =
        ι (ofBase (poly3PDeriv K 0 q)) • d0 + ι (ofBase (poly3PDeriv K 1 q)) • d1 +
        ι (ofBase (poly3PDeriv K 2 q)) • KaehlerDifferential.D K S (ι (ofBase (poly3Y2 K))) :=
      kaehlerD_poly3_pderiv φ q
    rw [h0, omegaR2_hDy2_gen h invh2 hinvh2, hE0_b, hE1_b, hEu_b]
    exact omegaBasisR2_hq_alg _ _ _ _ _ _ _ d0 d1 d2
  rw [Fin.sum_univ_three]
  change KaehlerDifferential.D K S (ι r) = E0 r • d0 + E1 r • d1 + Eu r • d2
  have hr : ι r = ι (ofBase r.p0) + ι (ofBase r.p1) * ι uGen + ι (ofBase r.p2) * (ι uGen) ^ 2 := by
    conv_lhs => rw [r.eq_decomp]
    simp only [map_add, map_mul, map_pow]
  have hL1 : KaehlerDifferential.D K S (ι (ofBase r.p1) * ι uGen) =
      ι (ofBase r.p1) • d2 + ι uGen • KaehlerDifferential.D K S (ι (ofBase r.p1)) :=
    Derivation.leibniz (KaehlerDifferential.D K S) _ _
  have hDu2 : KaehlerDifferential.D K S ((ι uGen) ^ 2) = ((2 : S) * ι uGen) • d2 :=
    kaehler_D_sq (ι uGen)
  rw [hr, map_add, map_add, hL1, Derivation.leibniz, hDu2, hq r.p0, hq r.p1,
    hq r.p2, hE0_r, hE1_r, hEu_r]
  exact omegaBasisR2_span_alg _ _ _ _ _ _ _ _ _ _ _ _ d0 d1 d2

omit [CharZero K] in
private lemma omegaR2_hdual_gen {S : Type u} [CommRing S] [Algebra K S]
    [Algebra (CyclicAffine3 K h) S] [IsScalarTower K (CyclicAffine3 K h) S]
    (invh2 : S) (hinvh2 : algebraMap (CyclicAffine3 K h) S (ofBase (poly3PDeriv K 2 h)) * invh2 = 1)
    (i j : Fin 3) :
    ![omegaR2_E0_gen h invh2 hinvh2, omegaR2_E1_gen h invh2 hinvh2, omegaR2_Eu_gen h invh2 hinvh2] i
      (![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen] j) = if i = j then 1 else 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  have hE0_b : ∀ q, omegaR2_E0_gen h invh2 hinvh2 (ofBase q) = _ := fun _ => mkDeriv_ofBase ..
  have hE1_b : ∀ q, omegaR2_E1_gen h invh2 hinvh2 (ofBase q) = _ := fun _ => mkDeriv_ofBase ..
  have hEu_b : ∀ q, omegaR2_Eu_gen h invh2 hinvh2 (ofBase q) = _ := fun _ => mkDeriv_ofBase ..
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · change omegaR2_E0_gen h invh2 hinvh2 (ofBase (poly3Y0 K)) = 1
    rw [hE0_b, show poly3PDeriv K 0 (poly3Y0 K) = 1 from poly3PDeriv_Y 0 0,
      show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
  · change omegaR2_E0_gen h invh2 hinvh2 (ofBase (poly3Y1 K)) = 0
    rw [hE0_b, show poly3PDeriv K 0 (poly3Y1 K) = 0 from poly3PDeriv_Y 0 1,
      show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
  · change omegaR2_E0_gen h invh2 hinvh2 uGen = 0; exact mkDeriv_uGen ..
  · change omegaR2_E1_gen h invh2 hinvh2 (ofBase (poly3Y0 K)) = 0
    rw [hE1_b, show poly3PDeriv K 1 (poly3Y0 K) = 0 from poly3PDeriv_Y 1 0,
      show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
  · change omegaR2_E1_gen h invh2 hinvh2 (ofBase (poly3Y1 K)) = 1
    rw [hE1_b, show poly3PDeriv K 1 (poly3Y1 K) = 1 from poly3PDeriv_Y 1 1,
      show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
  · change omegaR2_E1_gen h invh2 hinvh2 uGen = 0; exact mkDeriv_uGen ..
  · change omegaR2_Eu_gen h invh2 hinvh2 (ofBase (poly3Y0 K)) = 0
    rw [hEu_b, show poly3PDeriv K 2 (poly3Y0 K) = 0 from poly3PDeriv_Y 2 0]; simp
  · change omegaR2_Eu_gen h invh2 hinvh2 (ofBase (poly3Y1 K)) = 0
    rw [hEu_b, show poly3PDeriv K 2 (poly3Y1 K) = 0 from poly3PDeriv_Y 2 1]; simp
  · change omegaR2_Eu_gen h invh2 hinvh2 uGen = 1; exact mkDeriv_uGen ..

omit [CharZero K] in
/-- On the ramified locus `R_2 = Localization.Away (ofBase h.derivative) (CyclicAffine3 K h)`,
`![dy₀, dy₁, du]` is a free `Ω¹`-basis! -/
def omegaBasisR2 :
    Module.Basis (Fin 3) (Localization.Away (ofBase (h := h) h.derivative))
      (KaehlerDifferential K (Localization.Away (ofBase (h := h) h.derivative))) :=
  have _ : Algebra.FormallyEtale (CyclicAffine3 K h) (Localization.Away (ofBase (h := h) h.derivative)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (ofBase (h := h) h.derivative))
  kaehlerBasisOfDerivations ![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen]
    ![omegaR2_E0_gen h (omegaR2_invh2 h) (omegaR2_hinvh2 h),
      omegaR2_E1_gen h (omegaR2_invh2 h) (omegaR2_hinvh2 h),
      omegaR2_Eu_gen h (omegaR2_invh2 h) (omegaR2_hinvh2 h)]
    (omegaR2_hspan_gen h (omegaR2_invh2 h) (omegaR2_hinvh2 h))
    (omegaR2_hdual_gen h (omegaR2_invh2 h) (omegaR2_hinvh2 h))

omit [CharZero K] in
lemma omegaBasisR2_apply (i : Fin 3) :
    omegaBasisR2 h i = KaehlerDifferential.D K (Localization.Away (ofBase (h := h) h.derivative))
      (algebraMap (CyclicAffine3 K h) _
        (![ofBase (poly3Y0 K), ofBase (poly3Y1 K), uGen] i)) := by
  unfold omegaBasisR2
  exact kaehlerBasisOfDerivations_apply _ _ _ _ i

end ChartBases

end CyclicAffine3

end FptCech


