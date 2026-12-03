-- Prove2me | Definitions.hex_0a.hex_09.Def_HodgeComputerFPT_GysinBindChartAPI
-- name    : HodgeComputerFPT_GysinBindChartAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:42:36.234155+00:00
-- url     : https://prove2.me/theorems/0a09db08-2016-5b70-b748-72d2f96018f9
-- title:
--   HodgeComputer definitions: GysinBindChartAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindChartAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindChart.lean

import Definitions.hex_eb.hex_b3.Def_HodgeComputerFPT_GysinBindChart_ArtCover
import Theorems.hex_d8.hex_a3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_part1
import Theorems.hex_c2.hex_b9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_omega
import Theorems.hex_db.hex_f0.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_kaehler
import Theorems.hex_df.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_scale
import Theorems.hex_e9.hex_8d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_bridge_closed
import Theorems.hex_cc.hex_b5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_bridge_restrict

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

lemma kaehler_D_R1 (a : R1) :
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.kaehler_D_R1 a

lemma derR1Poly_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1Poly P).coeff m = derR1 (P.coeff m) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_coeff P m

lemma derR1Poly_monomial (m : Fin 4 →₀ ℕ) (c : R1) :
    derR1Poly (MvPolynomial.monomial m c) = MvPolynomial.monomial m (derR1 c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_monomial m c

lemma derR1Poly_C (c : R1) :
    derR1Poly (MvPolynomial.C c) = MvPolynomial.C (derR1 c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_C c

lemma derR1Poly_X (j : Fin 4) :
    derR1Poly (MvPolynomial.X j) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_X j

lemma derR1Poly_mul (P Q : MvPolynomial (Fin 4) R1) :
    derR1Poly (P * Q) = P * derR1Poly Q + Q * derR1Poly P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_mul P Q

lemma derR1Poly_pow (P : MvPolynomial (Fin 4) R1) (n : ℕ) :
    derR1Poly (P ^ n) = (n : MvPolynomial (Fin 4) R1) * P ^ (n - 1) * derR1Poly P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_pow P n

lemma derR1Poly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    (derR1Poly P).IsHomogeneous d :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_isHomogeneous hP

lemma derR1Poly_map_K (P : MvPolynomial (Fin 4) K) :
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_map_K P

lemma derR1Poly_h_R1 :
    derR1Poly h_R1 = polyCurveH (fun j => derR1 (zVarsR1 j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_h_R1

lemma derR1Poly_psiPoly_zVarsR1 :
    derR1Poly (psiPoly zVarsR1) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_psiPoly_zVarsR1

lemma z5Rect_castSucc (k j : Fin 4) : z5Rect k j.castSucc = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_castSucc k j

lemma z5Rect_last (k : Fin 4) : z5Rect k 4 = uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_last k

lemma z5Rect_self (k : Fin 4) : z5Rect k k.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_self k

theorem D_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.D_dehom k P

theorem euler_dehom (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1) (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_dehom k P hP

lemma GRect_castSucc (k j : Fin 4) :
    GRect k j.castSucc =
      dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_castSucc k j

lemma GRect_last (k : Fin 4) : GRect k 4 = 3 * (uRect k) ^ 2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_last k

lemma uRect_cube_add_H (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.uRect_cube_add_H k

theorem euler_GRect (k : Fin 4) :
    ∑ s : Fin 5, v5Rect k s * GRect k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_GRect k

theorem sum_GRect_D_z5Rect (k : Fin 4) :
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.sum_GRect_D_z5Rect k

lemma ftRect_one_eq (k : Fin 4) :
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.ftRect_one_eq k

theorem D_fRect (k : Fin 4) (m : Fin 6) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (fRect k m) =
      ftRect k m • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ s : Fin 5, fzRect k m s •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.D_fRect k m

theorem euler_fzRect (k : Fin 4) (m : Fin 6) :
    ∑ s : Fin 5, v5Rect k s * fzRect k m s = (gysinWt m : Sec sU1xTK (rectOpen k)) * fRect k m :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_fzRect k m

theorem fRect_dt_rel (k : Fin 4) :
    ftRect k 2 * fRect k 3 + fRect k 2 * ftRect k 3 +
    ftRect k 0 * fRect k 4 + fRect k 0 * ftRect k 4 +
    ftRect k 1 * fRect k 5 + fRect k 1 * ftRect k 5 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.fRect_dt_rel k

theorem fRect_ds_rel (k : Fin 4) (s : Fin 5) :
    fzRect k 2 s * fRect k 3 + fRect k 2 * fzRect k 3 s +
    fzRect k 0 s * fRect k 4 + fRect k 0 * fzRect k 4 s +
    fzRect k 1 s * fRect k 5 + fRect k 1 * fzRect k 5 s = GRect k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.fRect_ds_rel k s

lemma cPoly_isHomogeneous (k j : Fin 4) : (cPoly k j).IsHomogeneous 60 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.cPoly_isHomogeneous k j

lemma cPoly_sum_eq (k : Fin 4) :
    (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ 65 =
      ∑ j : Fin 4, cPoly k j * MvPolynomial.pderiv j FptSymbols.genericH :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.cPoly_sum_eq k

theorem sum_cRect_mul_GRect (k : Fin 4) :
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.sum_cRect_mul_GRect k

theorem vol4EVal_rect_eq_zero (k : Fin 4) :
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4EVal_rect_eq_zero k

theorem vol4RVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4RVal_rect_eq_zero k r

theorem totDiff_phiFormVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k))
      (phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.totDiff_phiFormVal_rect_eq_zero k r

theorem oneForm_mul_phiFormVal_rect_eq_zero (k : Fin 4) (u : Fin 5 → Sec sU1xTK (rectOpen k)) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (z5Rect k s))) *
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.oneForm_mul_phiFormVal_rect_eq_zero k u r

lemma omegaTK3Rect_val (k : Fin 4) :
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.omegaTK3Rect_val k

theorem GRect_smul_omegaTK3Rect (k : Fin 4) (r : Fin 5) :
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.GRect_smul_omegaTK3Rect k r

theorem three_u_sq_smul_omegaTK3Rect (k : Fin 4) :
    (3 * (uRect k) ^ 2) • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.three_u_sq_smul_omegaTK3Rect k

theorem totDiff_omegaTK3Rect_eq_zero (k : Fin 4) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.totDiff_omegaTK3Rect_eq_zero k

lemma deRhamAlgMap_smul.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_smul φ a x

lemma deRhamAlgMap_phiFormVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
      phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_phiFormVal φ v ω r

lemma deRhamAlgMap_vol4EVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamAlgMap φ (vol4EVal (K := K) v ω) =
      vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4EVal φ v ω

lemma deRhamAlgMap_vol4RVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (vol4RVal (K := K) ω r) =
      vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4RVal φ ω r

theorem totDiff_dt_mul_smul_omegaTK3_of_span (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (f : Sec sU1xTK W)
    (hDf : ∃ (ft : Sec sU1xTK W) (fz : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) f =
        ft • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, fz s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s))) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.totDiff_dt_mul_smul_omegaTK3_of_span k hW f hDf

lemma tkChartRing_mem_adjoin (k : Fin 4) (b : TKChartRing k) :
    b ∈ Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.tkChartRing_mem_adjoin k b

theorem kaehler_span_rectOpen (k : Fin 4) (a : Sec sU1xTK (rectOpen k)) :
    ∃ (at_ : Sec sU1xTK (rectOpen k)) (az : Fin 5 → Sec sU1xTK (rectOpen k)),
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.kaehler_span_rectOpen k a

theorem kaehler_span_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xTK W))
    (a : Sec sU1xTK W) :
    ∃ (at_ : Sec sU1xTK W) (az : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.kaehler_span_of_isLocalization k hW g hloc a

theorem totDiff_dt_mul_smul_omegaTK3_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xTK W))
    (f : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler.totDiff_dt_mul_smul_omegaTK3_of_isLocalization k hW g hloc f

theorem phiFormVal_scale.{u} {A : Type u} [CommRing A] [Algebra K A] (L : A) (z : Fin 5 → A) (r : Fin 5) :
    phiFormVal (K := K)
      (fun m => (wt5 m : A) * (L ^ wt5 m * z m))
      (fun s => KaehlerDifferential.D K A (L ^ wt5 s * z s)) r =
    L ^ (6 - wt5 r) •
      phiFormVal (K := K)
        (fun m => (wt5 m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_scale.{u}.phiFormVal_scale L z r

lemma q5Rect_eq (k : Fin 4) : q5Rect k = fRect k 3 - fRect k 2 * wuRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.q5Rect_eq k

lemma RRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (RRect ℓ) = T.L.1 ^ 6 * secRes sU1xTK hk (RRect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.RRect_trans T

lemma q5Rect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (q5Rect ℓ) = T.L.1 ^ 4 * secRes sU1xTK hk (q5Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.q5Rect_trans T

lemma wuRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) :
    secRes sU1xTK hℓ (wuRect ℓ) = T.L.1 ^ 2 * secRes sU1xTK hk (wuRect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.wuRect_trans T

lemma isUnit_cov6Gen_on_open24 (rk : Fin 6 × Fin 4) :
    IsUnit (secRes sU1xTK (open24_le_rectOpen rk) (cov6Gen (fRect rk.2) (q5Rect rk.2) rk.1)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.isUnit_cov6Gen_on_open24 rk

lemma isLocalization_away_basicOpen_inter {X : Scheme.{0}} {sX : X ⟶ SpecK} {R : X.Opens}
    (hR : IsAffineOpen R) {n : ℕ} (W : Fin (n + 1) → X.Opens)
    (hW : ∀ i : Fin (n + 1), ∃ g : Sec sX R, W i ⊓ R = X.basicOpen (secToΓ sX R g))
    (hW0 : W 0 ≤ R) :
    ∃ g : Sec sX R,
      letI : Algebra (Sec sX R) (Sec sX (⨅ i : Fin (n + 1), W i)) :=
        (secRes sX (iInf_le W 0 |>.trans hW0)).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sX (⨅ i : Fin (n + 1), W i)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.isLocalization_away_basicOpen_inter hR W hW hW0

lemma open24_inf_rectOpen_eq_basicOpen (r : Fin 6) (ℓ k : Fin 4) :
    ∃ g : Sec sU1xTK (rectOpen k),
      open24 (r, ℓ) ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) g) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.open24_inf_rectOpen_eq_basicOpen r ℓ k

lemma one_mem_span_artRect (k : Fin 4) :
    (1 : Sec sU1xTK (rectOpen k)) ∈
      Ideal.span (Set.range fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.one_mem_span_artRect k

lemma cov24_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 24) :
    let k0 := (e24.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov24.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov24.open_ α 0).trans (open24_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov24.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.cov24_opensInter_isLocalization α

lemma isUnit_cov6Gen_on_inter {k0 : Fin 4} {rk : Fin 6 × Fin 4} {W : U1_x_TK.Opens}
    (hk0 : W ≤ rectOpen k0) (hrk : W ≤ open24 rk) :
    IsUnit (secRes sU1xTK hk0 (cov6Gen (fRect k0) (q5Rect k0) rk.1)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.isUnit_cov6Gen_on_inter hk0 hrk

lemma dtMulOmegaTK4_res (k : Fin 4) {W V : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (hVW : V ≤ W)
    (c : Sec sU1xTK W) :
    deRhamSecRes sU1xTK hVW 4 (dtMulOmegaTK4 k hW c) =
      dtMulOmegaTK4 k (hVW.trans hW) (secRes sU1xTK hVW c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_res k hW hVW c

lemma dtMulOmegaTK4_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 ℓ hℓ c = dtMulOmegaTK4 k hk c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_chart_change k ℓ hk hℓ c

lemma dtMulOmegaTK4_zero (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) :
    dtMulOmegaTK4 k hW 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_zero k hW

lemma dtMulOmegaTK4_add (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (c₁ c₂ : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (c₁ + c₂) = dtMulOmegaTK4 k hW c₁ + dtMulOmegaTK4 k hW c₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_add k hW c₁ c₂

lemma dtMulOmegaTK4_zsmul (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k) (n : ℤ) (c : Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (n • c) = n • dtMulOmegaTK4 k hW c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.dtMulOmegaTK4_zsmul k hW n c

lemma dtMulOmegaTK4_sum.{u} {ι : Type u} (s : Finset ι) (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (c : ι → Sec sU1xTK W) :
    dtMulOmegaTK4 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaTK4 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{u}.dtMulOmegaTK4_sum s k hW c

lemma bridge6Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 6) :
    bridge6Scalar ℓ hℓ r0 r1 r2 r3 = bridge6Scalar k hk r0 r1 r2 r3 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Scalar_chart_change k ℓ hk hℓ r0 r1 r2 r3

lemma bridge6Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (bridge6Cocycle p q hpq : cechObj sU1xTK cov24.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Cocycle_eq_zero_of_ne hpq hne

lemma bridge6Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov24.m) :
    bridge6Cocycle p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.bridge6Cocycle_apply_eq_zero_of_ne hpq hne α

theorem bridge6Cocycle_closed :
    (cechDeRhamComplex sU1xTK cov24).d 7 bridge6Cocycle = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_closed.bridge6Cocycle_closed

lemma lambda3Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 r3 : Fin 5) :
    lambda3Scalar ℓ hℓ r0 r1 r2 r3 = lambda3Scalar k hk r0 r1 r2 r3 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Scalar_chart_change k ℓ hk hℓ r0 r1 r2 r3

lemma mu2Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 : Fin 5) :
    mu2Scalar ℓ hℓ r0 r1 r2 = mu2Scalar k hk r0 r1 r2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Scalar_chart_change k ℓ hk hℓ r0 r1 r2

lemma lambda3Cocycle_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (lambda3Cocycle p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Cocycle_eq_zero_of_ne hpq hne

lemma lambda3Cocycle_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 7))
    (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin cov20.m) :
    lambda3Cocycle p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.lambda3Cocycle_apply_eq_zero_of_ne hpq hne α

lemma mu2Cochain_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (mu2Cochain p q hpq : cechObj sU1xTK cov20.open_ p q) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Cochain_eq_zero_of_ne hpq hne

lemma mu2Cochain_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin cov20.m) :
    mu2Cochain p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.mu2Cochain_apply_eq_zero_of_ne hpq hne α

lemma cov20_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 20) :
    let k0 := (e20.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov20.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov20.open_ α 0).trans (open20_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov20.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.cov20_opensInter_isLocalization α

theorem bridge6Cocycle_restrict_cov20 :
    (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle =
      (lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_restrict.bridge6Cocycle_restrict_cov20

theorem bridge6Cocycle_restrict_covArt16_apply (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_restrict.bridge6Cocycle_restrict_covArt16_apply α

theorem bridge6Scalar_art_0123 (k0 : Fin 4) {W : U1_x_TK.Opens} (hk0 : W ≤ rectOpen k0)
    (u0 : IsUnit (secRes sU1xTK hk0 (fRect k0 0)))
    (u1 : IsUnit (secRes sU1xTK hk0 (fRect k0 1)))
    (u4 : IsUnit (secRes sU1xTK hk0 (fRect k0 4)))
    (u5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0))) :
    bridge6Scalar k0 hk0 (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
      secRes sU1xTK hk0 (ftRect k0 1) *
        (secRes sU1xTK hk0 (fRect k0 3) * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) *
        secRes sU1xTK hk0 (RRect k0) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_bridge_restrict.bridge6Scalar_art_0123 k0 hk0 u0 u1 u4 u5

end FptGysinBindChart


