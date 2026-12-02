-- Prove2me | Definitions.hex_7e.hex_35.Def_HodgeComputerFPT_GysinBindAlgAPI
-- name    : HodgeComputerFPT_GysinBindAlgAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:26.170556+00:00
-- url     : https://prove2.me/theorems/7e35f680-8e1e-55f4-adde-89e571a53877
-- title:
--   HodgeComputer definitions: GysinBindAlgAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindAlgAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindAlg.lean

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_cd.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_ext5_alg
import Theorems.hex_8f.hex_10.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_ext5_diff
import Theorems.hex_bc.hex_f1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_cov_mul
import Theorems.hex_f8.hex_76.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_gysin_mul
import Theorems.hex_0d.hex_e8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_alt4
import Theorems.hex_d0.hex_74.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_cech
import Theorems.hex_52.hex_25.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_bridge6
import Theorems.hex_22.hex_75.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_map_scale

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) : eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_of_not_injective hy

lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_eq_zero_of_eq hab hy

lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_comp_perm y σ

lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_swap y hab

theorem eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, v}.eps5_plucker6 u a

section Ext5API

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

lemma sumTriplesVal_smul (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_smul a c ω

lemma sumTriplesVal_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_sub c₁ c₂ ω

lemma sumQuadsVal_smul (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_smul a C ω

lemma sumQuadsVal_sub (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_sub C₁ C₂ ω

lemma oneForm_mul_sumPairsVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumPairsVal u c ω

lemma oneForm_mul_sumTriplesVal (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun p q r s =>
        u p * c q r s - u q * c p r s + u r * c p q s - u s * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumTriplesVal u c ω

theorem oneForm_mul_thetaFormVal {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_thetaFormVal hvu i j

theorem G_smul_phiFormVal_eq {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_phiFormVal_eq hvG hGω i j

theorem G_smul_oneForm_mul_thetaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_oneForm_mul_thetaFormVal hvG hvc hGω i j r

theorem oneForm_mul_omegaFormVal {v G c : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_omegaFormVal hvG hvc hGω i j r R gi gj gr hgi hgj hgr

theorem oneForm_mul_phiFormVal (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal v u ω r

theorem vol4EVal_eq_zero_of_unit {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.vol4EVal_eq_zero_of_unit hvG hGω r gr hgr

theorem oneForm_mul_phiFormVal_eq_zero {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal_eq_zero hvG hvc hGω r gr hgr s

theorem twoForm_mul_thetaFormVal_eq_zero {v G c₁ c₂ : Fin 5 → A}
    {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.twoForm_mul_thetaFormVal_eq_zero hvG hvc₁ hvc₂ hGω r gr hgr i j

theorem totDiff_phiFormVal (wt : Fin 5 → ℕ) (z : Fin 5 → A) (r : Fin 5) :
    deRhamTotalDiff K A (phiFormVal (fun m => (wt m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r) =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) •
        vol4RVal (fun s => KaehlerDifferential.D K A (z s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_diff.{u, v}.totDiff_phiFormVal wt z r

theorem totDiff_dt_smul_gr_phiFormVal (wt : Fin 5 → ℕ) (z G dGr fz : Fin 5 → A)
    (t f ft gr : A) (r : Fin 5)
    (hvG : ∑ m : Fin 5, (wt m : A) * z m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (hgr : gr * G r = 1)
    (hDGr : KaehlerDifferential.D K A (G r) =
      ∑ s : Fin 5, dGr s • KaehlerDifferential.D K A (z s))
    (heuler_Gr : ∑ m : Fin 5, (wt m : A) * z m * dGr m =
      ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)
    (hDf : KaehlerDifferential.D K A f =
      ft • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz s • KaehlerDifferential.D K A (z s))
    (heuler_f : ∑ m : Fin 5, (wt m : A) * z m * fz m = 0) :
    deRhamTotalDiff K A
      (dA (K := K) t *
        ((f * gr) • phiFormVal (fun m => (wt m : A) * z m)
          (fun s => KaehlerDifferential.D K A (z s)) r)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_diff.{u, v}.totDiff_dt_smul_gr_phiFormVal
    wt z G dGr fz t f ft gr r hvG hGdz hgr hDGr heuler_Gr hDf heuler_f

end Ext5API

section ContractionAPI

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

lemma covS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A)
    (xz f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (m : A) * x)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * covS (K := K) f4 u4 m x xz f4z s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covS_euler f4 u4 m x xz f4z hx hf4

omit [CharZero K] in
lemma covDer_eq_covT_add_covS {t : A} {z : Fin 5 → A}
    (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x xt f4t : A) (xz f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s)) :
    covDer (K := K) f4 u4 m x =
      covT (K := K) f4 u4 m x xt f4t • dA (K := K) t +
        ∑ s : Fin 5, covS (K := K) f4 u4 m x xz f4z s • dA (K := K) (z s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_eq_covT_add_covS
    f4 u4 m x xt f4t xz f4z hDx hDf4

lemma wedgeTS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.wedgeTS_euler
    f4 u4 a x xt xz b y yt yz f4t f4z hx hy hf4

lemma covDer_mul_covDer_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j =
      dA (K := K) t *
        ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s •
            dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul_covDer_mul_thetaFormVal
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz f4t f4z hDx hDy hDf4 hx hy hf4 i j

lemma covDer_mul_covDer_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul_covDer_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz f4t f4z hDx hDy hDf4 hx hy hf4 q

lemma covDer_mul3_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
      thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul3_mul_thetaFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz c w wt wz f4t f4z hDx hDy hDw hDf4 hx hy hw hf4 i j

lemma covDer_mul3_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x : A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul3_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x b y yt yz c w wt wz f4t f4z hDy hDw hDf4 hy hw hf4 q

omit [CharZero K] in
lemma cGysinA_swap01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap01 f ft fz i j k s

omit [CharZero K] in
lemma cGysinA_swap12 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap12 f ft fz i j k s

omit [CharZero K] in
lemma cGysinA_diag01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5) :
    cGysinA (K := K) f ft fz i i k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_diag01 f ft fz i k s

lemma cGysinA_euler {v : Fin 5 → A} (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) (i j k : Fin 5) :
    ∑ s : Fin 5, v s * cGysinA (K := K) f ft fz i j k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_euler f ft fz heuler i j k

theorem gysinA_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b : Fin 5) :
    (gysinA (K := K) f i j k).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b =
      dA (K := K) t *
        ((∑ s : Fin 5, cGysinA (K := K) f ft fz i j k s • dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul.{u, v}.gysinA_mul_thetaFormVal
    hvG hGdz r gr hgr f ft fz hDf heuler i j k a b

theorem gysinA_mul_omegaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b r : Fin 5) (R ga gb gr : A)
    (hga : ga * G a = 1) (hgb : gb * G b = 1) (hgr : gr * G r = 1) :
    (gysinA (K := K) f i j k).1 *
        ((-(R * ga * gb)) • thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) =
      dA (K := K) t *
        ((R * cGysinA (K := K) f ft fz i j k a * ga -
          R * cGysinA (K := K) f ft fz i j k b * gb) •
          (gr • phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) r)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul.{u, v}.gysinA_mul_omegaFormVal
    hvG hGdz f ft fz hDf heuler i j k a b r R ga gb gr hga hgb hgr

theorem gysinA_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k q : Fin 5) :
    (gysinA (K := K) f i j k).1 *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul.{u, v}.gysinA_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f ft fz hDf heuler i j k q

theorem gysinB_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j a b : Fin 5) :
    (gysinB (K := K) f i j).1 *
      thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul.{u, v}.gysinB_mul_thetaFormVal_eq_zero
    hvG hGdz r gr hgr f ft fz hDf heuler i j a b

theorem gysinB_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j q : Fin 5) :
    (gysinB (K := K) f i j).1 *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul.{u, v}.gysinB_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f ft fz hDf heuler i j q

end ContractionAPI

section Alt4AndBridgeAPI

lemma alt4_of_lt {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_of_lt F hij hjk hkl

lemma alt4_swap01 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap01 F i j k l

lemma alt4_swap12 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap12 F i j k l

lemma alt4_swap23 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap23 F i j k l

lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_eq_zero_of_eq F h

lemma alt4_map {n : ℕ} {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, v}.alt4_map φ F i j k l

lemma alt3_cech_eq_alt4 {M : Type u} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt3_cech_eq_alt4
    α β hα01 hα12 hαd01 hβ01 hβ12 hβ23 hβeq P h0123 h0124 h0134 h1234 h0234 hi hj hk hl

lemma alt4_cech_eq_zero_fin6 {M : Type u} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_cech_eq_zero_fin6
    C h01 h12 h23 heq P hord ha hb hc hd he

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

omit [CharZero K] in
lemma mu2_swap01 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft j i k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{u, v}.mu2_swap01 f ft i j k

omit [CharZero K] in
lemma mu2_swap12 (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) f ft i j k = -mu2 (K := K) f ft i k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{u, v}.mu2_swap12 f ft i j k

omit [CharZero K] in
lemma mu2_diag01 (f ft : Fin 6 → A) (i k : Fin 5) :
    mu2 (K := K) f ft i i k = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{u, v}.mu2_diag01 f ft i k

theorem cGysinA_cech {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {G : Fin 5 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : ∀ s : Fin 5,
      fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = G s)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) (s : Fin 5) :
    cGysinA (K := K) f ft fz j k l s - cGysinA (K := K) f ft fz i k l s +
      cGysinA (K := K) f ft fz i j l s - cGysinA (K := K) f ft fz i j k s =
      lambda3 (K := K) f ft i j k l * G s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cech.{u, v}.cGysinA_cech
    hrel hdt hds ui uj uk ul s

lemma bridge6_swap01 {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u j i k l = -bridge6 f q5 w_u i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{0, v}.bridge6_swap01 f q5 w_u i j k l

lemma bridge6_swap12 {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i k j l = -bridge6 f q5 w_u i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{0, v}.bridge6_swap12 f q5 w_u i j k l

lemma bridge6_swap23 {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 f q5 w_u i j l k = -bridge6 f q5 w_u i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{0, v}.bridge6_swap23 f q5 w_u i j k l

theorem bridge6_0154 {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 w_u 0 1 5 4 =
      f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{0, v}.bridge6_0154 f q5 w_u u0 u1 u4 u5

omit [CharZero K] in
theorem lambda3_add_cech_mu2 (f ft : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    lambda3 (K := K) f ft i j k l +
        (mu2 (K := K) f ft j k l - mu2 (K := K) f ft i k l +
          mu2 (K := K) f ft i j l - mu2 (K := K) f ft i j k) =
      ft 1 * bridge6 f q5 w_u i.castSucc j.castSucc k.castSucc l.castSucc :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{u, v}.lambda3_add_cech_mu2
    f ft q5 w_u ui uj uk ul

theorem bridge6_cech {A : Type v} [CommRing A] {f : Fin 6 → A} {q5 w_u : A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hq5 : q5 = f 3 - f 2 * w_u)
    {a b c d e : Fin 6}
    (ua : IsUnit (cov6Gen f q5 a)) (ub : IsUnit (cov6Gen f q5 b))
    (uc : IsUnit (cov6Gen f q5 c)) (ud : IsUnit (cov6Gen f q5 d)) (ue : IsUnit (cov6Gen f q5 e)) :
    bridge6 f q5 w_u b c d e - bridge6 f q5 w_u a c d e + bridge6 f q5 w_u a b d e -
      bridge6 f q5 w_u a b c e + bridge6 f q5 w_u a b c d = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_bridge6.{0, v}.bridge6_cech
    hrel hq5 ua ub uc ud ue

section MapScaleAPI

variable {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

omit [CharZero K] in
lemma cGysinA_map (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (i j k : Fin 5) (hi : IsUnit (f i.castSucc)) (hj : IsUnit (f j.castSucc))
    (hk : IsUnit (f k.castSucc)) (s : Fin 5) :
    φ (cGysinA (K := K) f ft fz i j k s) =
      cGysinA (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) i j k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.cGysinA_map
    φ f ft fz i j k hi hj hk s

omit [CharZero K] in
lemma lambda3_map (f ft : Fin 6 → A)
    {i j k l : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    φ (lambda3 (K := K) f ft i j k l) = lambda3 (K := K) (φ ∘ f) (φ ∘ ft) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.lambda3_map
    φ f ft ui uj uk ul

omit [CharZero K] in
lemma mu2_map (f ft : Fin 6 → A)
    {i j k : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) :
    φ (mu2 (K := K) f ft i j k) = mu2 (K := K) (φ ∘ f) (φ ∘ ft) i j k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.mu2_map
    φ f ft ui uj uk

omit [CharZero K] in
lemma bridge6_map (f : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 6}
    (ui : IsUnit (cov6Gen f q5 i)) (uj : IsUnit (cov6Gen f q5 j))
    (uk : IsUnit (cov6Gen f q5 k)) (ul : IsUnit (cov6Gen f q5 l)) :
    φ (bridge6 f q5 w_u i j k l) = bridge6 (φ ∘ f) (φ q5) (φ w_u) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.bridge6_map
    φ f q5 w_u ui uj uk ul

omit [CharZero K] in
lemma lambda3_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k l : Fin 5) :
    lambda3 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k l =
      (L⁻¹.1) ^ 6 * lambda3 (K := K) f ft i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.lambda3_scale L f ft i j k l

omit [CharZero K] in
lemma mu2_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k =
      (L⁻¹.1) ^ 6 * mu2 (K := K) f ft i j k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{u, v}.mu2_scale L f ft i j k

lemma bridge6_scale {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) i j k l =
      (L⁻¹.1) ^ 9 * bridge6 f q5 w_u i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale.{0, v}.bridge6_scale L f q5 w_u i j k l

end MapScaleAPI

end Alt4AndBridgeAPI

end FptGysinBindAlg


