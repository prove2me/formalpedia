-- Prove2me | Definitions.hex_b1.hex_10.Def_HodgeComputerFPT_CechOmegaLift_Cocycle
-- name    : HodgeComputerFPT_CechOmegaLift_Cocycle
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:56.233986+00:00
-- url     : https://prove2.me/theorems/b110440b-9fd2-59d4-8393-d6dead6e1f5f
-- title:
--   HodgeComputer definitions: CechOmegaLift Cocycle
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_Cocycle` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_46.hex_54.Def_HodgeComputerFPT_CechOmegaLift_ChartsAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section GeneralCY3

open FptNormContactMap

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

section Cocycle

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

def RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) : Sec (sTH hH) U :=
  secOf hH k hU (R_hom H P4) (R_hom_mem H hP4)

/-- Local partial derivatives `(∂_s R)_sec = (∂_s R) / x_k^{6 - w_s}` on `U ≤ D_+(x_k)`. -/
def dRSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (R_deriv H P4 s) (R_deriv_mem H hP4 s)

/-- Local second partial derivatives `(∂_s G_i)_sec = (∂_s G_i) / x_k^{6 - w_i - w_s}` on `U ≤ D_+(x_k)`. -/
def dGSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5) :
    Sec (sTH hH) U :=
  secOf hH k hU (G_deriv H i s) (G_deriv_mem hH i s)

def tauSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    deRhamSec (sTH hH) U 3 :=
  let hUZ := hU.trans (basicOpen_gk_le_Z hH i k)
  let gi := GInvSec hH i k hU
  let coeff : Sec (sTH hH) U :=
    -(dRSec hH hP4 k hUZ i * gi ^ 2 - RSec hH hP4 k hUZ * dGSec hH k hUZ i i * gi ^ 3)
  coeff • PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i

/-- Local `(2, 1)`-form `ω_{ij}` on `U ≤ D_+(G_i · x_k) ⊓ D_+(G_j · x_k)`:
`ω_{ij} = -(R G_i^{-1} G_j^{-1}) • Θ_{ij}(z, dz)`. -/
def omegaSec (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamSec (sTH hH) U 2 :=
  let hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let coeff : Sec (sTH hH) U := -(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)
  coeff • ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j

lemma le_basicOpen_gk_of_le (j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc))
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    letI := CyclicGradRing.gradedRing hH
    U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  intro x hx
  rw [Proj.mem_basicOpen]
  intro hmem
  rcases x.isPrime.mem_or_mem hmem with h1 | h2
  · exact (Proj.mem_basicOpen _ _ x).mp (hUjl hx) (Ideal.mul_mem_right _ _ h1)
  · exact (Proj.mem_basicOpen _ _ x).mp (hUk hx) h2

/-- **The Carlson–Griffiths Čech–de Rham 3-cochain** `omegaR_cochain = (ω_{ij}, τ_i)` on `cov16`! -/
def omegaR_cochain (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totObj 3 :=
  fun p q _ =>
    match p, q with
    | 3, 0 => fun α =>
        tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le _ α 0)
    | 2, 1 => fun α =>
        have h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
        have h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
        have h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
          (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
        omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k
    | _, _ => 0

def mkH_dR_three {X : Scheme.{0}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (cov : FinAffineCover X) (hcov : Nonempty (FinAffineCover X))
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (hx : (cechDeRhamBicomplex sX cov).totD 3 x = 0) : H_dR sX hcov 3 :=
  H_dR_equiv sX hcov cov 3 ((cechDeRhamComplex sX cov).mkH 3 x hx)

end Cocycle

end SmoothThreefold

/-- Bundled Part 2E cocycle identities & `totD 3 (omegaR_cochain) = 0`. -/
structure CocycleBundle : Prop where
  dGSec_symm : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5),
    dGSec hH k hU i s = dGSec hH k hU s i
  RSec_eq_aeval_mul : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    RSec hH hP4 k hU =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) P4 * zSec hH k hU 4
  dRSec_castSucc : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4),
    dRSec hH hP4 k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j P4) *
        zSec hH k hU 4
  dRSec_last : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    dRSec hH hP4 k hU 4 =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) P4
  kaehler_D_RSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    KaehlerDifferential.D K (Sec (sTH hH) U) (RSec hH hP4 k hU) =
      ∑ s : Fin 5, dRSec hH hP4 k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s)
  kaehler_D_GSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5),
    KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU i) =
      ∑ s : Fin 5, dGSec hH k hU i s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s)
  euler_RSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dRSec hH hP4 k hU s =
      (6 : Sec (sTH hH) U) * RSec hH hP4 k hU
  euler_dGSec : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5),
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dGSec hH k hU i s =
      ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * GSec hH k hU i
  tauSec_res : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)),
    deRhamSecRes (sTH hH) hVU 3 (tauSec hH hP4 i k hU) = tauSec hH hP4 i k (hVU.trans hU)
  omegaSec_res : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (i j : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)),
    deRhamSecRes (sTH hH) hVU 2 (omegaSec hH hP4 i j k hUi hUj) =
      omegaSec hH hP4 i j k (hVU.trans hUi) (hVU.trans hUj)
  GInvSec_chart_change : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)),
    GInvSec hH i k hUk =
      (secOf hH l (hUl.trans (basicOpen_gk_le_Z hH i l)) (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ (6 - wt5 i) *
        GInvSec hH i l hUl
  tauSec_chart_change : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)),
    tauSec hH hP4 i l hUl = tauSec hH hP4 i k hUk
  omegaSec_chart_change : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (i j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUik : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUjk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUil : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc))
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc)),
    omegaSec hH hP4 i j l hUil hUjl = omegaSec hH hP4 i j k hUik hUjk
  omegaSec_eq_with_hUZ : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)),
    omegaSec hH hP4 i j k hUi hUj =
      (-(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)) •
        ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j
  cechDiff_omegaR_cochain_2_1 : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)),
    cechDiff (sTH hH) (cov16 hH h6 hSmooth).open_ 2 1
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩) = 0
  omegaR_cochain_closed : ∀ {K : Type} [CommRing K] {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)),
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3 (omegaR_cochain hH hP4 h6 hSmooth) = 0

end GeneralCY3

end FptCechOmegaLift


