-- Prove2me | Definitions.hex_46.hex_54.Def_HodgeComputerFPT_CechOmegaLift_ChartsAPI
-- name    : HodgeComputerFPT_CechOmegaLift_ChartsAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:21:43.260734+00:00
-- url     : https://prove2.me/theorems/46548154-7afc-550b-911c-b399693768bf
-- title:
--   HodgeComputer definitions: CechOmegaLift ChartsAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_ChartsAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_94.hex_3b.Def_HodgeComputerFPT_CechOmegaLift_Charts
import Theorems.hex_71.hex_9d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_charts

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section GeneralCY3

open FptNormContactMap

theorem kaehler_D_pow {K A : Type} [CommRing K] [CommRing A] [Algebra K A] (a : A) (n : ℕ) :
    KaehlerDifferential.D K A (a ^ n) = ((n : A) * a ^ (n - 1)) • KaehlerDifferential.D K A a :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.kaehler_D_pow a n

theorem kaehler_D_aeval {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (x : Fin 4 → A) (p : MvPolynomial (Fin 4) K) :
    KaehlerDifferential.D K A (MvPolynomial.aeval x p) =
      ∑ j : Fin 4, MvPolynomial.aeval x (MvPolynomial.pderiv j p) • KaehlerDifferential.D K A (x j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.kaehler_D_aeval x p

section WeightedRingData

variable {K : Type} [CommRing K]
variable (H : MvPolynomial (Fin 4) K)

theorem euler_G_hom {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_hom H s) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.euler_G_hom hH

theorem euler_R_hom {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) = (6 : K) • R_hom H P4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.euler_R_hom H hP4

theorem G_deriv_symm (i s : Fin 5) : G_deriv H i s = G_deriv H s i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.G_deriv_symm H i s

theorem euler_G_deriv {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (i : Fin 5) :
    ∑ s : Fin 5, ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) = ((6 - wt5 i : ℕ) : K) • G_hom H i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.euler_G_deriv hH i

end WeightedRingData

section SmoothThreefold

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

def cov16 (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    FinAffineCover (THScheme hH) where
  m := 16
  open_ α :=
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc)
  isAffine α := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    exact Proj.isAffineOpen_basicOpen (CyclicGradRing.grade K H) _ (gk_mem hH (idxI α) (idxK α))
      (gkDeg_pos (idxI α))
  covers := HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.cov16_covers hH h6 hSmooth

lemma awayToSec_res {f : CyclicGradRing K H} {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    secRes (sTH hH) hVU (awayToSec hH hU x) = awayToSec hH (hVU.trans hU) x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.awayToSec_res hH hVU hU x

lemma awayToSec_awayMap {f g y : CyclicGradRing K H} {dg : ℕ}
    (hg : g ∈ CyclicGradRing.grade K H dg) (hg_pos : 0 < dg) (hy : y = f * g)
    {U : (THScheme hH).Opens}
    (hUy : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) y)
    (x : letI := CyclicGradRing.gradedRing hH; HomogeneousLocalization.Away (CyclicGradRing.grade K H) f) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hUy (HomogeneousLocalization.awayMap (CyclicGradRing.grade K H) hg hy x) =
      awayToSec hH (hUy.trans (Proj.basicOpen_mono (CyclicGradRing.grade K H) f y ⟨g, hy⟩)) x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.awayToSec_awayMap hH hg hg_pos hy hUy x

lemma awayToSec_fromZero {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df)
    {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH; U ≤ Proj.basicOpen (CyclicGradRing.grade K H) f) (c : K) :
    letI := CyclicGradRing.gradedRing hH
    awayToSec hH hU (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers f) (gradZeroEquiv hH c)) = algebraMap K (Sec (sTH hH) U) c :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.awayToSec_fromZero hH hf hdf hU c

lemma awayToSec_surjective {f : CyclicGradRing K H} {df : ℕ}
    (hf : f ∈ CyclicGradRing.grade K H df) (hdf : 0 < df) :
    letI := CyclicGradRing.gradedRing hH
    Function.Surjective (awayToSec hH (le_refl (Proj.basicOpen (CyclicGradRing.grade K H) f))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.awayToSec_surjective hH hf hdf

lemma secOf_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secRes (sTH hH) hVU (secOf hH k hU f hf) = secOf hH k (hVU.trans hU) f hf :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_res hH k hVU hU f hf

lemma secOf_zero (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (d : ℕ) :
    secOf hH k hU (d := d) (0 : CyclicGradRing K H) (zero_mem (CyclicGradRing.grade K H d)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_zero hH k hU d

lemma secOf_one (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (1 : CyclicGradRing K H) (letI := CyclicGradRing.gradedRing hH; SetLike.one_mem_graded _) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_one hH k hU

lemma secOf_add (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (f + g) (add_mem hf hg) = secOf hH k hU f hf + secOf hH k hU g hg :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_add hH k hU hf hg

lemma secOf_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} {f g : CyclicGradRing K H}
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU (f * g) (letI := CyclicGradRing.gradedRing hH; SetLike.mul_mem_graded hf hg) =
      secOf hH k hU f hf * secOf hH k hU g hg :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_mul hH k hU hf hg

lemma secOf_pow (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) (n : ℕ) :
    secOf hH k hU (f ^ n) (letI := CyclicGradRing.gradedRing hH; SetLike.pow_mem_graded n hf) =
      (secOf hH k hU f hf) ^ n :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_pow hH k hU hf n

lemma secOf_smul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (c : K) {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (c • f) ((CyclicGradRing.grade K H d).smul_mem c hf) = c • secOf hH k hU f hf :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_smul hH k hU c hf

lemma secOf_congr (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d) (hg : g ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hfg; rfl

lemma secOf_congr_deg (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {f g : CyclicGradRing K H} (hfg : f = g)
    (hf : f ∈ CyclicGradRing.grade K H d₁) (hg : g ∈ CyclicGradRing.grade K H d₂) :
    secOf hH k hU f hf = secOf hH k hU g hg := by
  subst hd; subst hfg; rfl

lemma secOf_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem fun a _ => hf a) = ∑ a ∈ s, secOf hH k hU (f a) (hf a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (secOf_congr hH k hU Finset.sum_empty _ (zero_mem _)).trans (secOf_zero hH k hU d)
  | insert a s ha ih =>
    have heq := secOf_congr hH k hU (Finset.sum_insert ha) (sum_mem fun b _ => hf b)
      (add_mem (hf a) (sum_mem fun b _ => hf b))
    rw [heq, secOf_add hH k hU (hf a) (sum_mem fun b _ => hf b), ih, Finset.sum_insert ha]

lemma secOf_sum_mem {ι : Type*} (s : Finset ι) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (f : ι → CyclicGradRing K H) (hf : ∀ a ∈ s, f a ∈ CyclicGradRing.grade K H d) :
    secOf hH k hU (∑ a ∈ s, f a) (sum_mem hf) =
      ∑ a ∈ s.attach, secOf hH k hU (f a.1) (hf a.1 a.2) := by
  classical
  have hf' : ∀ a : s, f a.1 ∈ CyclicGradRing.grade K H d := fun a => hf a.1 a.2
  rw [secOf_congr hH k hU (Finset.sum_attach s f).symm (sum_mem hf) (sum_mem fun a _ => hf' a)]
  exact secOf_sum hH s.attach k hU (fun a : s => f a.1) hf'

lemma secOf_Z_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secOf hH k hU (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_Z_self hH k hU

theorem secOf_chart_change (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    secOf hH l hUl f hf =
      (secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ d * secOf hH k hUk f hf :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_chart_change hH k l hUk hUl f hf

lemma zSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (s : Fin 5) :
    secRes (sTH hH) hVU (zSec hH k hU s) = zSec hH k (hVU.trans hU) s :=
  secOf_res hH k hVU hU _ _

lemma zSec_self (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    zSec hH k hU k.castSucc = 1 :=
  secOf_Z_self hH k hU

theorem secOf_ofBase_eq_aeval (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    {d : ℕ} (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    secOf hH k hU (CyclicGradRing.ofBase p)
      ⟨hp, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩ =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) p :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.secOf_ofBase_eq_aeval hH k hU p hp

lemma GSec_res (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    secRes (sTH hH) hVU (GSec hH k hU i) = GSec hH k (hVU.trans hU) i :=
  secOf_res hH k hVU hU _ _

lemma GSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    GSec hH k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j H) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.GSec_castSucc hH k hU j

lemma GSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    GSec hH k hU 4 = (3 : K) • (zSec hH k hU 4) ^ 2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.GSec_last hH k hU

theorem euler_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * GSec hH k hU s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.euler_GSec hH k hU

theorem hypersurf_zSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (zSec hH k hU 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) H = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.hypersurf_zSec hH k hU

theorem sum_GSec_dzSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, GSec hH k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.sum_GSec_dzSec hH k hU

lemma GInvSec_res (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    secRes (sTH hH) hVU (GInvSec hH i k hU) = GInvSec hH i k (hVU.trans hU) :=
  awayToSec_res hH hVU hU _

theorem GSec_mul_GInvSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i * GInvSec hH i k hU = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.GSec_mul_GInvSec hH i k hU

theorem GInvSec_mul_GSec (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    GInvSec hH i k hU * GSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) i = 1 := by
  rw [mul_comm]; exact GSec_mul_GInvSec hH i k hU

theorem deRhamSec_four_eq_zero_on_cov16 (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin (cov16 hH h6 hSmooth).m) (ω : deRhamSec (sTH hH) ((cov16 hH h6 hSmooth).open_ α) 4) :
    ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_charts.deRhamSec_four_eq_zero_on_open hH
    (idxI α) (idxK α) (idxI_ne_idxK_castSucc α) ω

end SmoothThreefold

end GeneralCY3

end FptCechOmegaLift


