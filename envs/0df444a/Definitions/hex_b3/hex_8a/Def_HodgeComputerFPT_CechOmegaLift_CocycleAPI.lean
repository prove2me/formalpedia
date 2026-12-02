-- Prove2me | Definitions.hex_b3.hex_8a.Def_HodgeComputerFPT_CechOmegaLift_CocycleAPI
-- name    : HodgeComputerFPT_CechOmegaLift_CocycleAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:26:00.237231+00:00
-- url     : https://prove2.me/theorems/b38a3569-4377-54c2-b58c-613a701cd38f
-- title:
--   HodgeComputer definitions: CechOmegaLift CocycleAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_CocycleAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_b1.hex_10.Def_HodgeComputerFPT_CechOmegaLift_Cocycle
import Theorems.hex_c5.hex_42.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_cocycle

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

lemma dGSec_symm (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5) :
    dGSec hH k hU i s = dGSec hH k hU s i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.dGSec_symm hH k hU i s

lemma RSec_eq_aeval_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    RSec hH hP4 k hU =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) P4 * zSec hH k hU 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.RSec_eq_aeval_mul hH hP4 k hU

lemma dRSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    dRSec hH hP4 k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j P4) *
        zSec hH k hU 4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.dRSec_castSucc hH hP4 k hU j

lemma dRSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    dRSec hH hP4 k hU 4 =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) P4 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.dRSec_last hH hP4 k hU

theorem kaehler_D_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (RSec hH hP4 k hU) =
      ∑ s : Fin 5, dRSec hH hP4 k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.kaehler_D_RSec hH hP4 k hU

theorem kaehler_D_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU i) =
      ∑ s : Fin 5, dGSec hH k hU i s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.kaehler_D_GSec hH k hU i

theorem euler_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dRSec hH hP4 k hU s =
      (6 : Sec (sTH hH) U) * RSec hH hP4 k hU :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.euler_RSec hH hP4 k hU

theorem euler_dGSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dGSec hH k hU i s =
      ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * GSec hH k hU i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.euler_dGSec hH k hU i

lemma tauSec_res (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 3 (tauSec hH hP4 i k hU) = tauSec hH hP4 i k (hVU.trans hU) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.tauSec_res hH hP4 i k hVU hU

lemma omegaSec_res (i j : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 2 (omegaSec hH hP4 i j k hUi hUj) =
      omegaSec hH hP4 i j k (hVU.trans hUi) (hVU.trans hUj) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.omegaSec_res hH hP4 i j k hVU hUi hUj

lemma GInvSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    GInvSec hH i k hUk =
      (secOf hH l (hUl.trans (basicOpen_gk_le_Z hH i l)) (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ (6 - wt5 i) *
        GInvSec hH i l hUl :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.GInvSec_chart_change hH i k l hUk hUl

theorem tauSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    tauSec hH hP4 i l hUl = tauSec hH hP4 i k hUk :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.tauSec_chart_change hH hP4 i k l hUk hUl

theorem omegaSec_chart_change (i j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUik : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUjk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUil : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc))
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc)) :
    omegaSec hH hP4 i j l hUil hUjl = omegaSec hH hP4 i j k hUik hUjk :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.omegaSec_chart_change hH hP4 i j k l hUik hUjk hUil hUjl

lemma omegaSec_eq_with_hUZ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    omegaSec hH hP4 i j k hUi hUj =
      (-(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)) •
        ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.omegaSec_eq_with_hUZ hH hP4 i j k hUi hUj hUZ

lemma omegaR_cochain_0_3 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 4 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 0 3 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_1_2 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 3 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 1 2 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin (cov16 hH h6 hSmooth).m) :
    let h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
    let h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
    let h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
      (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
    omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ α =
      omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k := rfl

lemma omegaR_cochain_3_0 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 1 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 3 0 ⟨rfl⟩ α =
      tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le _ α 0) := rfl

theorem cechDiff_omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    cechDiff (sTH hH) (cov16 hH h6 hSmooth).open_ 2 1
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.cechDiff_omegaR_cochain_2_1 hH hP4 h6 hSmooth

theorem omegaR_cochain_closed (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3 (omegaR_cochain hH hP4 h6 hSmooth) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle.omegaR_cochain_closed hH hP4 h6 hSmooth

def omegaR_class (h6 : IsUnit (6 : K)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    H_dR (sTH hH) ⟨cov16 hH h6 hSmooth⟩ 3 :=
  mkH_dR_three (sTH hH) (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩
    (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth)

end Cocycle

end SmoothThreefold

end GeneralCY3

end FptCechOmegaLift


