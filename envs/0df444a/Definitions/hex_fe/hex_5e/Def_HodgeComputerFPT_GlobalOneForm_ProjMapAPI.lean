-- Prove2me | Definitions.hex_fe.hex_5e.Def_HodgeComputerFPT_GlobalOneForm_ProjMapAPI
-- name    : HodgeComputerFPT_GlobalOneForm_ProjMapAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:42:36.935569+00:00
-- url     : https://prove2.me/theorems/fe5e49ee-585c-5346-9646-5336d70c2ae9
-- title:
--   HodgeComputer definitions: GlobalOneForm ProjMapAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_ProjMapAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_6f.hex_8b.Def_HodgeComputerFPT_GlobalOneForm_ProjMap
import Theorems.hex_20.hex_c5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_projMap_pull0
import Theorems.hex_31.hex_35.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_projMap_pull1
import Theorems.hex_97.hex_3d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_projMap_aff
import Theorems.hex_ae.hex_d1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_projMap

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

theorem secEquiv0_pullback_secOf {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    letI := CyclicGradRing.gradedRing hH
    G.secEquiv0 (HodgeComputer.CechDeRham.secPullback (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (U0_le_preimage_projMapFromGlue_Z0 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (secOf hH 0 le_rfl f hf)) = evalCyclic H z₀ hz₀ f :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap_pull0.secEquiv0_pullback_secOf hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 f hf

theorem secEquiv1_pullback_secOf {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d) :
    letI := CyclicGradRing.gradedRing hH
    G.secEquiv1 (HodgeComputer.CechDeRham.secPullback (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (secOf hH 1 le_rfl f hf)) = evalCyclic H z₁ hz₁ f :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap_pull1.secEquiv1_pullback_secOf hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 f hf

lemma W32_isAffine {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (r : Fin 32) :
    IsAffineOpen (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap_aff.W32_isAffine hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r

lemma W32_covers {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    ⨆ r : Fin 32, W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r = ⊤ :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap.W32_covers hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01

theorem cechDiff_pulledCocycle32 {K : Type} [CommRing K]
    {H P4 : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    HodgeComputer.CechDeRham.cechDiff G.sX (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) 2 1
      (pulledCocycle32 hH hP4 h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_projMap.cechDiff_pulledCocycle32 hH hP4 h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01

end FptGlobalOneForm


