-- Prove2me | solution 1 for Formalism.L2.Ker.thEquivP_ambOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:17:45.561294+00:00
-- url     : https://prove2.me/submissions/864daf34-f70d-4252-9438-754c1d64f76e

import Mathlib
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ChiLawAmbOf
import Definitions.hex_9a.hex_9b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VacEntire
import Definitions.hex_8a.hex_91.Def_Formalism_PeriodIntegrals_VacEntire
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_b5.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOf
import Theorems.hex_35.hex_4b.Thm_Formalism_L2_Ker_eOmega_ambOf
import Theorems.hex_a8.hex_c5.Thm_Formalism_L2_Ker_chiLaw_ambOf
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_Ker_even_rankN
import Theorems.hex_87.hex_2d.Thm_Formalism_L2_Ker_thEquivP_stepT_of
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (u : Pr.Word)
  {D : D7} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
namespace Formalism.L2.Ker
theorem _root_.solution {σ₀ : X.K →+* ℂ} (hN : NatOk s cc δ χ cD σ₀) {i : ℕ} (hi : i < R.m) (e : X.Tau → ℤ)
    (he : ∀ τ, (e τ : ℚ) = (W.hc u τ).e ⟨i, hi⟩)
    (hrat : (ambOf s B χ cD : Amb X).JetsRat (R.N i) (R.N (i + 1)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u))
    (hInd : (ambOf s B χ cD : Amb X).ThIndEq (R.N i) (R.N (i + 1)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u))
    (hMa : MuProdLaw (R.N i) sel (rowSG Pr sel mu) (mUof Ch mu i) (muAtT Ch sel mu cst i) e)
    (hMb : MuProdLaw (R.N (i + 1)) sel (rowSG Pr sel mu) (mUof Ch mu i) (muAtT Ch sel mu cst i) e) :
    ThEquivP (stepT W Ch sel mu cst (ambOf s B χ cD) u i (W.lamTrue u (i + 1))) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u)
      (colValF W sel mu u i).rho (colValF W sel mu u (i + 1)).rho :=
  thEquivP_stepT_of W Ch sel mu cst (ambOf s B χ cD) u hi e he hrat (eOmega_ambOf s B χ cD hN _ _) hInd
    (chiLaw_ambOf s B χ cD hN (even_rankN R i) (even_rankN R (i + 1))) hMa hMb
end Formalism.L2.Ker
