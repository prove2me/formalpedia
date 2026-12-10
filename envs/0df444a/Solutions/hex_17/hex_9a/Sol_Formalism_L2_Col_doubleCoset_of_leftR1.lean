-- Prove2me | solution 1 for Formalism.L2.Col.doubleCoset_of_leftR1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:49:01.535626+00:00
-- url     : https://prove2.me/submissions/cc70289e-fc67-49ad-8808-9058f67f96a9

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
import Theorems.hex_4e.hex_62.Thm_Formalism_L2_Col_firstUnfoldingNe_mul_parahoric
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f3.hex_ab.Thm_Formalism_L2_Col_twJat_Q
import Theorems.hex_70.hex_6b.Thm_Formalism_L2_Col_twLamQ_mem
import Theorems.hex_21.hex_97.Thm_Formalism_L2_Col_twStd_mem
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (hsq : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.sq P ≠ 0)
    (HL : UnfoldingNonvanishingLeftCoset Ch sel mu cst m2) : UnfoldingNonvanishingDoubleCoset Ch sel mu cst m2 := by
  intro i hi P hP hd hal h h' hbal hb hb' hs hne
  obtain ⟨r, hr, κ, hκ, rfl⟩ := hs
  have hJ : κ ∈ LocE.JQ P.1 (qOf P.1) (R.k + (i + 1)) (R.N (i + 1)) (cOf R (i + 1)) := by
    rw [← twJat_Q cst.sharp (i + 1) hP]; exact hκ

  have hstd : ∀ (g : AutY X R (i + 1)), g ∈ stabL X.E _ (stdAt X.E (R.N (i + 1) + cOf R (i + 1)) P.1) →
      ∀ x, x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1 → g x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1 := fun g hg x hx => by
    rw [twLamQ_mem hP] at hx ⊢
    exact (twStd_mem _).1 ((hg x).2 ((twStd_mem _).2 hx))
  have hbrh : TwBdd (Pr := Pr) (i + 1) P.1 (r * h) := by
    intro x hx
    have e : r * h = (r * h * κ) * κ⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [e]
    refine ⟨?_, ?_⟩
    · show κ ((r * h * κ)⁻¹ x) ∈ _
      exact hstd κ hJ.1 _ (hb' x hx).1
    · show ((qOf P.1 : X.E) ^ (i + 1)) • (r * h * κ) (κ⁻¹ x) ∈ _
      exact (hb' _ (hstd κ⁻¹ (inv_mem hJ.1) x hx)).2
  have h1 := HL i hi P hP hd hal h r hr hbal hb hbrh hne
  exact firstUnfoldingNe_mul_parahoric (by omega) hP hd (hsq P hP) hκ h1
end Formalism.L2.Col
