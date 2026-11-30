-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_mem_level_of_congr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:08.144887+00:00
-- url     : https://prove2.me/submissions/096ce831-8c71-4f1e-b957-79ebdc11c707

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Theorems.hex_cf.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_zsmul_eq_of_dvd_sub_one
import Theorems.hex_d7.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_level_functional_torsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal)
    {k : ℤ} {δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)} (h : IsDia S v hv k δ) (hk : (T : ℤ) ∣ k - 1) : δ.1 ∈ S.U := by
  obtain ⟨h1, h2, hg, h3⟩ := h
  rw [S.U_eq]
  refine ⟨δ.2, fun v' => ?_⟩
  by_cases hv' : v' = v
  · subst hv'
    rw [S.UlocAlt v' hv]
    refine ⟨h2, hg, fun x => ?_⟩
    have e := h3 x
    rw [zsmul_eq_of_dvd_sub_one T _ (level_functional_torsion S v' hv _) k hk] at e
    exact e
  · rw [h1 v' hv']; exact (S.Uloc v').one_mem
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
