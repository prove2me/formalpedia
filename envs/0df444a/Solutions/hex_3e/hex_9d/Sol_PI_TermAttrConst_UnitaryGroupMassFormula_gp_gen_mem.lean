-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:48.548618+00:00
-- url     : https://prove2.me/submissions/c1cf840b-7393-4168-80ab-f0e73abcb5ac

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_6b.hex_6f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_div
import Theorems.hex_8b.hex_6c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_localization_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) {F : LFlag S r T} {F' : LFlag S r T'}
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hξ : AdmWit Λ g F F' ξ) (hP : (g : 𝓞 E) ∈ P.asIdeal)
    (b : Fin (r + 1)) : (haveI := P.isPrime; gpGen g F F' ξ b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ) := by
  haveI := P.isPrime
  have h := hξ.2.2 b P hP
  obtain ⟨s, hs, hv⟩ := (mem_localization_iff P.asIdeal _ _).1 h
  refine (mem_localization_iff P.asIdeal Λ _).2 ⟨s, hs, ?_⟩
  unfold gpGen
  rw [gp_smul_comm]
  exact gp_div g _ hv
end PI.TermAttrConst.UnitaryGroupMassFormula
