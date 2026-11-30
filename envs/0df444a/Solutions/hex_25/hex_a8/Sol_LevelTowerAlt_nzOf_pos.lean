-- Prove2me | solution 1 for LevelTowerAlt.nzOf_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:41.142296+00:00
-- url     : https://prove2.me/submissions/102a4ff9-777c-4bc4-bb41-33fece6e34c1

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_8f.hex_c8.Thm_LevelTowerAlt_gram_det_pos
import Theorems.hex_db.hex_28.Thm_LevelTowerAlt_eigComp_eq
import Theorems.hex_38.hex_11.Thm_LevelTowerAlt_proj_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution (σ : Ψ → (𝓞 E →+* ℂ)) {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) {r : ℕ} {v : Fin r → Λ}
    (hv : IsNzFamily I r v) : 0 < R.nzOf σ I v := by
  obtain ⟨_, hvI, hvli, hidx⟩ := hv
  unfold RiemLat.nzOf
  apply div_pos
  · apply Finset.prod_pos
    intro τ _
    have hli := proj_indep R hI (σ τ) hvI hvli
    simp only [eigComp_eq]
    exact gram_det_pos R hli
  · exact_mod_cast Nat.pos_of_ne_zero hidx
end LevelTowerAlt
