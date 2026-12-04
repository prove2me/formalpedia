-- Prove2me | solution 1 for PositivityTheory.KCo.exists_lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:57.410477+00:00
-- url     : https://prove2.me/submissions/32d33138-a428-4540-beff-a9d3bbba3a52

import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
import Theorems.hex_df.hex_51.Thm_PositivityTheory_KCo_exists_e
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.KCo
theorem _root_.solution (hM : ModelEx) (hA : AdSt) (hψ : IsStd ψ) (h : IsSec σ t sec) (hG : Grams σ t JA JB)
    (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) : ∃ ι, LM t ψ d ι := by
  obtain ⟨e, h1, h2⟩ := exists_e h hG d
  obtain ⟨ι, hb, hι⟩ := hM _ κ (α × β) (psiV ψ v) ((hA.psi F ψ hψ).2 v).1 ((hA.psi F ψ hψ).2 v).2 e h1
  exact ⟨ι, hb, fun u φ hφ => by rw [← h2, hι _ φ hφ]⟩
end PositivityTheory.KCo
