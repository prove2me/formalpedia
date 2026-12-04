-- Prove2me | Definitions.hex_01.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsNeOfNeBot
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsNeOfNeBot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:59.564729+00:00
-- url     : https://prove2.me/theorems/0149b948-c7d4-52df-bcc9-f1f0977a7f62
-- title:
--   Exists Ne Of Ne Bot
-- statement:
--   Definitions and structural lemmas for Exists Ne Of Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ExistsNeOfNeBot.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
namespace UpperTheory.Lit.Full.EmbR
section Abstract
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def quo (ν : Representation ℂ G V) (X : Subrepresentation ν) : Representation ℂ G (V ⧸ X.toSubmodule) :=
  ν.quotient X.toSubmodule fun g _ hv => X.apply_mem_toSubmodule g hv
def quoMap (ν : Representation ℂ G V) (X : Subrepresentation ν) : ν.IntertwiningMap (quo ν X) :=
  ⟨X.toSubmodule.mkQ, fun _ => rfl⟩
section Min
variable {ψ : H →* G} {A : Representation ℂ H W} {ν : Representation ℂ G V} (hAi : A.IsIrreducible)
  (hA : IsSubquotient A (ν.comp ψ : Representation ℂ H V))
  (hmin : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G Y) (f : ν.IntertwiningMap τ),
    Function.Surjective f → IsSubquotient A (τ.comp ψ : Representation ℂ H Y) → Function.Injective f)
end Min
end Abstract
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.Lit.Full.EmbR


