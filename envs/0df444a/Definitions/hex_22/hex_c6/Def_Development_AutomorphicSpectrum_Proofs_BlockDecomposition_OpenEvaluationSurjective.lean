-- Prove2me | Definitions.hex_22.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:37:20.227304+00:00
-- url     : https://prove2.me/theorems/22c607ac-2c48-517e-919e-93aeaf064107
-- title:
--   Open Evaluation Surjective
-- statement:
--   Definitions and structural lemmas for Open Evaluation Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenEvaluationSurjective.lean

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_d4.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSubmoduleOfBumpsStatement
import Definitions.hex_81.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpTranslateMemSubmoduleStatement
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmallCompactOpenBetweenStatement
import Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
import Definitions.hex_52.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetractionStatement
import Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStableStatement
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
import Definitions.hex_fc.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedParabolicNearOneStatement
import Definitions.hex_16.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureOpenNonemptyNeZeroStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
section Abs
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
end Abs
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
end
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
section Abs2
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
end Abs2
section Abs3
variable {G M Z A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
def imgS (H : Subgroup G) (σ : Representation ℂ H Z) (H' : Subgroup M) (ρ' : Representation ℂ H' A) (C : Set G)
    (e : cIndSpace H σ → M → A) (e_add : ∀ f g, e (f + g) = e f + e g) (e_smul : ∀ (c : ℂ) f, e (c • f) = c • e f) :
    Submodule ℂ (cIndSpace H' ρ') where
  carrier := {y | ∃ f : cIndSpace H σ, (∀ x ∈ C, f.1.1.1 x = 0) ∧ e f = y.1.1.1}
  add_mem' := by
    rintro a b ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    refine ⟨f + g, fun x hx => ?_, ?_⟩
    · show f.1.1.1 x + g.1.1.1 x = 0
      rw [hf x hx, hg x hx, add_zero]
    · rw [e_add, ef, eg]
      rfl
  zero_mem' := by
    refine ⟨0, fun x _ => rfl, ?_⟩
    have := e_smul 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]
    rfl
  smul_mem' := by
    rintro c a ⟨f, hf, ef⟩
    refine ⟨c • f, fun x hx => ?_, ?_⟩
    · show c • f.1.1.1 x = 0
      rw [hf x hx, smul_zero]
    · rw [e_smul, ef]
      rfl
end Abs3
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
end
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
section Abs4
variable {G M Z A D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A] [TopologicalSpace D]
end Abs4
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
end
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
section Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ}
end Main
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
end


