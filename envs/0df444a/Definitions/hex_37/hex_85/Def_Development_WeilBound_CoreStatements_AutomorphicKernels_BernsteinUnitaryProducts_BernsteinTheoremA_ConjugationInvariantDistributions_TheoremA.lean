-- Prove2me | Definitions.hex_37.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:49.020593+00:00
-- url     : https://prove2.me/theorems/37850643-b0d9-560e-92c5-01b4e12e050f
-- title:
--   Theorem A
-- statement:
--   Definitions and structural lemmas for Theorem A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/ConjugationInvariantDistributions/TheoremA.lean

import Mathlib
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.BZMir
namespace PositivityTheory.PfBern.ThmA
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def ConjInvariant (H : Subgroup G) (D : Module.Dual ℂ (locallyConstantCompactSupport G ℂ ℂ)) : Prop :=
  ∀ h ∈ H, ∀ f : locallyConstantCompactSupport G ℂ ℂ, D (biTranslL h h f) = D f
def deltaOne : Module.Dual ℂ (locallyConstantCompactSupport G ℂ ℂ) :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) (1 : G)).comp (locallyConstantCompactSupport G ℂ ℂ).subtype
def BernsteinTheoremA : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (D : Module.Dual ℂ (locallyConstantCompactSupport (GL (Fin (n + 1)) k) ℂ ℂ)),
    ConjInvariant (Mir k n) D → ConjInvariant ⊤ D
def BernsteinTheoremA' : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (D : Module.Dual ℂ (locallyConstantCompactSupport (GL (Fin (n + 1)) k) ℂ ℂ)),
    (∀ p : GL (Fin (n + 1)) k, p ∈ Mir k n → ∀ f, D (biTranslL p p f) = D f) →
    ∀ (g : GL (Fin (n + 1)) k) f, D (biTranslL g g f) = D f
end PositivityTheory.PfBern.ThmA
end


