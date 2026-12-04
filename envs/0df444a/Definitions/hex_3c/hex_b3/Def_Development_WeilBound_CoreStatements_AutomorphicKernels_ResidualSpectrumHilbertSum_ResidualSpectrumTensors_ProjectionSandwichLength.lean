-- Prove2me | Definitions.hex_3c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_ProjectionSandwichLength
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_ProjectionSandwichLength
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:32:30.959847+00:00
-- url     : https://prove2.me/theorems/3cb39f9f-6bdb-530a-909c-6aca07a0219f
-- title:
--   Projection Sandwich Length
-- statement:
--   Definitions and structural lemmas for Projection Sandwich Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/ResidualSpectrumHilbertSum/ResidualSpectrumTensors/ProjectionSandwichLength.lean

import Definitions.hex_6e.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_Development
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
namespace PositivityTheory.RSHS.ProjectionSandwichLength
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
def SpehQuotUnique (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) : Prop :=
  ∀ (a d : ℕ) (π : CuspSub E a), π.IsUnitary → IsNormalised π → ∀ (h : ∑ _ : Fin d, a = N) (ν : Fin d → HChar E),
    (∀ i, (ν i).IsAbsPow (spehExp d i + a * spehExp d i)) →
    ∀ W W' : Submodule ℂ (Sm E N), IsStable W → IsStable W' →
      W < indForms h (fun i => π.twist (ν i)) → W' < indForms h (fun i => π.twist (ν i)) →
      (∀ Y, IsStable Y → W ≤ Y → Y < indForms h (fun i => π.twist (ν i)) → Y = W) →
      (∀ Y, IsStable Y → W' ≤ Y → Y < indForms h (fun i => π.twist (ν i)) → Y = W') → W = W'
section Quot
variable {I V : Submodule ℂ (Sm E N)} {f : Sm E N →ₗ[ℂ] Sm E N}
end Quot
end PositivityTheory.RSHS.ProjectionSandwichLength
end


