-- Prove2me | solution 1 for PI.NRCW.nlam_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:35.114383+00:00
-- url     : https://prove2.me/submissions/81462a74-f6d8-4e64-8aad-3dc8159df658

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS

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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.NRCW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {G : LFlag S r T} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ G)
    {v : S.V} (hv : v ∈ G.fl.X) : n v ∈ G.fl.X := by
  obtain ⟨-, hflag, -⟩ := hn
  have h1 : v ∈ Xflag G (r + 1) := by
    show v ∈ G.fl.Xa (r + 1)
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨i, rfl⟩
    exact ⟨i, show i.1 < r + 1 by have := i.2; omega, rfl⟩
  have h2 := hflag r v h1
  have h3 : n v - v ∈ G.fl.X := by
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  have h4 := G.fl.X.add_mem h3 hv
  rwa [sub_add_cancel] at h4
end PI.NRCW
