-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcWeil.isSmoothCc_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:14.504267+00:00
-- url     : https://prove2.me/submissions/da9829d0-559c-40ad-bffd-568ee44e0bae

import Mathlib
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcWeil
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.UnusedSlot34 Formalism.L2.SG.Volumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n M : ℕ}
namespace Formalism.L2.SG.Pf.NcWeil
theorem _root_.solution (c : ℂ)
    (hc : HasCompactSupport (fun _ : Fin n → Fin M → Ainf F ⊗[F] E => c)) :
    IsSmoothCc F E (fun _ : Fin n → Fin M → Ainf F ⊗[F] E => c) :=
  ⟨hc, fun _ _ _ _ => contDiff_const⟩
end Formalism.L2.SG.Pf.NcWeil
