-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.zhatOM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:04:35.339908+00:00
-- url     : https://prove2.me/submissions/0c4eb448-5f2c-4987-a4d4-95920d5742a3

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Theorems.hex_5a.hex_bd.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_frame_smul_mem
import Theorems.hex_d7.hex_0e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_hT_mem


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hun : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
    {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (hz : F.fl.z ∈ Λ) (hX : XLam Λ F = XS D F.fl) (hz' : F'.fl.z ∈ Λ) (hX' : XLam Λ F' = XS D F'.fl)
    (a b : Fin (D.R.rS + 1)) :
    ∃ o ∈ dI D ^ ((D.R.rS - (a : ℕ)) + (D.R.rS - (b : ℕ))), (o : D.host.E) = ZhatOM (ZhatL F F') a b := by
  obtain ⟨o, ho, e⟩ := hT_mem hun _ _ (frame F a) (frame F' b) (frame_smul_mem F hz hX a)
    (frame_smul_mem F' hz' hX' b)
  refine ⟨(-1) ^ (D.R.rS - (b : ℕ)) * o, Ideal.mul_mem_left _ _ ho, ?_⟩
  have hZ : ZhatL F F' a b = (VS D).hT (frame F a) (frame F' b) := rfl
  show _ = (-1 : D.host.E) ^ (D.R.rS - b.val) * ZhatL F F' a b
  rw [hZ, ← e]
  push_cast
  rfl
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
