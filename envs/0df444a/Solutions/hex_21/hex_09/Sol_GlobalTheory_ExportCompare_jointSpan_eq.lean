-- Prove2me | solution 1 for GlobalTheory.ExportCompare.jointSpan_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:54:49.242382+00:00
-- url     : https://prove2.me/submissions/0a7e789f-cfe2-4ab0-b605-c38851084632

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_4f.hex_e5.Thm_GlobalTheory_ExportCompare_eOp_eq
import Theorems.hex_ad.hex_7c.Thm_GlobalTheory_ExportCompare_typePart_eq
import Theorems.hex_04.hex_bb.Thm_GlobalTheory_ExportCompare_eOp_idem
import Theorems.hex_63.hex_aa.Thm_GlobalTheory_ExportCompare_eOp_comm
import Theorems.hex_fa.hex_26.Thm_GlobalTheory_ExportCompare_mem_typePart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
namespace GlobalTheory.ExportCompare
theorem _root_.solution : ToricLatticeDenominators.V0 Y i j b = Formalism.MainNotions.IntegralHeckeForms.V0 Y i j b := by
  rw [Formalism.MainNotions.IntegralHeckeForms.V0, ← typePart_eq, ← eOp_eq]
  apply le_antisymm
  · rintro x ⟨⟨y, rfl⟩, hx⟩
    exact ⟨_, hx, eOp_idem Y i j b y⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, (mem_typePart Y i j b _).2 fun u => ?_⟩
    rw [← eOp_comm, (mem_typePart Y i j b x).1 hx u, map_smul]
end GlobalTheory.ExportCompare
