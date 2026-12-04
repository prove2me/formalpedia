-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.mem_iff_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:03:04.412511+00:00
-- url     : https://prove2.me/submissions/acd8b8c3-d119-4b3b-93e8-2d8b89235977

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Theorems.hex_89.hex_df.Thm_Formalism_L2_SG_Pf_LocOrbCut_mem_orbR
import Theorems.hex_71.hex_f2.Thm_Formalism_L2_SG_Pf_LocOrbCut_orbR_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable [IsTopologicalRing E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {n : ℕ} (Z0 : Matrix (Fin n) (Fin n) E) {l ρ Z : Matrix (Fin n) (Fin n) E}
    (hl : Formalism.MainNotions.S.TieN.IntLow M l) (hρ : Formalism.MainNotions.S.TieN.IntUp M ρ) : l * Z * ρ ∈ orbR M Z0 ↔ Z ∈ orbR M Z0 := by
  constructor
  · intro h
    have e2 : orbR M (l * Z * ρ) = orbR M Z := orbR_eq M ⟨l, ρ, hl, hρ, rfl⟩
    rw [← orbR_eq M h, e2]
    exact mem_orbR M Z
  · intro h
    rw [← orbR_eq M h]
    exact ⟨l, ρ, hl, hρ, rfl⟩
end Formalism.L2.SG.Pf.LocOrbCut
