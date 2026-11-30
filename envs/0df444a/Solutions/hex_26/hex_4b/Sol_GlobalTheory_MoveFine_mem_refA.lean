-- Prove2me | solution 1 for GlobalTheory.MoveFine.mem_refA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:12:19.091797+00:00
-- url     : https://prove2.me/submissions/a169aa95-b5ef-4623-8f25-4c44d000bf44

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_cf.hex_db.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NoLeak
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerLatticeLocallyConstantDataStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFineSubgroupMovesAtLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IdxInt MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.MoveFine
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.MoveFine
theorem _root_.solution {J : ℕ} {Λ : Submodule L.O S.V} {w : S.MW} : w ∈ S.refA J Λ ↔ w ∈ lin S J ∧
    S.InTh Λ (w.1.1 + w.1.2) ∧ w.2.1 ∈ Λ ∧ ∃ c ∈ L.O, w.2.2 = algebraMap F E ((S.ϖ : F) ^ S.a) * c := by
  constructor
  · rintro ⟨⟨h1, y, hy, e⟩, ⟨h2, h3⟩, h4, c, hc, e'⟩
    exact ⟨⟨h1, h3, h4⟩, ⟨y, hy, e.symm⟩, h2, c, hc, e'.symm⟩
  · rintro ⟨⟨h1, h3, h4⟩, ⟨y, hy, e⟩, h2, c, hc, e'⟩
    exact ⟨⟨h1, y, hy, e.symm⟩, ⟨h2, h3⟩, h4, c, hc, e'.symm⟩
end GlobalTheory.MoveFine
