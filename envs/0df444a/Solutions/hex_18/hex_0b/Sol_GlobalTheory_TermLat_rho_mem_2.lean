-- Prove2me | solution 2 for GlobalTheory.TermLat.rho_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:10.245599+00:00
-- url     : https://prove2.me/submissions/7a4d87d8-115e-4d74-859d-330c27b53307

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_ba.hex_f6.Thm_GlobalTheory_TermLat_hyperbolicQuotientLift_mem_of_perp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
namespace GlobalTheory.TermLat
theorem _root_.solution {L : Submodule M.L.O (H.Wb Fr.f)} {x : H.Wb Fr.f} (hx : x ∈ L) :
    rho Fr x ∈ Fr.LamStd L := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact hyperbolicQuotientLift_mem_of_perp_mem Fr y hx
end GlobalTheory.TermLat
