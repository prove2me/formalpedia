-- Prove2me | solution 1 for GlobalTheory.RoEq.mem_rat_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:21:03.828775+00:00
-- url     : https://prove2.me/submissions/5118a2a3-6378-4216-86e3-8b7164e061ca

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_c4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsTermAutomorphismsEqMovedStabilizer
import Theorems.hex_11.hex_1e.Thm_GlobalTheory_RoEq_ext_unique
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RoEq
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : Places F E sig) {n : ℕ}
private theorem mem_rat_iff_forall_exists_ext (K : ∀ p, Subgroup ((Fin n → (A.loc p).Ep) ≃ₗ[(A.loc p).Ep] (Fin n → (A.loc p).Ep)))
    (g : (Fin n → E) ≃ₗ[E] (Fin n → E)) : g ∈ A.rat K ↔ ∀ p, ∃ g' ∈ K p, A.Ext p g g' :=
  Iff.rfl
end Places
end GlobalTheory.RoEq
noncomputable section
namespace GlobalTheory.RoEq
section Glob
variable {D : D7}
variable {Z : LocDat D} {T T' : D.host.E} {F0 : LFlag (VS D) D.R.rS T} {F0' : LFlag (VS D) D.R.rS T'}
  {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {G : GFrames (placesOf Z) D.R.rS D.R.k}
  (c : GCoord Z F0 F0' FP G)
end Glob
end GlobalTheory.RoEq
noncomputable section
namespace GlobalTheory.RoEq
section Key
variable {D : D7} {Z : LocDat D} {T T' : D.host.E} {F0 : LFlag (VS D) D.R.rS T} {F0' : LFlag (VS D) D.R.rS T'}
  {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {G : GFrames (placesOf Z) D.R.rS D.R.k}
  (c : GCoord Z F0 F0' FP G)
end Key
end GlobalTheory.RoEq
end
end
end
end

set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RoEq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : Places F E sig) {n : ℕ}
namespace GlobalTheory.RoEq
theorem _root_.solution {K₁ K₂ : ∀ p, Subgroup ((Fin n → (A.loc p).Ep) ≃ₗ[(A.loc p).Ep] (Fin n → (A.loc p).Ep))}
    (g : (Fin n → E) ≃ₗ[E] (Fin n → E)) :
    g ∈ A.rat (fun p => K₁ p ⊓ K₂ p) ↔ g ∈ A.rat K₁ ∧ g ∈ A.rat K₂ := by
  rw [mem_rat_iff_forall_exists_ext, mem_rat_iff_forall_exists_ext, mem_rat_iff_forall_exists_ext]
  constructor
  · intro h
    exact ⟨fun p => by
        obtain ⟨g', hg', he⟩ := h p
        exact ⟨g', (Subgroup.mem_inf.1 hg').1, he⟩,
      fun p => by
        obtain ⟨g', hg', he⟩ := h p
        exact ⟨g', (Subgroup.mem_inf.1 hg').2, he⟩⟩
  · rintro ⟨h₁, h₂⟩ p
    obtain ⟨g₁, hg₁, he₁⟩ := h₁ p
    obtain ⟨g₂, hg₂, he₂⟩ := h₂ p
    have hg : g₁ = g₂ := ext_unique A p he₁ he₂
    subst hg
    exact ⟨g₁, Subgroup.mem_inf.2 ⟨hg₁, hg₂⟩, he₁⟩
end GlobalTheory.RoEq
