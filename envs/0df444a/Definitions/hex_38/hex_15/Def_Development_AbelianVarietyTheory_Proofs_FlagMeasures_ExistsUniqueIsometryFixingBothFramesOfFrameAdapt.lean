-- Prove2me | Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:07:05.151285+00:00
-- url     : https://prove2.me/theorems/3815238f-b901-5dff-be93-ddff5eb898df
-- title:
--   Exists Unique Isometry Fixing Both Frames Of Frame Adapt
-- statement:
--   Definitions and structural lemmas for Exists Unique Isometry Fixing Both Frames Of Frame Adapt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueIsometryFixingBothFramesOfFrameAdapt.lean

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Unfold.Inter
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def comb (F : FlagG S r T) : (Fin (r + 1) → E) →ₗ[E] S.V := Fintype.linearCombination E F.fvec
def pair (F : FlagG S r T) : S.V →ₗ[E] (Fin (r + 1) → E) := LinearMap.pi fun a => S.hT (F.fvec a)
def Msp (F : FlagG S r T) (F' : FlagG S r T') : Submodule E S.V :=
  LinearMap.range ((comb F).coprod (comb F'))
def Wsp (F : FlagG S r T) (F' : FlagG S r T') : Submodule E S.V :=
  LinearMap.ker ((pair F).prod (pair F'))
def Stab (s : S.V ≃ₗ[E] S.V) (F : FlagG S r T) : Prop :=
  ∀ a : Fin (r + 1), s (F.fvec a) - F.fvec a ∈ F.Xa a.val
def Fix (F : FlagG S r T) (F' : FlagG S r T') (h : S.V ≃ₗ[E] S.V) : Prop :=
  h ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ a, h (F.fvec a) = F.fvec a) ∧ ∀ a, h (F'.fvec a) = F'.fvec a
def Unip (F : FlagG S r T) (n : S.V ≃ₗ[E] S.V) : Prop :=
  n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ j : ℕ, ∀ x ∈ F.Xa (j + 1), n x - x ∈ F.Xa j) ∧
    ∀ x ∈ orth S F.X, n x - x ∈ F.X
end Gen
end GlobalTheory.Unfold.Inter


