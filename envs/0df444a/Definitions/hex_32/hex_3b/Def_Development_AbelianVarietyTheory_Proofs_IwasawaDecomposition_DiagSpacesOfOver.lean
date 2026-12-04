-- Prove2me | Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:37:01.148279+00:00
-- url     : https://prove2.me/theorems/323beeea-d291-5265-b43e-f6be8b1bcb87
-- title:
--   Diag Spaces Of Over
-- statement:
--   Definitions and structural lemmas for Diag Spaces Of Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagSpacesOfOver.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
section Coord
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def SignFrame (S : HSpace E) : Prop :=
  (∃ neg : Fin S.rank → Bool, ∀ a b, S.hT (S.frame a) (S.frame b) = if a = b then (Examples₂.sgn (neg a) : E) else 0) ∧
    S.L0 = Submodule.span (𝓞 E) (Set.range S.frame)
def UnitFrame (S : HSpace E) : Prop :=
  (∀ a b, S.hT (S.frame a) (S.frame b) = if a = b then 1 else 0) ∧ S.L0 = Submodule.span (𝓞 E) (Set.range S.frame)
variable (hstar : ∀ x : E, IsIntegral ℤ x → IsIntegral ℤ (star x))
end Coord
section Diag
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {S : Spaces R F E}
def setW0 (S : Spaces R F E) (Z : HSpace E) (hZ : Z.SigOK) : Spaces R F E :=
  { S with
    W := fun j => match j with
      | 0 => Z
      | j + 1 => S.W (j + 1)
    W_sig := fun j => match j with
      | 0 => hZ
      | j + 1 => S.W_sig (j + 1)
    W_rank := fun j h1 h2 => match j, h1, h2 with
      | j + 1, h1, h2 => S.W_rank (j + 1) h1 h2
    W_sigval := fun j h1 h2 => match j, h1, h2 with
      | j + 1, h1, h2 => S.W_sigval (j + 1) h1 h2
    baseSpace_isometric_graded := fun j h1 h2 => match j, h1, h2 with
      | j + 1, h1, h2 => S.baseSpace_isometric_graded (j + 1) h1 h2 }
end Diag
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Mem.HostFrames
end


