-- Prove2me | Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:22.452155+00:00
-- url     : https://prove2.me/theorems/c00016dc-2093-5b16-bf19-108db4fd2e19
-- title:
--   Standard Hermitian Space
-- statement:
--   Definitions and structural lemmas for Standard Hermitian Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/StandardHermitianSpace.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice NumberField Formalism.IndefR.Links
namespace GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def intVecs (D : D7) (n : ℕ) : Set (Fin n → D.host.E) :=
  {x | ∀ a, x a ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E)}
def IsStdSpace {D : D7} (V : HSp D) : Prop :=
  V.gram = 1 ∧ L0c D V = intVecs D V.rank
def VStd (D : D7) : Prop :=
  ∀ i : Fin D.R.m, IsStdSpace (Vc D i)
variable {D : D7}
end GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
end


