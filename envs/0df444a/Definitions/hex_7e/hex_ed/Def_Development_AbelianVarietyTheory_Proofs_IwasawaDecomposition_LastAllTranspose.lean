-- Prove2me | Definitions.hex_7e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastAllTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastAllTranspose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:47:30.39578+00:00
-- url     : https://prove2.me/theorems/7eeddb7c-042b-5664-a266-25ea14b62ae4
-- title:
--   Last All Transpose
-- statement:
--   Definitions and structural lemmas for Last All Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastAllTranspose.lean

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_25.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfMem
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BranchingNormIdentityTrueColumnsMembers
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.Col2.LowerTie
section Gen
open Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {N n : ℕ}
end Gen
end GlobalTheory.Mem.Col2.LowerTie
namespace GlobalTheory.Mem.Col2.LowerTie
section Rec
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word)
include l in
theorem star_pi_ne : star ((X.piT u : 𝓞 B.host.E) : B.host.E) ≠ 0 := (l.per u I.mu0).tz_ne
def aT (τ : Tau B.R) : ℂˣ :=
  Units.mk0 (embAt B.embLL B.fields.emb τ (star ((X.piT u : 𝓞 B.host.E) : B.host.E))) ((map_ne_zero _).2 (star_pi_ne I l u))
end Rec
end GlobalTheory.Mem.Col2.LowerTie
namespace GlobalTheory.Mem.Col2.LowerTie
end GlobalTheory.Mem.Col2.LowerTie
end


