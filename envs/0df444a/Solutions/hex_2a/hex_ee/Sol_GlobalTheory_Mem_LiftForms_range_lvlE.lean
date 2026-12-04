-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.range_lvlE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:38:58.492244+00:00
-- url     : https://prove2.me/submissions/7d6011ee-af4f-4a20-be5d-2acf1e22e616

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec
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
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (S : CSD K) {G : Type} [Group G] [Fintype G] (r : Representation K G S.Forms)
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (P : Subgroup G) (ψ : P →* Kˣ) : LinearMap.range (S.lvlE r P ψ).mulVecLin = S.lvlPart r P ψ :=
  (image_idempotent_spec K _ _).2.trans (level_part_spec K S G r P ψ)
end GlobalTheory.Mem.LiftForms
