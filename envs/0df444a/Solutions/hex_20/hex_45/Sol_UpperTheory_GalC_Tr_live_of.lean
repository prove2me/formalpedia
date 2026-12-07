-- Prove2me | solution 1 for UpperTheory.GalC.Tr.live_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:09:33.526912+00:00
-- url     : https://prove2.me/submissions/399539fb-5c26-44ea-97bb-2cdcb6453bd6

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Theorems.hex_98.hex_e9.Thm_UpperTheory_GalC_Tr_z_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution {i : (cut D c).nd.Loc} (h : GlobalTheory.CoefDuty.Live (cut D c).nd i) : GlobalTheory.CoefDuty.Live D.nd i.1 := by
  obtain ⟨π, hπ, k⟩ := h
  exact ⟨π.1, (z_iff i π).1 hπ, k⟩
end UpperTheory.GalC.Tr
