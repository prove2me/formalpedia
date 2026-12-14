-- Prove2me | Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:37:16.053632+00:00
-- url     : https://prove2.me/theorems/2748369e-9f29-5df9-a918-3247e7959824
-- title:
--   Sum Sat Eq Of Is CT
-- statement:
--   Definitions and structural lemmas for Sum Sat Eq Of Is CT, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSatEqOfIsCT.lean

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorAct
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRestrictionSecondBlock
import Definitions.hex_9a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorConstantTermSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.ResW GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.ResW.SatWordAt
open GlobalTheory.LFun Formalism.UG
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {v : HeightOneSpectrum (𝓞 E)} {N r s : ℕ}
section Lin
variable {m : ℕ} {u : List (Letter E)} {f : Vec u} {h : wsize u + m = N}
end Lin
variable {ϖ : v.adicCompletion E}
variable (v) in

noncomputable def Eig : (u : List (Letter E)) → Vec u → Multiset ℂˣ → Prop
  | [], _, B => B = 0
  | x :: u, f, B => ∃ C B', IsSatVecGL v (locR x.1 v) f.1.1 C ∧ Eig u f.2 B' ∧ B = C + B'
end GlobalTheory.ResW.SatWordAt
namespace GlobalTheory.ResW
end GlobalTheory.ResW
end


