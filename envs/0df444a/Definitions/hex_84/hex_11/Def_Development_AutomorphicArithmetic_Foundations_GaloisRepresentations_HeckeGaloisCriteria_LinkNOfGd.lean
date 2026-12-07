-- Prove2me | Definitions.hex_84.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LinkNOfGd
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LinkNOfGd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:42:45.472272+00:00
-- url     : https://prove2.me/theorems/8411b2a8-c201-5a18-a586-c47576c5757e
-- title:
--   Link NOf Gd
-- statement:
--   Definitions and structural lemmas for Link NOf Gd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LinkNOfGd.lean

import Definitions.hex_4f.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExtraTr
import Definitions.hex_bf.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_IsHeckeGaloisIff
import Definitions.hex_d7.hex_08.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_EvPowLeExp
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersFamilyConstStatement
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Theorems.hex_91.hex_bd.Thm_UpperTheory_GalC_Gen_fills_tr
import Theorems.hex_03.hex_af.Thm_UpperTheory_GalC_Gen_rrDefTr
import Theorems.hex_60.hex_62.Thm_UpperTheory_GalC_Gen_tiesTr
import Theorems.hex_6e.hex_8b.Thm_UpperTheory_GalC_tiesTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField
variable {eps : ℝ}
set_option maxHeartbeats 800000 in

def gd (Fm : FamP eps) (c : ∀ x (i : Fm.Ix x), CutD (Fm.D x i)) : FamP eps :=
  { Fm with
    D := fun x i => (raw (c x i)).rec'
    L := fun x i => Gen.ledTr (raw (c x i)) (Fm.L x i)
    params := fun x hx i => Gen.parTr (raw (c x i)) (Fm.params x hx i)
    parT := fun x hx i => Gen.parTTr (raw (c x i)) (Fm.parT x hx i)
    ties := fun x i => tiesTr (c x i) (Fm.ties x i)
    gatT := fun x i => Gen.gatTr (raw (c x i)) (Fm.gatT x i)
    X := fun x i => Gen.divTr (raw (c x i)) (Fm.X x i)
    Gx := fun x i => Gen.instTr (raw (c x i)) (Fm.Gx x i)
    Gy := fun x i => Gen.latTr (raw (c x i)) (Fm.Gy x i)
    fills := fun x hx i w => Gen.fills_tr (raw (c x i)) _ _ w (Fm.fills x hx i w)
    rrDef := fun x hx i => Gen.rrDefTr (raw (c x i)) (Fm.rrDef x hx i)
    ex := fun x hx i => extraTr (c x i) (Fm.ex x hx i) }
end UpperTheory.GalC


