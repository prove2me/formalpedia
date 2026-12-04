-- Prove2me | Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:36.64042+00:00
-- url     : https://prove2.me/theorems/004d6c9f-d4cb-5e50-918b-ec6a1fc844a5
-- title:
--   Set Hyp Of Is Triple Of Gal Hodge
-- statement:
--   Definitions and structural lemmas for Set Hyp Of Is Triple Of Gal Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SetHypOfIsTripleOfGalHodge.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlIntertwinerOfResidualSpanEqTop
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_b6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLamTie0OfIsLamTie
import Definitions.hex_b5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumThEmptyNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SettingHypotheses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
def FieldSelfDual (i : X.Tw) (s : X.Sig i) : Prop :=
  ∃ B : Matrix (Fin D.R.r) (Fin D.R.r) (FractionRing (X.O0 i)), B.det ≠ 0 ∧
    ∀ g g' : GE N, (∀ x, g' x = X.cc (g (X.cc.symm x))) →
      (Tdual i s g').map (algebraMap (X.O0 i) (FractionRing (X.O0 i))) * B =
        B * ((((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) ^ D.R.t) • Tmat i s g).map
          (algebraMap (X.O0 i) (FractionRing (X.O0 i)))
end GlobalTheory.SettingHypotheses


