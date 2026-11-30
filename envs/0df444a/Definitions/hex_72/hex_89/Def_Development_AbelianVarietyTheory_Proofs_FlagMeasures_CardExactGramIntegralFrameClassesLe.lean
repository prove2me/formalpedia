-- Prove2me | Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T22:19:48.480157+00:00
-- url     : https://prove2.me/theorems/72895523-8b71-5f4d-80a2-5e52977a946a
-- title:
--   Card Exact Gram Integral Frame Classes Le
-- statement:
--   Definitions and structural lemmas for Card Exact Gram Integral Frame Classes Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLeStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotentStatement
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
open scoped ENNReal Classical
namespace GlobalTheory.LoopC.FrEx
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def moveFl (n : S.V ≃ₗ[E] S.V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) : LFlag S r T :=
  ⟨⟨fun a => n (F.fl.e a), n F.fl.z,
    F.fl.e_indep.map' (n : S.V →ₗ[E] S.V) n.ker,
    fun a b => (hn _ _).trans (F.fl.e_iso a b), fun a => (hn _ _).trans (F.fl.z_orth a),
    (hn _ _).trans F.fl.z_norm⟩, n F.fl.z⟩
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
end GlobalTheory.LoopC.FrEx
end


