-- Prove2me | Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:17.007032+00:00
-- url     : https://prove2.me/theorems/c340518d-57ec-5446-b535-d29a4410b7c9
-- title:
--   Siegel Action Preserves Flat Form
-- statement:
--   Definitions and structural lemmas for Siegel Action Preserves Flat Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionPreservesFlatForm.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackFormStatement
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.UnivAction
def symPartL (g : ℕ) : (Fin g → Fin g → ℂ) →L[ℂ] symMat g :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => symPart A
      map_add' := fun A B => by
        apply Subtype.ext; funext i j; simp only [symPart, Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c A => by
        apply Subtype.ext; funext i j
        simp only [symPart, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
end GlobalTheory.UnivAction


