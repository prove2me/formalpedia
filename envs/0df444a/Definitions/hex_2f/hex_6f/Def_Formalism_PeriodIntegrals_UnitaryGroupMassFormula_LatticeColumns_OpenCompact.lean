-- Prove2me | Definitions.hex_2f.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:17.727295+00:00
-- url     : https://prove2.me/theorems/2f6fd4c4-22a1-5c4e-9bea-82c1770850ec
-- title:
--   Open Compact
-- statement:
--   Definitions and structural lemmas for Open Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OpenCompact.lean

import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
def FinHAHomeo : Prop :=
  ∀ (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I), ∃ e : I.Gf ≃ₜ* HA (Af I.F) I.cm.sig I.J,
    ∀ x, e x = (splitA I.cm.sig I.J (toHA I hb (1, x))).2
def LevelOpenCompact : Prop := ∀ {D : D7} (X : HidaSetting D), IsOpen X.K2 ∧ IsCompact X.K2
def KsetCompactAll : Prop := ∀ I : Formalism.MainNotions.S.AutInst, IsCompact I.Kset
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end Gen
end PIW.MassDataColumns


