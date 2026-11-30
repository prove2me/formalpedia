-- Prove2me | Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:44:31.78584+00:00
-- url     : https://prove2.me/theorems/2fa80b7d-a286-4e88-8a1b-db7088599a34
-- title:
--   Val Nat Cast Of
-- statement:
--   Definitions and structural lemmas for Val Nat Cast Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ValNatCastOf.lean

import Mathlib
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxRes
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end MassDataIdxRes
namespace MassDataIdxSteps
open NumberField Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
def ResArith {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) : Prop :=
  Nat.card (𝓞 X.B.I.F ⧸ p.1.asIdeal) = gOf p ∧ ((gOf p : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal ∧
    ((gOf p : ℕ) : 𝓞 X.B.I.F) ∉ p.1.asIdeal ^ 2
end MassDataIdxSteps


