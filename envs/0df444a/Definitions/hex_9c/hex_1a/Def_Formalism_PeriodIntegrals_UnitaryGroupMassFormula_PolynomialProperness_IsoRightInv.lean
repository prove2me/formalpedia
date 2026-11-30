-- Prove2me | Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-24T15:13:24.971844+00:00
-- url     : https://prove2.me/theorems/9c1acc83-8a91-4a8b-a424-d79363c53d2b
-- title:
--   Iso Right Inv
-- statement:
--   Definitions and structural lemmas for Iso Right Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PolynomialProperness/IsoRightInv.lean

import Definitions.hex_0f.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_HermProjRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
namespace PI.PolynomialProperness
namespace CoreW
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
end CoreW
open CoreW
end PI.PolynomialProperness


