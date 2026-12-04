-- Prove2me | Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:13:53.189049+00:00
-- url     : https://prove2.me/theorems/b5cb2461-cdc5-5a63-a60d-0446e997e98d
-- title:
--   Away Core
-- statement:
--   Definitions and structural lemmas for Away Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/AwayCore.lean

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_b9.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayLoc
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace PI.UnitaryGroupMassFormula.IAT
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Gen
section F0
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
variable {D : D7} {u : D.what₂.Word}
end F0
end PI.UnitaryGroupMassFormula.IAT
end


