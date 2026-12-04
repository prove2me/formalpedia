-- Prove2me | Definitions.hex_e4.hex_bc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MuMaxLeMon
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_MuMaxLeMon
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:42:07.819875+00:00
-- url     : https://prove2.me/theorems/e4bceed1-6708-5d6a-9154-add7a7717926
-- title:
--   Mu Max Le Mon
-- statement:
--   Definitions and structural lemmas for Mu Max Le Mon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MuMaxLeMon.lean

import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms Formalism.L2.Col
section Gen
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
end Gen
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


