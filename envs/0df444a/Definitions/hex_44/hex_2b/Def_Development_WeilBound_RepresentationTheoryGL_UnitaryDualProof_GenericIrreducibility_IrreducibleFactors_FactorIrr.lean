-- Prove2me | Definitions.hex_44.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_IrreducibleFactors_FactorIrr
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_IrreducibleFactors_FactorIrr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:15:34.889875+00:00
-- url     : https://prove2.me/theorems/442bafc4-9152-52cb-96b0-a6e3660fba2e
-- title:
--   Factor Irr
-- statement:
--   Definitions and structural lemmas for Factor Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/IrreducibleFactors/FactorIrr.lean

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Gal Formalism.ConjugateSelfDual IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep GlobalTheory.DefiniteBC
open scoped TensorProduct
noncomputable section
namespace PositivityTheory.RgUd.Exp.Fact
end PositivityTheory.RgUd.Exp.Fact


