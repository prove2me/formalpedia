-- Prove2me | Definitions.hex_b5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeAlgebraCompUnitaryGroupAntidiagTransportMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeAlgebraCompUnitaryGroupAntidiagTransportMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:33.522231+00:00
-- url     : https://prove2.me/theorems/b543f043-42c4-53b6-9e56-0df2521b66f0
-- title:
--   Hecke Algebra Comp Unitary Group Antidiag Transport Mem
-- statement:
--   Definitions and structural lemmas for Hecke Algebra Comp Unitary Group Antidiag Transport Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeAlgebraCompUnitaryGroupAntidiagTransportMem.lean

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
namespace GlobalTheory.SatInd
section HeckeTransport
end HeckeTransport
section KUTransport
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
end KUTransport
end GlobalTheory.SatInd


