-- Prove2me | Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteResidueCharNotMemBadPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteResidueCharNotMemBadPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T21:42:50.62508+00:00
-- url     : https://prove2.me/theorems/a7d20c82-3e03-505d-ab5a-5762e2c20bb4
-- title:
--   Site Residue Char Not Mem Bad Primes
-- statement:
--   Definitions and structural lemmas for Site Residue Char Not Mem Bad Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SiteResidueCharNotMemBadPrimes.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV.SitePrime
end GlobalTheory.TwV.SitePrime


