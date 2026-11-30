-- Prove2me | Definitions.hex_07.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPowNormVSubOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPowNormVSubOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:40.667227+00:00
-- url     : https://prove2.me/theorems/07a9f2d6-378d-4131-b975-9c8f5eb5dc70
-- title:
--   Exists Unit Pow Norm VSub One
-- statement:
--   Definitions and structural lemmas for Exists Unit Pow Norm VSub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitPowNormVSubOne.lean

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
namespace GlobalTheory.OneUnitRoot
open IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial
end GlobalTheory.OneUnitRoot


