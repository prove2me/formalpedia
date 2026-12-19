-- Prove2me | Definitions.hex_3b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerClassesGiveNoncohomologousCochains
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerClassesGiveNoncohomologousCochains
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T17:10:40.645491+00:00
-- url     : https://prove2.me/theorems/3b0b564f-22e0-5659-83a6-1d5f348287e4
-- title:
--   Dual Selmer Classes Give Noncohomologous Cochains
-- statement:
--   Definitions and structural lemmas for Dual Selmer Classes Give Noncohomologous Cochains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualSelmerClassesGiveNoncohomologousCochains.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdDualGeneratorPairingModPowNondegenerateStatement
import Definitions.hex_34.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMapStatement
import Definitions.hex_18.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDualStatement
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnInertiaOfOrthogonalStatement
import Definitions.hex_43.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnStableLineOfOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2.SelPerp
end GlobalTheory.Ord2.SelPerp


