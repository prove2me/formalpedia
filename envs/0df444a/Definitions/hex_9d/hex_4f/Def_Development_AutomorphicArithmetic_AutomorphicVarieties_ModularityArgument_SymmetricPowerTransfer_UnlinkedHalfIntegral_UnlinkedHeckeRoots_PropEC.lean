-- Prove2me | Definitions.hex_9d.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_PropEC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_PropEC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T18:50:54.703631+00:00
-- url     : https://prove2.me/theorems/9d4f025b-267f-592a-a560-c637a204f0eb
-- title:
--   Prop EC
-- statement:
--   Definitions and structural lemmas for Prop EC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/UnlinkedHalfIntegral/UnlinkedHeckeRoots/PropEC.lean

import Definitions.hex_ee.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnitFormC
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_SumDivHecke
import Definitions.hex_a9.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_UnitFormC
import Definitions.hex_e2.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_EigLiftC
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_ConstCj
import Definitions.hex_39.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_UnlinkedHalfIntegral_UnlinkedHeckeRoots_PrimCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af UpperTheory.V.Sd
open scoped MatrixGroups ModularForm
namespace UpperTheory.V.Z.Sym.Unl
section Int
variable {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
end Int
end UpperTheory.V.Z.Sym.Unl


