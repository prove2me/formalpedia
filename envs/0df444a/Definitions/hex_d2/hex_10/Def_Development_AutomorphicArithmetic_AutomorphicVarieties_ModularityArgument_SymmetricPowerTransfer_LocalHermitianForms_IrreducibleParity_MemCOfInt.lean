-- Prove2me | Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:20:33.649701+00:00
-- url     : https://prove2.me/theorems/d210e4b5-b996-5467-b9be-446fcd6fec1c
-- title:
--   Mem COf Int
-- statement:
--   Definitions and structural lemmas for Mem COf Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/MemCOfInt.lean

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable (τ) in

def sc : Kˣ →* (Etau K τ)ˣ := Units.map (algebraMap K (Etau K τ) : K →* Etau K τ)
def nU : (Etau K τ)ˣ →* Kˣ := Units.map (QuadraticAlgebra.norm : Etau K τ →* K)
def ml (z : (Etau K τ)ˣ) (S : Set (Etau K τ)) : Set (Etau K τ) := ((z : Etau K τ) * ·) '' S
def qU (z : (Etau K τ)ˣ) : (Etau K τ)ˣ := z ^ 2 * sc τ (nU z⁻¹)
variable [IsDomain O] [IsDiscreteValuationRing O]
end UpperTheory.V.Z.Sym.Loc.PS


