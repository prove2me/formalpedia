-- Prove2me | Definitions.hex_29.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPairingOnLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPairingOnLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:21:50.808643+00:00
-- url     : https://prove2.me/theorems/29f4f633-89b5-5f61-86dd-1c874ec32535
-- title:
--   Alternating Pairing On Lattice
-- statement:
--   Definitions and structural lemmas for Alternating Pairing On Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFormLatticeIntegralityStatement
import Definitions.hex_67.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealGeneratesDualVectorStatement
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealDualVectorIntegralStatement
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorPairingOneIdealMultipleStatement
import Definitions.hex_3a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealPairOfVectorsStatement
import Definitions.hex_61.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealCoprimeElementExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AltLattice
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V]
end GlobalTheory.AltLattice
namespace GlobalTheory.AltLattice
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V]
end GlobalTheory.AltLattice
namespace GlobalTheory.AltLattice
end GlobalTheory.AltLattice


