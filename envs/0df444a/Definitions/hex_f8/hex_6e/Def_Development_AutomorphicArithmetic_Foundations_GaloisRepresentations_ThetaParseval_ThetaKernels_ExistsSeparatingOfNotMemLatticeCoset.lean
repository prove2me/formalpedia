-- Prove2me | Definitions.hex_f8.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsSeparatingOfNotMemLatticeCoset
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsSeparatingOfNotMemLatticeCoset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:07.085174+00:00
-- url     : https://prove2.me/theorems/f86e0b0f-fd26-55e1-ae23-8b62875dd71a
-- title:
--   Exists Separating Of Not Mem Lattice Coset
-- statement:
--   Definitions and structural lemmas for Exists Separating Of Not Mem Lattice Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsSeparatingOfNotMemLatticeCoset.lean

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_85.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryInvariant
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_93.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_MemLam
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_b1.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LatAtVSelfDualK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
namespace UpperTheory.SeparatedDualCondition
variable {F : Type} [Field F] [NumberField F]
end UpperTheory.SeparatedDualCondition
end


