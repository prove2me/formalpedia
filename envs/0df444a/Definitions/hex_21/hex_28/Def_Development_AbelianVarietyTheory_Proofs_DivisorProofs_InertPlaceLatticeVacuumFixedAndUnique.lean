-- Prove2me | Definitions.hex_21.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeVacuumFixedAndUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeVacuumFixedAndUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:51:22.635198+00:00
-- url     : https://prove2.me/theorems/21287145-58c5-53d7-b6c2-50a5f2fb3f2c
-- title:
--   Inert Place Lattice Vacuum Fixed And Unique
-- statement:
--   Definitions and structural lemmas for Inert Place Lattice Vacuum Fixed And Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceLatticeVacuumFixedAndUnique.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_c2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedIntegersStableSubgroupEqDoubleOrthogonalStatement
import Definitions.hex_e6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalDarbouxCoordinatesBoundedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.InertLatVac
end GlobalTheory.InertLatVac


