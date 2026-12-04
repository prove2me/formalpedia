-- Prove2me | Definitions.hex_e3.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCrystallinePeriodMatrixBcrisOfIsCrys
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCrystallinePeriodMatrixBcrisOfIsCrys
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:36:33.048004+00:00
-- url     : https://prove2.me/theorems/e3a89f4f-f408-550a-8cc1-87b312bc50f7
-- title:
--   Exists Crystalline Period Matrix Bcris Of Is Crys
-- statement:
--   Definitions and structural lemmas for Exists Crystalline Period Matrix Bcris Of Is Crys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsCrystallinePeriodMatrixBcrisOfIsCrys.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology Polynomial
section Generic
open GlobalTheory.RegularRing GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {V : Type} [AddCommGroup V] [Module Qp V] [FiniteDimensional Qp V] [IsDomain B]
end Generic


