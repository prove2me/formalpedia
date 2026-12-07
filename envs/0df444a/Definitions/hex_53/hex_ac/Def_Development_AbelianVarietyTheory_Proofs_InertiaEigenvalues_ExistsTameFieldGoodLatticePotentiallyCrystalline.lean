-- Prove2me | Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:50.386791+00:00
-- url     : https://prove2.me/theorems/53ac5796-da97-5491-ba81-4d4faffc816b
-- title:
--   Exists Tame Field Good Lattice Potentially Crystalline
-- statement:
--   Definitions and structural lemmas for Exists Tame Field Good Lattice Potentially Crystalline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.GoodLatt
section Ann
variable {G : Type} {i1 : Group G} {Qp K₀ K K₀' K' : Type} {i2 : Field Qp} {i3 : Field K₀} {i4 : Field K}
    {i5 : Field K₀'} {i6 : Field K'}
    {i7 : Algebra Qp K₀} {i8 : Algebra Qp K} {i9 : Algebra K₀ K} {i10 : IsScalarTower Qp K₀ K}
    {i11 : Algebra Qp K₀'} {i12 : Algebra Qp K'} {i13 : Algebra K₀' K'} {i14 : IsScalarTower Qp K₀' K'}
    {B BdR : Type} {i15 : CommRing B} {i16 : CommRing BdR} {i17 : Algebra Qp B} {i18 : Algebra K₀ B} {i19 : IsScalarTower Qp K₀ B}
    {i20 : Algebra K₀' B} {i21 : IsScalarTower Qp K₀' B}
    {i22 : Algebra Qp BdR} {i23 : Algebra K₀ BdR} {i24 : Algebra K BdR} {i25 : IsScalarTower Qp K BdR}
    {i26 : IsScalarTower K₀ K BdR} {i27 : IsScalarTower Qp K₀ BdR}
    {i28 : Algebra K₀' BdR} {i29 : Algebra K' BdR} {i30 : IsScalarTower Qp K' BdR}
    {i31 : IsScalarTower K₀' K' BdR} {i32 : IsScalarTower Qp K₀' BdR}
    (PC : PotCrysData G Qp K₀ K K₀' K' B BdR)
    {LL : Type} {i33 : Field LL} {i34 : Algebra Qp LL}
    {V : Type} {i35 : AddCommGroup V} {i36 : Module LL V} {i37 : Module Qp V} {i38 : IsScalarTower Qp LL V}
end Ann
end GlobalTheory.GoodLatt


