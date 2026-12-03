-- Prove2me | Definitions.hex_b1.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Assembly
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Assembly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T02:55:11.388527+00:00
-- url     : https://prove2.me/theorems/b1b6bcb1-7cb5-51f5-a3f1-044d63b9e41c
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/Assembly.lean

import Mathlib
import Definitions.hex_18.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Assembly
import Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
import Definitions.hex_a9.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSIndex
import Definitions.hex_04.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSValue
import Definitions.hex_42.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSContinuousFrame
import Definitions.hex_65.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSNormConj
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat
import Definitions.hex_44.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNReduced
import Definitions.hex_27.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSFullSupport
import Definitions.hex_fe.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSConjInvariant
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
import Definitions.hex_5e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
import Definitions.hex_7c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PSupMonomial
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_88.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_FractionContinuous_proof_b12fe639d2c8
import Theorems.hex_24.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_GermFraction_proof_3086be6fe279
import Theorems.hex_3e.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_LocalLift_proof_ed5c2b1ef5b2
import Theorems.hex_40.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_ProjPointContinuous_proof_37628a54b5d1
import Theorems.hex_86.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_ComplexMetric_RegularContinuous_proof_05977131be07
import Theorems.hex_34.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSConjInvariant_proof_03b3c825cadc
import Theorems.hex_14.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSCoord_proof_39786e4a9a85
import Theorems.hex_3b.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSNormConj_proof_34aa33aa530b
import Theorems.hex_97.hex_21.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSValue_proof_c302390fdf9e
import Theorems.hex_71.hex_55.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_proof_9c6394472ba6
import Theorems.hex_ab.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_MonomialBasis_proof_cf2911d09465
import Theorems.hex_77.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PNFlat_proof_57389b9aa689
import Theorems.hex_1a.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PNReduced_proof_98c0ae5d79d8
import Theorems.hex_8c.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c
import Theorems.hex_ab.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_proof_31e0f1f8230c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MeasureTheory NumberField
  GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
namespace SectionsLatticeFS
theorem FSCoord.full : FSCoord.Statement.{u} := FSCoord.proof
theorem FSIndex.full : FSIndex.Statement.{u} := FSIndex.proof FSCoord.full
theorem FSValue.full : FSValue.Statement.{u} := FSValue.proof FSCoord.full
theorem FSContinuousFrame.full : FSContinuousFrame.Statement.{u} :=
  FSContinuousFrame.proof FSIndex.full ComplexMetric.RegularContinuous.full
theorem FSNormConj.full : FSNormConj.Statement.{u} := FSNormConj.proof FSIndex.full
theorem PNFlat.full : PNFlat.Statement.{u} := PNFlat.proof
theorem PNReduced.full : PNReduced.Statement.{u} := PNReduced.proof
theorem FSFullSupport.full : FSFullSupport.Statement := FSFullSupport.proof
theorem FSConjInvariant.full : FSConjInvariant.Statement := FSConjInvariant.proof
theorem PolySections.full : PolySections.Statement.{u} := PolySections.proof
theorem MonomialBasis.full : MonomialBasis.Statement.{u} := MonomialBasis.proof PolySections.full
theorem SupMonomial.full : SupMonomial.Statement := SupMonomial.proof FSValue.full
theorem L2MonomialOrthogonality.full : L2MonomialOrthogonality.Statement := L2MonomialOrthogonality.proof FSCoord.full FSIndex.full
end SectionsLatticeFS
namespace ProjScheme
open SectionsLatticeFS
def fsBundleFull {A : Type u} [CommRing A] {N : ℕ} (n : ℕ) : (self A N).HermitianLineBundle :=
  fsBundle FSContinuousFrame.full FSNormConj.full n
def fsPointMeasuresFull (K : Type) [Field K] [NumberField K] (N : ℕ) : (self (𝓞 K) N).PointMeasures :=
  fsPointMeasures K N FSFullSupport.full FSConjInvariant.full
example : (self (𝓞 ℚ) 1).HermitianLineBundle := fsBundleFull 1
example : (self (𝓞 ℚ) 1).PointMeasures := fsPointMeasuresFull ℚ 1
end ProjScheme
end
end GroundTheory.Heights₂.Heights


