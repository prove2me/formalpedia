-- Prove2me | solution 1 for GlobalTheory.TrIdem.isSmooth_comp_locFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:36:51.166001+00:00
-- url     : https://prove2.me/submissions/3409b29e-11e1-464f-9bc8-3b31274ae83b

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_95.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorOperatorEqOffPlaceMulAtPlaceStatement
import Definitions.hex_ee.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FixedOfForallLocalSubgroupFixedFiniteAdelicStatement
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegratedOperatorNormalizedIndicatorProdFixedStatement
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentOperatorFixSpanImagesStatement
import Definitions.hex_b5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRestrictedFiniteTensorFamilyTypeIdempotentsStatement
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GroupConvolutionNormalizedIndicatorSelfStatement
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothRepIntegratedOperatorNormalizedIndicatorFiStatement
import Definitions.hex_05.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTypeLevelFamilyIsOpenLeLatticeStabilizerStatement
import Definitions.hex_3c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTypeIwahoriMaximalCompactIdempotentFamily
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_54.hex_1a.Thm_GlobalTheory_FockCompare_RealChart_continuous_emb
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.TrIdem
noncomputable section
open GlobalTheory GlobalTheory.TrIdem
namespace GlobalTheory.TrIdem
theorem _root_.solution {D : D7} {V : HSp D} {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GfC V) W} (hσ : GlobalTheory.PRep.IsSmooth σ) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    GlobalTheory.PRep.IsSmooth (σ.comp (locFin V v)) := fun x =>
  (hσ x).preimage ((continuous_emb D.sp.cm.sig V.gram v).subtype_mk _)
end GlobalTheory.TrIdem
