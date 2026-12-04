-- Prove2me | solution 1 for GlobalTheory.AuxiliarySplitPlace.exists_auxiliarySplitPlace_notMem_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:44.6038+00:00
-- url     : https://prove2.me/submissions/1c9d297d-1444-4f38-9e3b-a667ce95f448

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_66.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetAlt
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_e7.hex_48.Thm_GlobalTheory_Orb_exists_auxiliaryPlace_not_mem_finset
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram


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
open GlobalTheory GlobalTheory.AuxiliarySplitPlace
namespace GlobalTheory.AuxiliarySplitPlace
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))),
    ∃ U : AuxiliaryPlaceHermitianSpace V, U.u ∉ S := fun D V S =>
  exists_auxiliaryPlace_not_mem_finset (isCMExt_host D) (isHermND_gram V) (SelfDual.isSelfDualAt_frameLat D V) S
end GlobalTheory.AuxiliarySplitPlace
