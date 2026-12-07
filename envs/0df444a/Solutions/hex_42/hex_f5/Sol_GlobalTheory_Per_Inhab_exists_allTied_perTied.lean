-- Prove2me | solution 1 for GlobalTheory.Per.Inhab.exists_allTied_perTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:39.3086+00:00
-- url     : https://prove2.me/submissions/dc70f519-77bb-472d-bddd-81b3b8018d81

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrabilityStatement
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Theorems.hex_57.hex_3e.Thm_GlobalTheory_Per_Inhab_sameOffPeriods_record
import Theorems.hex_a7.hex_5a.Thm_GlobalTheory_Per_Inhab_sameTies_record
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Per.Inhab
theorem _root_.solution (D : D7) (X : ThetaX D) (P : TH.ProvA) (a : AllTied D X P) :
    ∃ (X' : ThetaX D) (a' : AllTied D X' P), Nonempty (PerTied a'.W) ∧ SameOffPeriods X X' ∧ SameTies a.W a'.W ∧
      HEq a'.kf.cpt a.kf.cpt ∧ HEq a'.kf.bas a.kf.bas ∧
      ∀ u, IsBesPos a'.W (BesselCompare.toBes (IndefiniteRowSideFullHecke.BesselData.memberDatum D u)) (X'.posSym u) :=
  ⟨record a.W, ⟨recordT a.W, a.sm, a.ty, recordW a.W, a.unr, { a.kf with }, a.phiUp, recordB a.W, a.real, a.prov⟩,
    ⟨perTied a.W⟩, sameOffPeriods_record _, sameTies_record _, .rfl, .rfl,
    fun _ => isBesPos_record a.W (isGood_member a.T) _ rfl⟩
end GlobalTheory.Per.Inhab
