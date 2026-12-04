-- Prove2me | solution 1 for GlobalTheory.ConjGal.dR_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:17.585524+00:00
-- url     : https://prove2.me/submissions/f1217868-4b69-49f8-a3d1-7cbae15d1b47

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbar
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbedding
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbedding
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WdConjAbove
import Theorems.hex_79.hex_45.Thm_GlobalTheory_ConjGal_cont_conj
import Theorems.hex_f5.hex_e1.Thm_GlobalTheory_ConjLocal_local_conj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_DeRhamRead_isdRW_iff_isdRAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjGal
open Formalism.BasicNotions.Loc
variable (D : D7) (T : WDTie D.nd D.naut) (W : WDSide D T) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
namespace GlobalTheory.ConjGal
theorem _root_.solution {a : ℕ} (ρ ρ' : G D.host.E D.nd.Om →* GL (Fin a) (Qbar l)) (Pm : GL (Fin a) (Qbar l))
    (hc : ∀ g, ρ' g = Pm⁻¹ * ρ g * Pm)
    (hρ : Continuous (fun g => ((ρ g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l))))
    (w : PlE D.host) (hw : w ∈ placesOver D.host.E l) :
    W.IsdRW l ι ρ' w ↔ W.IsdRW l ι ρ w := by
  have hρ' := cont_conj D l ρ ρ' Pm hc hρ
  obtain ⟨LL, Bw, hj, -⟩ := W.above l ι ρ w hw
  rw [GlobalTheory.DeRhamRead.isdRW_iff_isdRAt D T W l ι w hw _ Bw hj a ρ' hρ',
    GlobalTheory.DeRhamRead.isdRW_iff_isdRAt D T W l ι w hw _ Bw hj a ρ hρ]
  constructor
  · refine (GlobalTheory.ConjLocal.local_conj l (D.loc l) D.host.E D.nd.Om _ _ Bw a _ _ Pm fun g => ?_).1
    change ρ g = Pm * ρ' g * Pm⁻¹
    rw [hc]
    group
  · refine (GlobalTheory.ConjLocal.local_conj l (D.loc l) D.host.E D.nd.Om _ _ Bw a _ _ Pm⁻¹ fun g => ?_).1
    change ρ' g = Pm⁻¹ * ρ g * Pm⁻¹⁻¹
    rw [hc, inv_inv]
end GlobalTheory.ConjGal
