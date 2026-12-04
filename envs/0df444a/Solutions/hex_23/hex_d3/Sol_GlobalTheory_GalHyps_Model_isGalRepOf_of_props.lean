-- Prove2me | solution 1 for GlobalTheory.GalHyps.Model.isGalRepOf_of_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:23.594178+00:00
-- url     : https://prove2.me/submissions/96818dc7-ecf4-4b72-90c4-2ff43205a1b0

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Definitions.hex_40.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsPolarizedOne_b0da6ee50de5d1d5
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1c.hex_c0.Thm_GlobalTheory_CuspRep_ParLaws_hasInfChar_infChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_09.hex_25.Thm_GlobalTheory_TheRec_RecUnique_isTheRec_of_isRec
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_WeilDeligne_isWDOf_wdOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalHyps GlobalTheory.GalHyps.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
variable {π : CuspSub E a} {χ : HChar (maximalRealSubfield E)} {ι : Qbar l ≃+* ℂ}
  {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ} {HT : (E →+* Qbar l) → Multiset ℤ}
namespace GlobalTheory.GalHyps.Model
theorem _root_.solution (hu : RecUnique) (hμ : ∃ μ : G (maximalRealSubfield E) Ω →* (Qbar l)ˣ, IsLAdicCharOf ι χ μ)
    (H : Props π χ ι r wt HT) : IsGalRepOf π χ ι r wt HT :=
  have hc : Continuous fun g => (r g : Matrix (Fin a) (Fin a) (Qbar l)) := Units.continuous_val.comp H.cont
  { cont := H.cont
    ss := H.ss
    pol := let ⟨μ, h⟩ := hμ; ⟨μ, h, H.pol μ h⟩
    away := fun w hl A h rc hrc σ hσ => H.away w hl A h rc (hu.isTheRec_of_isRec hrc) σ hσ ▸ isWDOf_wdOf hl ι hc
    pure := fun w hl A h => ⟨_, isWDOf_wdOf hl ι hc, H.pure w hl A h⟩
    weights := fun τ => H.weights τ _ (by exact GlobalTheory.CuspRep.ParLaws.hasInfChar_infChar (CG.mk π) _)
    weights_conj := H.weights_conj
    above := fun P AI T w A h O _ _ _ Bw hj =>
      have K := H.above P AI T w A h O Bw hj
      ⟨K.deRham, K.jumps, fun σ hσ hI => ⟨(K.iwahori σ hσ hI).1,
        fun rc hrc => (K.iwahori σ hσ hI).2 rc (hu.isTheRec_of_isRec hrc)⟩, K.crys⟩ }
end GlobalTheory.GalHyps.Model
