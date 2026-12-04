-- Prove2me | solution 1 for GlobalTheory.Pst.EnlargeCoeff.charPol_wdPst_enlarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:00.694602+00:00
-- url     : https://prove2.me/submissions/8b2c8a93-d0c3-42e9-830f-0d4821747416

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Theorems.hex_ea.hex_ea.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_smul
import Theorems.hex_d4.hex_04.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_mulVec
import Theorems.hex_bb.hex_48.Thm_GlobalTheory_Pst_EnlargeCoeff_exists_decomp
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_Pst_EnlargeCoeff_charpoly_wdRho_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_Pst_DpstMap_charPol_wdPst
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_Pst_LetterDim_finrank_wdSpace
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
namespace GlobalTheory.Pst.EnlargeCoeff
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
    [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {m : ℕ} {L₁ L₂ : FinExt l}
    (hL : L₁.1 ≤ L₂.1) (r₁ : ↥(Dec (F := E) A) →* GL (Fin m) ↥L₁.1) :
    IsPst P (Bw.repE L₁ r₁) → IsPst P (Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁)) →
    ∀ σ : ↥(Weil h), WD.charPol (wdPst P ι Bw h hj (Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁))) σ =
      WD.charPol (wdPst P ι Bw h hj (Bw.repE L₁ r₁)) σ := by
  intro hV₁ hV₂ σ
  haveI := hV₁.finite
  haveI := hV₂.finite
  obtain ⟨n, b, π, hπ, hsum⟩ := exists_decomp hL (m := m)
  have hf : ∀ g v, incV hL m (Bw.repE L₁ r₁ g v) =
      Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁) g (incV hL m v) :=
    fun g v => incV_mulVec hL _ v
  have hπ' : ∀ (j : Fin n) (g : ↥(GK Bw.Kw)) (v : Fin m → ↥L₂.1),
      π j (Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁) g v) = Bw.repE L₁ r₁ g (π j v) :=
    fun j g v => hπ j (r₁ (Bw.e.symm g) : Matrix (Fin m) (Fin m) ↥L₁.1) v
  have hdim : finrank ℂ (WDSpace P ι (Bw.repE L₁ r₁)) ≤
      finrank ℂ (WDSpace P ι (Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁))) :=
    ((GlobalTheory.Pst.LetterDim.finrank_wdSpace l P ι Bw.Kw L₁ _ _ hV₁).trans ((Module.finrank_fin_fun _).trans
      ((Module.finrank_fin_fun _).symm.trans (GlobalTheory.Pst.LetterDim.finrank_wdSpace l P ι Bw.Kw L₂ _ _ hV₂).symm))).le
  refine (DpstMap.charPol_wdPst P ι Bw h hj (Bw.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁)) hV₂ σ).trans
    (Eq.trans ?_ (DpstMap.charPol_wdPst P ι Bw h hj (Bw.repE L₁ r₁) hV₁ σ).symm)
  exact charpoly_wdRho_eq P ι Bw h hj (IntermediateField.inclusion hL).toRingHom (fun _ => rfl) hf (incV_smul hL)
    b π hπ' hsum hdim σ
end GlobalTheory.Pst.EnlargeCoeff
