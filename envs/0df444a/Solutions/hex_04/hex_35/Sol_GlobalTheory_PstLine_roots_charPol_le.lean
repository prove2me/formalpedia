-- Prove2me | solution 1 for GlobalTheory.PstLine.roots_charPol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:18.841688+00:00
-- url     : https://prove2.me/submissions/195f266b-e013-4565-afca-cdc82a0ba38d

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
import Theorems.hex_9a.hex_6b.Thm_GlobalTheory_PstLine_charPol_wdPst
import Theorems.hex_f1.hex_56.Thm_GlobalTheory_PstLine_exists_decomp
import Theorems.hex_61.hex_13.Thm_GlobalTheory_PstLine_exists_common
import Theorems.hex_b3.hex_9d.Thm_GlobalTheory_PstLine_roots_le_of_decomp
import Theorems.hex_64.hex_ed.Thm_GlobalTheory_PstLine_stable_of_models
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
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
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
namespace GlobalTheory.PstLine
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
    [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {a : ℕ}
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (c : ↥(Dec (F := E) A) →* GL (Fin 1) (Om l)),
    IsPstAt P Bw r → IsPstAt P Bw c → ∀ v : Fin a → Om l, v ≠ 0 →
    (∀ g, (r g : Matrix (Fin a) (Fin a) (Om l)).mulVec v = (c g : Matrix (Fin 1) (Fin 1) (Om l)) 0 0 • v) →
    ∀ σ : ↥(Weil h), (WD.charPol (wdAt P ι Bw h hj c) σ).roots ≤ (WD.charPol (wdAt P ι Bw h hj r) σ).roots := by
  intro l _ P ι E Ω _ _ _ _ _ A w O _ _ _ Bw h hj a r c hr hc v hv hvec σ
  obtain ⟨L₂, r₂, hm₂, hp₂, e₂⟩ := wdAt_of_isPstAt ι Bw h hj hr
  obtain ⟨L₁, c₁, hm₁, hp₁, e₁⟩ := wdAt_of_isPstAt ι Bw h hj hc
  obtain ⟨L, hL₁, hL₂, hvL⟩ := exists_common L₁ L₂ v
  have f₁ := hp₁.finite
  have f₂ := hp₂.finite
  have t₁ : WD.charPol (wdAt P ι Bw h hj c) σ = (wdRho P ι Bw h hj (Bw.repE L₁ c₁) σ).charpoly :=
    (congrArg (fun x => WD.charPol x σ) e₁).trans (charPol_wdPst P ι Bw h hj hp₁ σ)
  have t₂ : WD.charPol (wdAt P ι Bw h hj r) σ = (wdRho P ι Bw h hj (Bw.repE L₂ r₂) σ).charpoly :=
    (congrArg (fun x => WD.charPol x σ) e₂).trans (charPol_wdPst P ι Bw h hj hp₂ σ)
  have key : (wdRho P ι Bw h hj (Bw.repE L₁ c₁) σ).charpoly.roots ≤
      (wdRho P ι Bw h hj (Bw.repE L₂ r₂) σ).charpoly.roots :=
    Exists.elim (exists_decomp Bw hL₂ a r₂) fun n d => Exists.elim d fun e d => Exists.elim d fun B d =>
      roots_le_of_decomp P ι Bw h hj hL₁ hL₂ r₂ c₁ hp₁ (fun j => ⟨v j, hvL j⟩)
        (fun h0 => hv (funext fun j => congrArg Subtype.val (congrFun h0 j)))
        (stable_of_models hL₁ hL₂ hm₂ hm₁ hvL hvec) σ d.1 d.2
  exact (congrArg Polynomial.roots t₁).le.trans (key.trans (congrArg Polynomial.roots t₂).ge)
end GlobalTheory.PstLine
