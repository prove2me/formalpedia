-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:33.642567+00:00
-- url     : https://prove2.me/submissions/932d476b-ae67-4841-b609-8926d9cbad63

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {P : LocPrime l} (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) :
    ((GK K).subtype.comp W.resΓ.ker.subtype).range = Hinf K := by
  obtain ⟨-, -, hc⟩ := GlobalTheory.Cyc.cyc_basic l P.χQ P.χQ_cyc
  have hK0 : ∀ g : ↥(GK K), (g : GQ l) ∈ (K0 K).fixingSubgroup := fun g x => g.2 ⟨x.1, x.2.1⟩
  have key : ∀ g : ↥(GK K), W.resΓ g = 1 ↔ P.χQ (g : GQ l) = 1 := by
    intro g
    have h1 := W.χΓ_res g
    rw [P.PD_χ] at h1
    constructor
    · intro hg
      rw [hg, map_one, Units.val_one, map_one] at h1
      exact Units.ext ((algebraMap ℚ_[l] ↥LL.1).injective (by rw [← h1, Units.val_one, map_one]))
    · intro hg
      rw [hg, Units.val_one, map_one] at h1
      refine W.χΓ_inj (Units.ext (Subtype.ext ?_))
      rw [map_one]
      exact h1
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    exact (hc K _ (hK0 σ)).2.2 ((key σ).1 σ.2)
  · intro hg
    have hle : K.1 ≤ Kinf K := h.2.2.1.trans (sup_le_sup_left
      (IntermediateField.adjoin.mono ℚ_[l] {x : Om l | x ^ (l ^ s) = 1}
        {x : Om l | ∃ j : ℕ, x ^ (l ^ j) = 1} fun x hx => ⟨s, hx⟩) _)
    have hgK : g ∈ GK K := fun x => hg ⟨x.1, hle x.2⟩
    exact ⟨⟨⟨g, hgK⟩, (key ⟨g, hgK⟩).2 ((hc K g (hK0 ⟨g, hgK⟩)).2.1 hg)⟩, rfl⟩
end GlobalTheory.Cyc.FontW
