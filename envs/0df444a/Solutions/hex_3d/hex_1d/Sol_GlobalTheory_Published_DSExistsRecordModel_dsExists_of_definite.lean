-- Prove2me | solution 1 for GlobalTheory.Published.DSExistsRecordModel.dsExists_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:18:39.538821+00:00
-- url     : https://prove2.me/submissions/1c1c9eb9-6b48-4a14-ac14-16a07122f40c

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Theorems.hex_e0.hex_c3.Thm_GlobalTheory_Published_DSExistsRecordModel_const_of_card
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_CompactDS_exists_isDS_const
import Theorems.hex_30.hex_64.Thm_GlobalTheory_Published_exists_frame_of_hasSignature


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsRecordModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published.DSExistsRecordModel
theorem _root_.solution (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar)
    (hd : ∀ τ, (V.sig (tauE D τ)).1 = 0 ∨ (V.sig (tauE D τ)).2 = 0) : Formalism.IndefR.Mult.DSExists V S := by
  intro hV hS
  choose lam ε hE hP hp hq using hS
  have key : ∀ τ, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H →L[ℂ] H)), IsDS (ε τ) (lam τ) σ := by
    intro τ
    obtain ⟨b, hb⟩ := const_of_card (ε τ) (by rw [hp, hq]; exact hd τ)
    rw [hb]
    exact GlobalTheory.CompactDS.exists_isDS_const _ b _ (hP τ)
  choose H i1 i2 σ hσ using key
  choose A hA hG using fun τ => exists_frame_of_hasSignature (hV (tauE D τ)) (ε τ) (hp τ) (hq τ)
  exact ⟨@Formalism.IndefR.Mult.DSModel.mk D V S H i1 i2 σ lam ε A hE hσ hA hG⟩
end GlobalTheory.Published.DSExistsRecordModel
