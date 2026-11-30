-- Prove2me | solution 1 for LateralTheory.E.ChowCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:13:23.942523+00:00
-- url     : https://prove2.me/submissions/a564e899-a923-40cb-a57f-574d2fdd718c

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc
import Theorems.hex_13.hex_e9.Thm_LateralTheory_E_t_E2Cut_IL_pre
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
import Theorems.hex_5b.hex_95.Thm_LateralTheory_E_t_E2Cut_IT_bc
import Theorems.hex_da.hex_05.Thm_LateralTheory_E_t_E2Cut_IT_pre
import Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ChowCut
namespace LateralTheory.E.ChowCut
theorem _root_.solution (hI : Img) (hC : ChowL) (hN : Norm) : LateralTheory.E.t_E2Cut.Chow := by
  intro A _ Z X h p _ hh hZ
  obtain ⟨X₁, h₁, p₁, hX₁, hp₁, hh₁, hd₁, e⟩ := hI A h p hh hZ.1
  have := hp₁
  have := hh₁
  have := hd₁
  obtain ⟨X', π, U, s, hU, hs, hπ, hπp⟩ := hC A p₁ hX₁
  obtain ⟨_, _⟩ := (hπ.bc h₁ (IsPullback.of_hasPullback h₁ π).flip).qc
  have hU' : ((h₁ ⁻¹ᵁ U : Z.Opens) : Set Z).Nonempty := by
    obtain ⟨x, hxU, y, rfl⟩ := h₁.denseRange.inter_open_nonempty _ U.isOpen hU
    exact ⟨y, hxU⟩
  have sec : ∃ (V : Z.Opens) (t : V.toScheme ⟶ pullback h₁ π), (V : Set Z).Nonempty ∧ t ≫ pullback.fst h₁ π = V.ι :=
    ⟨h₁ ⁻¹ᵁ U, pullback.lift (h₁ ⁻¹ᵁ U).ι ((h₁ ∣_ U) ≫ s) (by rw [Category.assoc, hs, morphismRestrict_ι]), hU',
      pullback.lift_fst _ _ _⟩
  obtain ⟨Z', v, hv, hZ', hd⟩ := hN (pullback.fst h₁ π) hZ sec
  refine ⟨Z', v ≫ pullback.fst h₁ π, hZ', hd, hπ.bc h₁ (IsPullback.of_hasPullback h₁ π).flip |>.pre v hv, ?_⟩
  have : (v ≫ pullback.fst h₁ π) ≫ h ≫ p = (v ≫ pullback.snd h₁ π) ≫ π ≫ p₁ := by
    rw [← e, Category.assoc, reassoc_of% pullback.condition, Category.assoc]
  rw [this]
  exact hπp.pre _ inferInstance
end LateralTheory.E.ChowCut
