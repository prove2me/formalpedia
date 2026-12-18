-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.torsion_mem_open_shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:34:10.627504+00:00
-- url     : https://prove2.me/submissions/15260b54-d76a-4d35-aae9-54e8e33495b0

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionMemOpenShrink
import Theorems.hex_89.hex_83.Thm_GlobalTheory_GroupBplus_Aff_torsMap_left_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (B : Type) [CommRing B] [Algebra R B], ∀ (z : Tors G N B) (W : G.left.Opens) (P : PrimeSpectrum B), Set.range (torsMap (IsScalarTower.toAlgHom R B P.asIdeal.ResidueField) z).1.left ⊆ W → ∃ f : B, f ∉ P.asIdeal ∧ ∀ g : B, f ∣ g → Set.range (torsMap (IsScalarTower.toAlgHom R B (Localization.Away g)) z).1.left ⊆ W := by
  intro R _ G _ _ N B _ _ z W P h
  have hP : z.1.left P ∈ W := by
    have := h ⟨(⊥ : PrimeSpectrum P.asIdeal.ResidueField), rfl⟩
    rw [torsMap_left_apply] at this
    have e : PrimeSpectrum.comap
        ((IsScalarTower.toAlgHom R B P.asIdeal.ResidueField : B →ₐ[R] _) : B →+* P.asIdeal.ResidueField) ⊥ = P := by
      ext1
      exact Ideal.ker_algebraMap_residueField P.asIdeal
    rwa [e] at this
  have hopen : IsOpen {x : PrimeSpectrum B | z.1.left x ∈ W} := (z.1.left ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show P ∈ {x : PrimeSpectrum B | z.1.left x ∈ W} from hP) hopen
  refine ⟨f, hf, ?_⟩
  rintro g ⟨c, rfl⟩ _ ⟨x, rfl⟩
  have hx : PrimeSpectrum.comap (algebraMap B (Localization.Away (f * c))) x ∈
      (PrimeSpectrum.basicOpen (f * c) : Set (PrimeSpectrum B)) := by
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (f * c)) (f * c)]
    exact ⟨x, rfl⟩
  exact hsub (PrimeSpectrum.basicOpen_mul_le_left f c hx)
end GlobalTheory.GroupBplus.Aff
