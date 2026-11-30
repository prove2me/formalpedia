-- Prove2me | Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:44:26.249037+00:00
-- url     : https://prove2.me/theorems/9c995e12-85de-43bf-94cc-0ca4b3235a4f
-- title:
--   Card Eq Chain Sum
-- statement:
--   Definitions and structural lemmas for Card Eq Chain Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
section Chains
variable {N r : ℕ}
theorem strip_iff {nu mu : Fin r → ℤ} {g : ℕ} : Strip nu mu g ↔ HStrip mu nu g := by
  unfold Strip HStrip
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun a h => h2 a ⟨a.1 + 1, h⟩ rfl, ?_⟩
    rw [Finset.sum_sub_distrib]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i j hij => ?_, ?_⟩
    · have h : i.1 + 1 < r := hij ▸ j.2
      have hj : j = ⟨i.1 + 1, h⟩ := Fin.ext hij.symm
      rw [hj]; exact h2 i h
    · rw [← Finset.sum_sub_distrib]; exact h3
theorem anti_of_step {f : Fin r → ℤ} (h : ∀ (a : Fin r) (ha : a.1 + 1 < r), f ⟨a.1 + 1, ha⟩ ≤ f a) : Antitone f := by
  have H : ∀ (d a : ℕ) (ha : a < r) (hb : a + d < r), f ⟨a + d, hb⟩ ≤ f ⟨a, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha hb; exact le_rfl
    | succ d ih =>
      intro a ha hb
      exact le_trans (h ⟨a + d, by omega⟩ hb) (ih a ha (by omega))
  intro a b hab
  have hab' : a.1 ≤ b.1 := hab
  have hb : b = ⟨a.1 + (b.1 - a.1), by have := b.2; omega⟩ := Fin.ext (by simp; omega)
  rw [hb]
  exact H _ a.1 a.2 _
theorem hstrip_anti {nu mu : Fin r → ℤ} {b : ℕ} (h : HStrip nu mu b) : Antitone nu ∧ Antitone mu :=
  ⟨anti_of_step fun a ha => le_trans (h.1 _) (h.2.1 a ha), anti_of_step fun a ha => le_trans (h.2.1 a ha) (h.1 a)⟩
def pathOf (LL : ChainLetters N) (ka : Fin (N + 1) → Fin r → ℤ) (h : IsChain LL ka) :
    PPath r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg where
  mu := ka
  zero := h.1
  dom := fun i => by
    induction i using Fin.cases with
    | zero => rw [h.1]; exact fun _ _ _ => le_rfl
    | succ i =>
      have h2 := h.2 i
      by_cases hv : LL.vec i = true
      · rw [if_pos hv] at h2; exact (hstrip_anti (strip_iff.1 h2)).2
      · rw [if_neg hv] at h2; exact (hstrip_anti (strip_iff.1 h2)).1
  step := fun i => by
    have h2 := h.2 i
    by_cases hv : LL.vec i = true
    · rw [if_pos hv] at h2
      rw [if_pos (show (⟨LL.vec⟩ : Letters (Fin N)).vec i = true from hv)]; exact strip_iff.1 h2
    · rw [if_neg hv] at h2
      rw [if_neg (show ¬ (⟨LL.vec⟩ : Letters (Fin N)).vec i = true from hv)]; exact strip_iff.1 h2
end Chains
section Span
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
end Span
section A3
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
  {Lt : Letters (Fin N)} {B : Fin N → ℕ}
abbrev TIdx (r N : ℕ) (Lt : Letters (Fin N)) (B : Fin N → ℕ) :=
  {x : PPath r N Lt B × (ℤ → Finset (Fin r)) // IsSt x.1.mu x.2}
end A3
section Zero
variable {K : Type} [Field K] {N r : ℕ} [NeZero r]
end Zero
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
abbrev Tx (r : ℕ) (LL : ChainLetters N) := TIdx r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg
def psiR (R : Type) [CommRing R] (LL : ChainLetters N) (x : Tx r LL) : MvPolynomial (Fin N × Fin r) R :=
  Psi R x.1.1.mu x.1.2
def sK (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (k : Fin q) : Set (Tx r LL) :=
  {x | ((x.1.1.mu (finPos N (J k)) 0 : ℤ) : WithTop ℤ) ≤ M k}
def sAll (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) : Set (Tx r LL) :=
  {x | ∀ k, x ∈ sK LL J M k}
end Main
end Formalism.MainNotions.ColumnSystems.Pf


