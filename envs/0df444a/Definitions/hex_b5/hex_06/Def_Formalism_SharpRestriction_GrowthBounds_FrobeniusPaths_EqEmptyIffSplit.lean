-- Prove2me | Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:09:29.4387+00:00
-- url     : https://prove2.me/theorems/b5064888-ca8a-4377-ae73-9a6700b6e0e8
-- title:
--   Eq Empty Iff Split
-- statement:
--   Definitions and structural lemmas for Eq Empty Iff Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_87.hex_87.Thm_Bl_general_b_fact_left_further_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
namespace B2
section Sets
variable {r K : ℕ}
def Jp (J : Finset (Fin (r + K))) : Finset (Fin r) := univ.filter fun a => Fin.castAdd K a ∈ J
def Jt (J : Finset (Fin (r + K))) : Finset (Fin K) := univ.filter fun b => Fin.natAdd r b ∈ J
@[simp] lemma mem_Jp {J : Finset (Fin (r + K))} {a : Fin r} : a ∈ Jp J ↔ Fin.castAdd K a ∈ J := by simp [Jp]
@[simp] lemma mem_Jt {J : Finset (Fin (r + K))} {b : Fin K} : b ∈ Jt J ↔ Fin.natAdd r b ∈ J := by simp [Jt]
end Sets
section Orders
variable {σ : Type*} {R : Type*} [CommRing R] (wv : σ → ℕ)
def Ord (b : ℕ) (f : MvPolynomial σ R) : Prop := ∀ m, Finsupp.weight wv m < b → coeff m f = 0
def IsW (y : MvPolynomial σ R) (a : ℕ) : Prop := y = 0 ∨ ∃ v, y = X v ∧ wv v = a
variable {wv}
end Orders
section Generic
def KG {n : ℕ} {P : Type*} [CommRing P] (c : ℤ) (hs : ℕ → ℕ) (x : ℕ → Fin n → P) : ℕ → Finset (Fin n) → P
  | 0 => extOne
  | j + 1 => colStep c (hs j) (hs (j + 1)) (x j) (KG c hs x j)
section KGbasic
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}
end KGbasic
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
structure Dat (N r K : ℕ) (σ : Type*) (R : Type*) [CommRing R] (wv : σ → ℕ) where
  hs : ℕ → ℕ
  vec : ℕ → Bool
  om : ℕ → ℕ
  x : ℕ → Fin (r + K) → MvPolynomial σ R
  hxp : ∀ j a, IsW wv (x j (Fin.castAdd K a)) (if vec j then 0 else om j)
  hxt : ∀ j b, IsW wv (x j (Fin.natAdd r b)) (if vec j then om j else 0)
  hstep : ∀ j, if vec j then hs j ≤ hs (j + 1) ∧ hs (j + 1) ≤ hs j + 1 else hs (j + 1) ≤ hs j ∧ hs j ≤ hs (j + 1) + 1
  hom : ∀ i j, i < j → j < N → om j < om i
  hpos : ∀ j, j < N → 0 < om j
namespace Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)
def cost (j : ℕ) : ℕ :=
  if (d.hs j < d.hs (j + 1) ∧ r ≤ d.hs j) ∨ (d.hs (j + 1) < d.hs j ∧ d.hs j ≤ r) then d.om j else 0
def o (j : ℕ) : ℕ := ∑ i ∈ range j, d.cost i
def Kf (j : ℕ) : Finset (Fin (r + K)) → MvPolynomial σ R := KG c d.hs d.x j
def pl (j : ℕ) : Finset (Fin r) → MvPolynomial σ R :=
  KG c (fun j => min (d.hs j) r) (fun j a => d.x j (Fin.castAdd K a)) j
def tn (j : ℕ) : Finset (Fin K) → MvPolynomial σ R :=
  KG c (fun j => d.hs j - r) (fun j b => d.x j (Fin.natAdd r b)) j
end Dat
end Generic
section Heights
lemma colH_spec {n : ℕ} {mu : Fin n → ℤ} (hd : Dominant mu) (c : ℤ) (m : Fin n) : c ≤ mu m ↔ m.val < colH mu c := by
  first | exact Bl.general_b_fact_left_further.goal1 .. | (apply Bl.general_b_fact_left_further.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_left_further.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_further.goal1 <;> assumption) | (intros; apply @Bl.general_b_fact_left_further.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_further.goal1 <;> first | assumption | infer_instance)
lemma colH_strip {n : ℕ} {nu mu : Fin n → ℤ} {b : ℕ} (hn : Dominant nu) (hm : Dominant mu) (h : HStrip nu mu b)
    (c : ℤ) : colH nu c ≤ colH mu c ∧ colH mu c ≤ colH nu c + 1 := by
  constructor
  · unfold colH
    refine Finset.card_le_card fun m hm' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
    exact hm'.trans (h.1 m)
  · by_contra hcon
    have hle := colH_le mu c
    have h1 : colH nu c + 1 < n := by omega
    have h2 : c ≤ mu ⟨colH nu c + 1, h1⟩ := (colH_spec hm c _).mpr (by show colH nu c + 1 < _; omega)
    have h3 := h.2.1 ⟨colH nu c, by omega⟩ h1
    have h4 := (colH_spec hn c ⟨colH nu c, by omega⟩).mp (h2.trans h3)
    simp at h4
variable {r K : ℕ}
end Heights
section Translate
variable (R : Type*) [CommRing R] {N : ℕ}
def hsOf {n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) : ℕ := colH (mu ⟨min j N, by omega⟩) c
def xOf (N n : ℕ) (j : ℕ) (m : Fin n) : MvPolynomial (Fin N × Fin n) R := if h : j < N then X (⟨j, h⟩, m) else 0
lemma hsOf_eq {n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) (h : j < N + 1) :
    hsOf mu c j = colH (mu ⟨j, h⟩) c := by
  have : (⟨min j N, by omega⟩ : Fin (N + 1)) = ⟨j, h⟩ := Fin.ext (Nat.min_eq_left (by omega))
  rw [hsOf, this]
variable {R}
end Translate
section Final
variable (R : Type*) [CommRing R] {N r K : ℕ}
def mkDat (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hom : StrictAnti om) (hpos : ∀ i, 0 < om i)
    (P : PPath (r + K) N LL B) (c : ℤ) : Dat N r K (Fin N × Fin (r + K)) R (symWt (r := r) (K := K) LL om) where
  hs := hsOf P.mu c
  vec := fun j => if h : j < N then LL.vec ⟨j, h⟩ else true
  om := fun j => if h : j < N then om ⟨j, h⟩ else 0
  x := xOf R N (r + K)
  hxp := by
    intro j a
    by_cases h : j < N
    · refine Or.inr ⟨(⟨j, h⟩, Fin.castAdd K a), by simp [xOf, h], ?_⟩
      simp only [dif_pos h, symWt, Fin.val_castAdd]
      cases hv : LL.vec ⟨j, h⟩
      · simp
      · have := a.2
        simp
    · exact Or.inl (by simp [xOf, h])
  hxt := by
    intro j b
    by_cases h : j < N
    · refine Or.inr ⟨(⟨j, h⟩, Fin.natAdd r b), by simp [xOf, h], ?_⟩
      simp only [dif_pos h, symWt, Fin.val_natAdd]
      cases hv : LL.vec ⟨j, h⟩
      · simp
      · simp
    · exact Or.inl (by simp [xOf, h])
  hstep := by
    intro j
    by_cases h : j < N
    · rw [hsOf_eq P.mu c j (by omega), hsOf_eq P.mu c (j + 1) (by omega)]
      have hs := P.step ⟨j, h⟩
      simp only [dif_pos h]
      have e1 : (⟨j, h⟩ : Fin N).castSucc = ⟨j, by omega⟩ := rfl
      have e2 : (⟨j, h⟩ : Fin N).succ = ⟨j + 1, by omega⟩ := rfl
      rw [e1, e2] at hs
      split_ifs at hs ⊢ with hv
      · exact colH_strip (P.dom _) (P.dom _) hs c
      · exact colH_strip (P.dom _) (P.dom _) hs c
    · have : hsOf P.mu c j = hsOf P.mu c (j + 1) := by
        unfold hsOf
        have e : (⟨min j N, by omega⟩ : Fin (N + 1)) = ⟨min (j + 1) N, by omega⟩ := Fin.ext (by simp; omega)
        rw [e]
      rw [this]
      split_ifs <;> omega
  hom := by
    intro i j hij hj
    rw [dif_pos hj, dif_pos (by omega)]
    exact hom (by rw [Fin.lt_def]; exact hij)
  hpos := by
    intro j hj
    rw [dif_pos hj]; exact hpos _
end Final
end B2
end Formalism.MainNotions.LemmaBAlt


