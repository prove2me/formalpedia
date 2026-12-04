-- Prove2me | Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- name    : Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:36.756918+00:00
-- url     : https://prove2.me/theorems/45cc0b8f-6871-5987-bd1a-eb5f819eb67b
-- title:
--   Invariant Subspace Nonzero XOf Regular
-- statement:
--   Definitions and structural lemmas for Invariant Subspace Nonzero XOf Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section Idem
variable {K : Type} [Field K] {A : Type} [Group A] {M : Type} [Group M] [Fintype M]
def v0eZ (j : M →* A) (ε : M →* Kˣ) : MonoidAlgebra K A :=
  ∑ ζ : M, MonoidAlgebra.single (j ζ) ((Fintype.card M : K)⁻¹ * (((ε ζ)⁻¹ : Kˣ) : K))
end Idem
section Gen
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) {A : Type} [Group A] [Fintype A]
  (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
  {M : Type} [Group M] [Fintype M] (j : M →* A) (ε : M →* X.Kˣ)
end Gen
section StabComb
variable (κ : Type) [CommRing κ] {n : ℕ}
def v0N (r : ℕ) (c : Fin n → κ) : Matrix (Fin n) (Fin n) κ :=
  Matrix.of fun a b => if r ≤ a.val ∧ b.val < r then c b else 0
theorem nilpotentBlock_apply (r : ℕ) (c : Fin n → κ) (a b : Fin n) : v0N κ r c a b = if r ≤ a.val ∧ b.val < r then c b else 0 := rfl
theorem nilpotentBlock_sq_eq_zero (r : ℕ) (c : Fin n → κ) : v0N κ r c * v0N κ r c = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [nilpotentBlock_apply, nilpotentBlock_apply]
  by_cases h1 : r ≤ a.val ∧ x.val < r
  · by_cases h2 : r ≤ x.val ∧ b.val < r
    · exact absurd h2.1 (Nat.not_le.mpr h1.2)
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]
def v0A (r : ℕ) (c : Fin n → κ) : GL (Fin n) κ where
  val := 1 + v0N κ r c
  inv := 1 - v0N κ r c
  val_inv := by
    have : (1 + v0N κ r c) * (1 - v0N κ r c) = 1 - v0N κ r c * v0N κ r c := by noncomm_ring
    rw [this, nilpotentBlock_sq_eq_zero, sub_zero]
  inv_val := by
    have : (1 - v0N κ r c) * (1 + v0N κ r c) = 1 - v0N κ r c * v0N κ r c := by noncomm_ring
    rw [this, nilpotentBlock_sq_eq_zero, sub_zero]
variable {κ}
end StabComb
section Stab
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Stab
section StabPt
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
open Classical in

def v0Fr (pos : Equiv.Perm (Fin n)) (r : ℕ) (c : Fin n → 𝓞 X.E) (w1 : SG) : GLG X.E n SG := fun w =>
  if w = w1 then (v0A _ r fun b => Ideal.Quotient.mk w.1.asIdeal (c b))⁻¹ * permGL _ pos⁻¹ else permGL _ pos⁻¹
end StabPt
section Scal
variable {E : Type} [Field E] [NumberField E]
noncomputable instance unitTorsionFintype : Fintype (NumberField.Units.torsion E) := Fintype.ofFinite _
def unitsReductionAtPlace (w : HeightOneSpectrum (𝓞 E)) : (𝓞 E)ˣ →* (𝓞 E ⧸ w.asIdeal)ˣ :=
  Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom
def diagonalUnitsHom (κ : Type) [CommRing κ] (n : ℕ) : (Fin n → κˣ) →* GL (Fin n) κ :=
  (Units.map (Matrix.diagonalRingHom (Fin n) κ).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom
theorem v0diag_val (κ : Type) [CommRing κ] (n : ℕ) (u : Fin n → κˣ) :
    ((diagonalUnitsHom κ n u : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ) = Matrix.diagonal fun i => ((u i : κˣ) : κ) := rfl
theorem v0diag_mem_btG (κ : Type) [CommRing κ] (n : ℕ) (β : ℕ → ℕ) (u : Fin n → κˣ) : diagonalUnitsHom κ n u ∈ btG n κ β := by
  refine mem_btG.mpr fun i j hij => ?_
  rw [v0diag_val, Matrix.diagonal_apply_ne]
  rintro rfl
  exact lt_irrefl _ hij
def v0Z (V : Finset (HeightOneSpectrum (𝓞 E))) (r : ℕ) : NumberField.Units.torsion E →* G0 E V r :=
  MonoidHom.pi fun w => (diagonalUnitsHom _ r).comp (MonoidHom.pi fun _ : Fin r => (unitsReductionAtPlace w.1).comp (NumberField.Units.torsion E).subtype)
open Classical in

def v0kG (n : ℕ) (SG V : Finset (HeightOneSpectrum (𝓞 E))) (r : ℕ) : NumberField.Units.torsion E →* GLG E n SG :=
  MonoidHom.pi fun w => (diagonalUnitsHom _ n).comp (MonoidHom.pi fun i : Fin n =>
    if w.1 ∈ V ∧ i.val < r then 1 else (unitsReductionAtPlace w.1).comp (NumberField.Units.torsion E).subtype)
open Classical in
theorem torsionLevelElement_apply (n : ℕ) (SG V : Finset (HeightOneSpectrum (𝓞 E))) (r : ℕ) (ζ : NumberField.Units.torsion E) (w : SG) (i j : Fin n) :
    Units.val (v0kG n SG V r ζ w) i j =
      if i = j then (if w.1 ∈ V ∧ i.val < r then 1 else Ideal.Quotient.mk w.1.asIdeal ((ζ : (𝓞 E)ˣ) : 𝓞 E)) else 0 := by
  show Units.val (diagonalUnitsHom (𝓞 E ⧸ w.1.asIdeal) n _) i j = _
  rw [v0diag_val, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hc : w.1 ∈ V ∧ i.val < r
    · simp [hc]
    · simp [hc, unitsReductionAtPlace]
  · simp [hij]
end Scal
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical in

theorem torsionLevelElement_mem_X (ζ : NumberField.Units.torsion X.E) :
    v0kG (R.N R.m - 1) (rowSG Pr sel mu) Pr.vGs R.r ζ ∈ (rowTyKK Ch sel mu).inv.grp := by
  intro w _
  show _ ∈ (rowTyKK Ch sel mu w).H
  by_cases h : w.1 ∈ Pr.vGs
  · rw [rowTyKK, LevFam.glue_of_mem _ _ w h]
    show _ ∈ HK (R.N R.m - 1) _ R.r (List.replicate R.m R.t)
    refine mem_HK.mpr ⟨v0diag_mem_btG _ _ _ _, fun i i' hi hi' => ?_⟩
    rw [torsionLevelElement_apply]
    by_cases hij : i = i'
    · subst hij
      simp [h, hi]
    · rw [if_neg hij, Matrix.one_apply_ne hij]
  · rw [rowTyKK, LevFam.glue_of_not _ _ w h]
    exact v0diag_mem_btG _ _ _ _
def v0kX : NumberField.Units.torsion X.E →* ↥(rowTyKK Ch sel mu).inv.grp :=
  (v0kG (R.N R.m - 1) (rowSG Pr sel mu) Pr.vGs R.r).codRestrict _ (torsionLevelElement_mem_X Ch sel mu)
def v0cX : NumberField.Units.torsion X.E →* X.Kˣ :=
  ∏ τ : X.Tau, (zpowGroupHom (∑ i, (W.sgTrue τ).w i)).comp
    ((Units.map (X.emb τ).toMonoidHom).comp ((Units.map (algebraMap (𝓞 X.E) X.E).toMonoidHom).comp (NumberField.Units.torsion X.E).subtype))
def torsionScalarCharacterAtBase : NumberField.Units.torsion X.E →* X.Kˣ :=
  ((rowTyKK Ch sel mu).inv.chr.comp (v0kX Ch sel mu)) * v0cX W
def RegModZX : Prop :=
  ∀ a : MonoidAlgebra X.K (G0 X.E Pr.vGs R.r),
    a * v0eZ (v0Z Pr.vGs R.r) (torsionScalarCharacterAtBase W Ch sel mu) ≠ 0 → (g0HatRepEqFunX W Ch sel mu).asAlgebraHom a ≠ 0
def InvariantSubspaceNonzeroAtBase (Xg : Finset (G0 X.E Pr.vGs R.r → X.K)) (P : LevFam X.E X.K R.r Pr.vGs) : Prop :=
  goodAt Xg P.grp P.chr * v0eZ (v0Z Pr.vGs R.r) (torsionScalarCharacterAtBase W Ch sel mu) ≠ 0 → V0X W Ch sel mu Xg P ≠ ⊥
open Classical in

theorem torsionLevelElement_mem_V (j : ℕ) (ζ : NumberField.Units.torsion X.E) :
    v0kG R.nV (rowSG Pr sel mu) Pr.vGs R.r ζ ∈ (mtTyKK Ch sel mu j).inv.grp := by
  intro w _
  show _ ∈ (mtTyKK Ch sel mu j w).H
  by_cases h : w.1 ∈ Pr.vGs
  · rw [mtTyKK, LevFam.glue_of_mem _ _ w h]
    show _ ∈ HK R.nV _ R.r [R.t]
    refine mem_HK.mpr ⟨v0diag_mem_btG _ _ _ _, fun i i' hi hi' => ?_⟩
    rw [torsionLevelElement_apply]
    by_cases hij : i = i'
    · subst hij
      simp [h, hi]
    · rw [if_neg hij, Matrix.one_apply_ne hij]
  · rw [mtTyKK, LevFam.glue_of_not _ _ w h]
    exact v0diag_mem_btG _ _ _ _
def v0kV (j : ℕ) : NumberField.Units.torsion X.E →* ↥(mtTyKK Ch sel mu j).inv.grp :=
  (v0kG R.nV (rowSG Pr sel mu) Pr.vGs R.r).codRestrict _ (torsionLevelElement_mem_V Ch sel mu j)
def v0cV (j : ℕ) : NumberField.Units.torsion X.E →* X.Kˣ :=
  ∏ τ : X.Tau, (zpowGroupHom (-∑ i, (W.lamV j τ).w i)).comp
    ((Units.map (X.emb τ).toMonoidHom).comp ((Units.map (algebraMap (𝓞 X.E) X.E).toMonoidHom).comp (NumberField.Units.torsion X.E).subtype))
def torsionScalarCharacterAtLevel (j : ℕ) : NumberField.Units.torsion X.E →* X.Kˣ :=
  ((mtTyKK Ch sel mu j).inv.chr.comp (v0kV Ch sel mu j)) * v0cV W j
def RegModZV (j : ℕ) : Prop :=
  ∀ a : MonoidAlgebra X.K (G0 X.E Pr.vGs R.r),
    a * v0eZ (v0Z Pr.vGs R.r) (torsionScalarCharacterAtLevel W Ch sel mu j) ≠ 0 → (unipotentRightActionFormsV W Ch sel mu j).asAlgebraHom a ≠ 0
def InvariantSubspaceNonzeroAtLevel (j : ℕ) (Xg : Finset (G0 X.E Pr.vGs R.r → X.K)) (P : LevFam X.E X.K R.r Pr.vGs) : Prop :=
  goodAt Xg P.grp P.chr⁻¹ * v0eZ (v0Z Pr.vGs R.r) (torsionScalarCharacterAtLevel W Ch sel mu j) ≠ 0 → invariantSubspaceOfForms W Ch sel mu j Xg P ≠ ⊥
end Rows
section ScalAct
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem torsion_normOne (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (ζ : NumberField.Units.torsion E) :
    star ((((ζ : (𝓞 E)ˣ) : 𝓞 E)) : E) * ((((ζ : (𝓞 E)ˣ) : 𝓞 E)) : E) = 1 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace E))
  have h1 := (NumberField.Units.mem_torsion E).mp ζ.2 w
  rw [← NumberField.InfinitePlace.norm_embedding_eq] at h1
  apply w.embedding.injective
  rw [map_mul, hconj, map_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
  norm_num
def v0uE (ζ : NumberField.Units.torsion E) : Eˣ := Units.map (algebraMap (𝓞 E) E).toMonoidHom (ζ : (𝓞 E)ˣ)
theorem torsionUnit_val (ζ : NumberField.Units.torsion E) : ((v0uE ζ : Eˣ) : E) = algebraMap (𝓞 E) E ((ζ : (𝓞 E)ˣ) : 𝓞 E) := rfl
def v0sc (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (n : ℕ)
    (ζ : NumberField.Units.torsion E) : UF E n :=
  ⟨LinearEquiv.smulOfUnit (v0uE ζ), fun x y => by
    have hu := torsion_normOne hconj ζ
    show hStd E n ((v0uE ζ : Eˣ) • x) ((v0uE ζ : Eˣ) • y) = hStd E n x y
    rw [hStd_apply, hStd_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, star_mul', torsionUnit_val]
    linear_combination (star (x i) * y i) * hu⟩
end ScalAct
section RhoScal
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end RhoScal
section RhoScal2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
end RhoScal2
section RowsScal
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end RowsScal
section LamKEv
end LamKEv
section RowsMain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end RowsMain
section RowsMainV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end RowsMainV
section Card
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Card
section RowsCard
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end RowsCard
section NotFaithful
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
def v0m1 (E : Type) [Field E] [NumberField E] : NumberField.Units.torsion E :=
  ⟨-1, (CommGroup.mem_torsion _).mpr ((isOfFinOrder_iff_pow_eq_one).mpr ⟨2, two_pos, by simp⟩)⟩
end NotFaithful
end Formalism.L2.Col


