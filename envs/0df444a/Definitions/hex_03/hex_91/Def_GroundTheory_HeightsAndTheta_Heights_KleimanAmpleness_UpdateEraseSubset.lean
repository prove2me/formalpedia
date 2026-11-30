-- Prove2me | Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:53:13.118775+00:00
-- url     : https://prove2.me/theorems/0391f2c6-f1dc-5f07-96dd-e7020d1890e6
-- title:
--   Update Erase Subset
-- statement:
--   Definitions and structural lemmas for Update Erase Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
section Cells
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {n : ℕ}
theorem cellD_apply_of_not (s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι n → Ω) (I : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι (n + 1))
    (hI : ¬ CellMeets y I.1) : cellD S y n s I = 0 := by
  simp only [cellD, LinearMap.pi_apply, if_neg hI, LinearMap.zero_apply]
open Classical in
theorem cellD_apply_of (s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι n → Ω) (I : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι (n + 1))
    (hI : CellMeets y I.1) :
    cellD S y n s I = ∑ k, ∑ i ∈ I.1 k,
      if h : (∀ l, (Function.update I.1 k ((I.1 k).erase i) l).Nonempty) ∧
          ∑ l, ((Function.update I.1 k ((I.1 k).erase i) l).card - 1) = n then
        ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.faceSign I.1 k i • s ⟨Function.update I.1 k ((I.1 k).erase i), h⟩
      else 0 := by
  simp only [cellD, LinearMap.pi_apply, if_pos hI, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl
omit [Fintype K] in
theorem update_erase_subset (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) (l : K) :
    Function.update I k ((I k).erase i) l ⊆ I l := by
  rcases eq_or_ne l k with rfl | h
  · rw [Function.update_self]; exact Finset.erase_subset _ _
  · rw [Function.update_of_ne h]
omit [LinearOrder K] [∀ k, LinearOrder (ι k)] in
theorem mem_cellCOf {G : (∀ k, Finset (ι k)) → Submodule S Ω} {s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι n → Ω} :
    s ∈ cellCOf S G n ↔ ∀ c, s c ∈ G c.1 := by
  simp [cellCOf, Submodule.mem_pi]
theorem cellD_mem (G : (∀ k, Finset (ι k)) → Submodule S Ω)
    (hG : ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, (I' k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets y I' → G I ≤ G I')
    {s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι n → Ω} (hs : s ∈ cellCOf S G n) : cellD S y n s ∈ cellCOf S G (n + 1) := by
  rw [mem_cellCOf] at hs ⊢
  intro I
  by_cases hI : CellMeets y I.1
  · rw [cellD_apply_of s I hI]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun i _ => ?_
    split_ifs with h
    · exact zsmul_mem (hG _ _ h.1 I.2.1 (update_erase_subset I.1 k i) hI (hs ⟨_, h⟩)) _
    · exact Submodule.zero_mem _
  · rw [cellD_apply_of_not s I hI]
    exact Submodule.zero_mem _
end Cells
section Double
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
variable (K ι Ω x) in

abbrev DoubleCech.Amb (q p : ℕ) : Type :=
  Kleiman.Cech.Cochain (fun _ : Kleiman.Chart x => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω) p
variable (F K ι Ω x) in

def DoubleCech.vert (q p : ℕ) : DoubleCech.Amb K ι Ω x q p →ₗ[F] DoubleCech.Amb K ι Ω x q (p + 1) :=
  Kleiman.Cech.d (fun _ : Kleiman.Chart x => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω) (fun _ _ _ => LinearMap.id) p
variable (F) in

def DoubleCech.horiz (y : (Σ k, ι k) → Ω) (q p : ℕ) :
    DoubleCech.Amb K ι Ω x q p →ₗ[F] DoubleCech.Amb K ι Ω x (q + 1) p :=
  Kleiman.Cech.mapC (G := fun _ : Kleiman.Chart x => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω)
    (G' := fun _ : Kleiman.Chart x => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι (q + 1) → Ω) (fun _ => cellD F y q) p
def DoubleCech.dsub (M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω) (q p : ℕ) :
    Submodule F (DoubleCech.Amb K ι Ω x q p) :=
  Kleiman.Cech.Cdeg (fun _ : Kleiman.Chart x => ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω) (fun J => cellCOf F (M J) q) p
omit [LinearOrder K] [∀ k, LinearOrder (ι k)] in
theorem DoubleCech.mem_dsub' {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω} {q p : ℕ}
    {s : DoubleCech.Amb K ι Ω x q p} : s ∈ DoubleCech.dsub M q p ↔ ∀ J, s J ∈ cellCOf F (M J.1) q := by
  simp [DoubleCech.dsub, Kleiman.Cech.Cdeg, Submodule.mem_pi]
omit [LinearOrder K] [∀ k, LinearOrder (ι k)] in
theorem DoubleCech.mem_dsub {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω} {q p : ℕ}
    {s : DoubleCech.Amb K ι Ω x q p} : s ∈ DoubleCech.dsub M q p ↔ ∀ J c, s J c ∈ M J.1 c.1 := by
  simp only [DoubleCech.mem_dsub', mem_cellCOf]
omit [LinearOrder K] [∀ k, LinearOrder (ι k)] in
theorem DoubleCech.vert_apply {q p : ℕ} (s : DoubleCech.Amb K ι Ω x q p) (J : Kleiman.Cech.Idx (Kleiman.support x) (p + 1))
    (c : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q) :
    DoubleCech.vert F K ι Ω x q p s J c =
      ∑ j : J.1.1, Kleiman.Cech.sgn J.1.1 j • s (Kleiman.Cech.face J j) c := by
  unfold DoubleCech.vert
  rw [Kleiman.Cech.d_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.id_apply]
def DoubleCech.vD (M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω)
    (hMJ : ∀ (J J' : Kleiman.Chart x) I, J.1 ⊆ J'.1 → M J I ≤ M J' I) (q p : ℕ) :
    ↥(DoubleCech.dsub M q p) →ₗ[F] ↥(DoubleCech.dsub M q (p + 1)) :=
  (DoubleCech.vert F K ι Ω x q p).restrict fun s hs => by
    rw [DoubleCech.mem_dsub] at hs ⊢
    intro J c
    rw [DoubleCech.vert_apply]
    exact Submodule.sum_mem _ fun j _ => zsmul_mem (hMJ _ _ _ (Kleiman.Cech.face_subset J j) (hs _ c)) _
def DoubleCech.hD (y : (Σ k, ι k) → Ω) (M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω)
    (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I') (q p : ℕ) :
    ↥(DoubleCech.dsub M q p) →ₗ[F] ↥(DoubleCech.dsub M (q + 1) p) :=
  (DoubleCech.horiz F y q p).restrict fun s hs => by
    rw [DoubleCech.mem_dsub'] at hs ⊢
    exact fun J => cellD_mem (M J.1) (fun I I' _ _ h h' => hMI J.1 I I' h h') (hs J)
open Classical in

def DoubleCech.aug (y : (Σ k, ι k) → Ω) (T : Kleiman.SubSystem F x Ω)
    (M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω)
    (hrow : ∀ J, CellAugExact F y (M J) ((T.sub J).restrictScalars F)) (p : ℕ) :
    Kleiman.Cech.Cochain (fun J => ↥(T.sub J)) p →ₗ[F] ↥(DoubleCech.dsub M 0 p) where
  toFun t := ⟨fun J c => if CellMeets y c.1 then (t J : Ω) else 0, by
    rw [DoubleCech.mem_dsub]
    intro J c
    split_ifs with h
    · exact (hrow J.1).1 c.1 c.2.1 h (t J).2
    · exact Submodule.zero_mem _⟩
  map_add' t t' := Subtype.ext (funext fun J => funext fun c => by by_cases h : CellMeets y c.1 <;> simp [h])
  map_smul' r t := Subtype.ext (funext fun J => funext fun c => by by_cases h : CellMeets y c.1 <;> simp [h])
def DoubleCech.colAug (y : (Σ k, ι k) → Ω) (B : (∀ k, Finset (ι k)) → Submodule F Ω)
    (M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω) (hB : ∀ I, ¬ CellMeets y I → B I = ⊥)
    (hcol0 : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → ∀ J, B I ≤ M J I) (q : ℕ) :
    ↥(cellCOf F B q) →ₗ[F] ↥(DoubleCech.dsub M q 0) where
  toFun b := ⟨fun _ c => (b : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω) c, by
    rw [DoubleCech.mem_dsub]
    intro J c
    by_cases h : CellMeets y c.1
    · exact hcol0 c.1 c.2.1 h J.1 (mem_cellCOf.1 b.2 c)
    · have hb := mem_cellCOf.1 b.2 c
      rw [hB c.1 h, Submodule.mem_bot] at hb
      rw [hb]
      exact Submodule.zero_mem _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def DoubleCech.dC (y : (Σ k, ι k) → Ω) (B : (∀ k, Finset (ι k)) → Submodule F Ω)
    (hBm : ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, (I' k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets y I' → B I ≤ B I') (q : ℕ) :
    ↥(cellCOf F B q) →ₗ[F] ↥(cellCOf F B (q + 1)) :=
  (cellD F y q).restrict fun _ hs => cellD_mem B hBm hs
end Double
section Hyps
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}
end Hyps
section Ends
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
end Ends
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


