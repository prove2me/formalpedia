-- Prove2me | Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
-- name    : Development_EtaleCohomology_EtaleSheaves_Truncation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:00.731245+00:00
-- url     : https://prove2.me/theorems/fc694cca-b684-5748-9c40-4f93c83dd789
-- title:
--   Truncation
-- statement:
--   Definitions and structural lemmas for Truncation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
namespace LateralTheory.E.TruncationInclusionIso
section Gen
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
local notation "eG" => ComplexShape.embeddingUpIntGE
abbrev sT (K : CochainComplex C ℤ) (a : ℤ) : CochainComplex C ℤ := (K.restriction (eG a)).extend (eG a)
def comp (K : CochainComplex C ℤ) (a : ℤ) {k : ℕ} {i : ℤ} (hk : (eG a).f k = i) : (sT K a).X i ⟶ K.X i :=
  ((K.restriction (eG a)).extendXIso (eG a) hk).hom ≫ (K.restrictionXIso (eG a) hk).hom
theorem comp_indep (K : CochainComplex C ℤ) (a : ℤ) {k k' : ℕ} {i : ℤ} (hk : (eG a).f k = i)
    (hk' : (eG a).f k' = i) : comp K a hk = comp K a hk' := by
  obtain rfl : k = k' := (eG a).injective_f (hk.trans hk'.symm)
  rfl
theorem sq (K : CochainComplex C ℤ) (a : ℤ) {k : ℕ} {i j : ℤ} (hi : (eG a).f k = i) (hj : (eG a).f (k + 1) = j) :
    comp K a hi ≫ K.d i j = (sT K a).d i j ≫ comp K a hj := by
  rw [HomologicalComplex.extend_d_eq _ _ hi hj, HomologicalComplex.restriction_d_eq _ _ hi hj]
  simp only [comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
theorem le_of_f {a : ℤ} {k : ℕ} {i : ℤ} (hk : (eG a).f k = i) : a ≤ i := by
  change a + (k : ℤ) = i at hk; omega
theorem f_toNat {a i : ℤ} (h : a ≤ i) : (eG a).f (i - a).toNat = i := by
  change a + ((i - a).toNat : ℤ) = i; omega
theorem zero_below (K : CochainComplex C ℤ) {a i : ℤ} (h : i < a) : IsZero ((sT K a).X i) :=
  HomologicalComplex.isZero_extend_X _ _ i (fun _ hk => by have := le_of_f hk; omega)
def ιT (K : CochainComplex C ℤ) (a : ℤ) : sT K a ⟶ K where
  f i := if h : a ≤ i then comp K a (f_toNat h) else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases h : a ≤ i
    · rw [dif_pos h, dif_pos (by omega)]
      have hj : (eG a).f ((i - a).toNat + 1) = j := by
        change a + (((i - a).toNat + 1 : ℕ) : ℤ) = j; push_cast; omega
      rw [sq K a (f_toNat h) hj]
      congr 1
      apply comp_indep
    · exact (zero_below K (by omega)).eq_of_src _ _
instance (K : CochainComplex C ℤ) (a : ℤ) {k : ℕ} {i : ℤ} (hk : (eG a).f k = i) : IsIso (comp K a hk) := by
  dsimp only [comp]; infer_instance
def sTMap {K L : CochainComplex C ℤ} (f : K ⟶ L) (a : ℤ) : sT K a ⟶ sT L a :=
  HomologicalComplex.extendMap (HomologicalComplex.restrictionMap f (eG a)) (eG a)
end Gen
def TruncData' : Prop := ∀ (R : Type) [CommRing R] {K L : Cx R} (f : K ⟶ L) (n : ℤ),
  (∀ i : ℤ, 0 < i → IsZero (K.X i) ∧ IsZero (L.X i)) →
  ∃ (P : ℕ) (K' L' : Cx R) (f' : K' ⟶ L') (g : K' ⟶ K) (h : L' ⟶ L),
    (∀ i : ℤ, (0 < i ∨ i < -(P : ℤ)) → IsZero (K'.X i) ∧ IsZero (L'.X i)) ∧ f' ≫ h = g ≫ f ∧
    (∀ p : ℤ, -(n + 1) ≤ p → IsIso (g.f p) ∧ IsIso (h.f p)) ∧
    (∀ p : ℤ, p < -(n + 1) → IsZero (K'.X p) ∧ IsZero (L'.X p))
variable (R : Type) [CommRing R] (F : Shv R)
end LateralTheory.E.TruncationInclusionIso


