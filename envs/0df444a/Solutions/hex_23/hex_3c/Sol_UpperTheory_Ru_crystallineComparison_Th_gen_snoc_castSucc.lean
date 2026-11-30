-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.Th.gen_snoc_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:18.217573+00:00
-- url     : https://prove2.me/submissions/918c6ff6-642b-4c69-a75d-4a0993bac212

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
import Theorems.hex_ca.hex_3c.Thm_UpperTheory_Ru_crystallineComparison_Th_sigma_chain_eq
import Theorems.hex_4e.hex_fa.Thm_UpperTheory_Ru_crystallineComparison_Th_face_snoc_castSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
namespace UpperTheory.Ru.crystallineComparison.Th
section Snoc
variable {E : Type*} [Category E] {m : ℕ} (s : ComposableArrows E m) {X : E} (a : s.obj (Fin.last m) ⟶ X)
end Snoc
section Chains
variable {E : Type*} [Category E]
variable {m : ℕ} (s : ComposableArrows E m) {X : E} (a : s.obj (Fin.last m) ⟶ X)
end Chains
section Face
variable {E : Type*} [Category E] {m : ℕ} (s : ComposableArrows E (m + 1)) {X : E} (a : s.obj (Fin.last (m + 1)) ⟶ X)
private theorem sa_ge (i : Fin (m + 2)) (p : Fin (m + 2)) (hp : ¬ (p : ℕ) < m + 1) :
    ¬ ((i.castSucc.succAbove p : Fin (m + 3)) : ℕ) < m + 2 := by
  have h1 : (p : ℕ) = m + 1 := by omega
  have h2 := i.2
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp <;> omega
end Face
end UpperTheory.Ru.crystallineComparison.Th
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {E : Type*} [Category E] {m : ℕ} (s : ComposableArrows E (m + 1)) {X : E} (a : s.obj (Fin.last (m + 1)) ⟶ X)
namespace UpperTheory.Ru.crystallineComparison.Th
theorem _root_.solution (i : Fin (m + 2)) :
    (⟨face i.castSucc (snoc s a), toLast i.castSucc (snoc s a) ≫ snε s a⟩ :
      Σ t : ComposableArrows E (m + 1), t.obj (Fin.last (m + 1)) ⟶ X) =
      ⟨snoc (face i s) (toLast i s ≫ a), snε _ _⟩ := by
  refine sigma_chain_eq (face_snoc_castSucc s a i) ?_
  have h0 : ¬ ((i.castSucc.succAbove (Fin.last (m + 1)) : Fin (m + 3)) : ℕ) < m + 2 := sa_ge i _ (by simp)
  have e : toLast i.castSucc (snoc s a) = eqToHom ((snObj_ge s X h0).trans (snObj_ge s X (by simp)).symm) :=
    snMap_top s a (Fin.le_last _) (by simp) h0
  rw [e]
  simp [snε]
end UpperTheory.Ru.crystallineComparison.Th
