-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_gen_mem_a01e3cb616be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:22:15.27567+00:00
-- url     : https://prove2.me/submissions/9ff15ffc-c6e3-4f97-bd4a-41092a05ecf0

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_37.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_add_same_3ff85b175c6d
import Theorems.hex_89.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (c : Unit → ℤ) (hc : 0 ≤ c ()) (m : QM S) (t : KH.cellMon S c01.1) (a : Unit → ℕ)
    (ht : IsMultiHomog (t : MRingOver S L) a)
    (hm : m ∈ KH.quotPart S (⊥ : Ideal (MRingOver S L)) (c + fun k => (a k : ℤ))) :
    LocalizedModule.mk m t ∈ cobAt S c := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h10 : (1 : MRingOver S L) = 0 := by rw [← C_1, Subsingleton.elim (1 : S) 0, C_0]
    have : m = 0 := by rw [← one_smul (MRingOver S L) m, h10, zero_smul]
    rw [this, LocalizedModule.zero_mk]
    exact zero_mem _
  obtain ⟨i, j, hij⟩ : ∃ i j : ℕ, Xc S 0 ^ i * Xc S 1 ^ j = t.1 := by
    have hset : {f | ∃ k, ∃ i ∈ c01.1 k, f = (X ⟨k, i⟩ : MRingOver S L)} = {Xc S 0, Xc S 1} := by
      ext f
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, i, -, rfl⟩
        cases k
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(), 0, Finset.mem_univ _, rfl⟩
        · exact ⟨(), 1, Finset.mem_univ _, rfl⟩
    have h2 : (t : MRingOver S L) ∈ Submonoid.closure ({Xc S 0, Xc S 1} : Set (MRingOver S L)) := hset ▸ t.2
    exact (Submonoid.mem_closure_pair _ _ _).mp h2
  obtain ⟨t, ht'⟩ := t
  simp only at hij ht
  subst hij
  have ha : a () = i + j := by
    have hmon : Xc S 0 ^ i * Xc S 1 ^ j =
        monomial (Finsupp.single ⟨(), 0⟩ i + Finsupp.single ⟨(), 1⟩ j) (1 : S) := by
      rw [Xc, Xc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    have hmem : Finsupp.single ⟨(), 0⟩ i + Finsupp.single ⟨(), 1⟩ j ∈ (Xc S 0 ^ i * Xc S 1 ^ j).support := by
      rw [hmon, support_monomial, if_neg one_ne_zero]
      exact Finset.mem_singleton_self _
    have := ht _ hmem ()
    rw [← this, show ∀ μ : (Σ _ : Unit, Fin 2) →₀ ℕ, ∑ x : Fin 2, μ ⟨(), x⟩ = μ ⟨(), 0⟩ + μ ⟨(), 1⟩ from
      fun μ => Fin.sum_univ_two _]
    simp
  have hdeg : (fun k => ((c + fun k => (a k : ℤ)) k).toNat) = fun _ => (c ()).toNat + (i + j) := by
    funext k
    cases k
    show (c () + (a () : ℤ)).toNat = _
    rw [ha]
    omega
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    rw [hdeg] at hp
    exact poly_mem c hc i j p hp ht'
  | zero =>
    rw [LocalizedModule.zero_mk]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [mk_add_same]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [← LocalizedModule.smul'_mk]
    exact Submodule.smul_mem _ r hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
