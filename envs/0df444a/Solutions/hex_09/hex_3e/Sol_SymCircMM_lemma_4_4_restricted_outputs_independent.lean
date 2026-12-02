-- Prove2me | solution 1 for SymCircMM.lemma_4_4_restricted_outputs_independent
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:25:11.277414+00:00
-- url     : https://prove2.me/submissions/4ed5de0f-1e70-42c1-8dcb-f9118f3e2a8b

import Mathlib
import Definitions.hex_83.hex_fd.Def_SymCircMM_util
import Theorems.hex_a4.hex_c7.Thm_SymCircMM_lemma_4_3_isotypic_pairing

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymCircMM.Dev.Lem44

open SymCircMM

section General

variable {G k V W : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem equiv_apply {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (g : G) (v : V) : φ (ρ g v) = σ g (φ v) :=
  Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v

theorem irred_of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (h : ρ.IsIrreducible) : σ.IsIrreducible := by
  have := h
  have key : ∀ S : Subrepresentation σ, S = ⊥ ∨ S = ⊤ := by
    intro S
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.comap φ.toLinearEquiv.toLinearMap
        apply_mem_toSubmodule := by
          intro g v hv
          have h2 := equiv_apply φ g v
          simp only [Submodule.mem_comap] at hv ⊢
          show φ (ρ g v) ∈ S.toSubmodule
          rw [h2]
          exact S.apply_mem_toSubmodule g hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with h1 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      have h3 : T.toSubmodule = ⊥ := by rw [h1]; rfl
      change S.toSubmodule.comap φ.toLinearEquiv.toLinearMap = ⊥ at h3
      rw [← Submodule.map_comap_eq_of_surjective φ.toLinearEquiv.surjective S.toSubmodule]
      change Submodule.map φ.toLinearEquiv.toLinearMap _ = ⊥
      rw [h3]; simp
    · right
      apply Subrepresentation.toSubmodule_injective
      have h3 : T.toSubmodule = ⊤ := by rw [h1]; rfl
      change S.toSubmodule.comap φ.toLinearEquiv.toLinearMap = ⊤ at h3
      rw [← Submodule.map_comap_eq_of_surjective φ.toLinearEquiv.surjective S.toSubmodule]
      change Submodule.map φ.toLinearEquiv.toLinearMap _ = ⊤
      rw [h3, Submodule.map_top]
      exact LinearMap.range_eq_top.2 φ.toLinearEquiv.surjective
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := key }
  have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
  by_contra hcon
  push Not at hcon
  apply hn
  apply Subrepresentation.toSubmodule_injective
  ext v
  have h0 : (⊥ : Subrepresentation σ) = ⊤ := hcon _ _
  have : φ v ∈ (⊤ : Subrepresentation σ).toSubmodule := trivial
  rw [← h0] at this
  have h5 : φ v = 0 := this
  have : v = 0 := by simpa using (φ.toLinearEquiv.map_eq_zero_iff).1 h5
  simp [this]


theorem dual_irred [FiniteDimensional k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have := h
  have hnt : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim _ _
  have key : ∀ S : Subrepresentation ρ.dual, S = ⊥ ∨ S = ⊤ := by
    intro S
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.dualCoannihilator
        apply_mem_toSubmodule := by
          intro g v hv
          rw [Submodule.mem_dualCoannihilator] at hv ⊢
          intro f hf
          have := hv _ (S.apply_mem_toSubmodule g⁻¹ hf)
          simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this }
    rcases IsSimpleOrder.eq_bot_or_eq_top T with h1 | h1
    · right
      have h3 : S.toSubmodule.dualCoannihilator = ⊥ := by
        have : T.toSubmodule = ⊥ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), h3]
      simp only [Submodule.dualAnnihilator_bot]
      rfl
    · left
      have h3 : S.toSubmodule.dualCoannihilator = ⊤ := by
        have : T.toSubmodule = ⊤ := by rw [h1]; rfl
        exact this
      apply Subrepresentation.toSubmodule_injective
      ext f
      show f ∈ S.toSubmodule ↔ f ∈ (⊥ : Submodule k _)
      rw [Submodule.mem_bot]
      constructor
      · intro hf
        ext v
        have : v ∈ S.toSubmodule.dualCoannihilator := by rw [h3]; trivial
        exact (Submodule.mem_dualCoannihilator _).1 this f hf
      · rintro rfl; exact S.toSubmodule.zero_mem
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := key }
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  by_contra hcon
  push Not at hcon
  have h0 : (⊥ : Subrepresentation ρ.dual) = ⊤ := hcon _ _
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k ha
  have hfm : f ∈ (⊤ : Subrepresentation ρ.dual).toSubmodule := trivial
  rw [← h0] at hfm
  apply hf
  have : f = 0 := hfm
  rw [this]; rfl



end General

section Main

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {G : Subgroup (Equiv.Perm ι)}

theorem exists_ne_zero_mem (W : Subrepresentation (permRep F G))
    (hW : W.toRepresentation.IsIrreducible) : ∃ u ∈ W, u ≠ 0 := by
  have := hW
  by_contra hcon
  push Not at hcon
  apply (bot_ne_top : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  ext x
  constructor
  · intro hx
    trivial
  · intro _
    have := hcon x.1 x.2
    have h0 : x = 0 := Subtype.ext this
    rw [h0]
    exact Submodule.zero_mem _

end Main

end SymCircMM.Dev.Lem44

namespace SymCircMM

theorem chk_lemma_4_4_restricted_outputs_independent {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    (W W' : Subrepresentation (permRep F G)) (hW : W.toRepresentation.IsIrreducible)
    (hW' : Nonempty (W'.toRepresentation.Equiv W.toRepresentation.dual)) :
    LinearIndependent F (fun ab : ι × ι =>
      fun p : rowsIn (isotypic W) × colsIn (isotypic W') =>
        mmForm ab.1 ab.2 (p.1 : Matrix ι ι F) (p.2 : Matrix ι ι F)) := by
  obtain ⟨φ⟩ := hW'
  have hW'i : W'.toRepresentation.IsIrreducible :=
    Dev.Lem44.irred_of_equiv φ.symm (Dev.Lem44.dual_irred hW)
  obtain ⟨u, huW, hu0⟩ := Dev.Lem44.exists_ne_zero_mem W hW
  have huI : u ∈ isotypic W := by
    have : W.toSubmodule ≤ isotypic W := le_iSup₂ (f := fun (W' : Subrepresentation (permRep F G))
      (_ : Nonempty (W'.toRepresentation.Equiv W.toRepresentation)) => W'.toSubmodule) W
      ⟨Representation.Equiv.refl _⟩
    exact this huW
  obtain ⟨w, hwI, hw⟩ :=
    (lemma_4_3_isotypic_pairing G hG W W' hW hW'i).2.2 ⟨φ⟩ u huI hu0
  rw [Fintype.linearIndependent_iff]
  intro g hg a0
  obtain ⟨a, b⟩ := a0
  let E : Matrix ι ι F := Matrix.of fun i j => if i = a then u j else 0
  let Fm : Matrix ι ι F := Matrix.of fun j k => if k = b then w j else 0
  have hE : E ∈ rowsIn (isotypic W) := by
    intro i
    have : E i = if i = a then u else 0 := by
      funext j; by_cases h : i = a <;> simp [E, h]
    rw [this]
    split_ifs
    · exact huI
    · exact Submodule.zero_mem _
  have hF : Fm ∈ colsIn (isotypic W') := by
    intro k
    have : (fun j => Fm j k) = if k = b then w else 0 := by
      funext j; by_cases h : k = b <;> simp [Fm, h]
    rw [this]
    split_ifs
    · exact hwI
    · exact Submodule.zero_mem _
  have h1 := congrFun hg (⟨E, hE⟩, ⟨Fm, hF⟩)
  have hval : ∀ ab : ι × ι, mmForm ab.1 ab.2 E Fm = if ab = (a, b) then dotForm u w else 0 := by
    rintro ⟨a', b'⟩
    by_cases h1 : a' = a <;> by_cases h2 : b' = b <;>
      simp [mmForm, E, Fm, h1, h2, dotForm, Prod.ext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  simp only [hval] at h1
  rw [Finset.sum_eq_single (a, b)] at h1
  · simp only [if_true] at h1
    exact (mul_eq_zero.1 h1).resolve_right hw
  · intro ab _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_4_4_restricted_outputs_independent := @SymCircMM.chk_lemma_4_4_restricted_outputs_independent
