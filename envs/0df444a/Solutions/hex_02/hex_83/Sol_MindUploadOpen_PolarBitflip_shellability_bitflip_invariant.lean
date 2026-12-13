-- Prove2me | solution 1 for MindUploadOpen.PolarBitflip.shellability_bitflip_invariant
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T11:06:54.233619+00:00
-- url     : https://prove2.me/submissions/33f23966-084b-4a8d-b147-720d3a8fdafa

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

namespace BitSol
open MindUploadOpen.ShellableBalls

def pre {m : ℕ} (σ : Equiv.Perm (Fin m)) (K : Code m) : Code m :=
  {t | t.map σ.toEmbedding ∈ K}

lemma pre_simplex {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    pre σ (simplex s) = simplex (s.map σ.symm.toEmbedding) := by
  ext t
  simp only [pre, simplex, Set.mem_setOf_eq]
  constructor
  · intro h x hx
    have := h (Finset.mem_map_of_mem σ.toEmbedding hx)
    simp at this ⊢
    exact this
  · intro h x hx
    simp only [Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := h hy
    simp at this
    simpa using this

lemma pre_rank {m : ℕ} (σ : Equiv.Perm (Fin m)) {K : Code m} {r : ℕ}
    (h : ShellableRank K r) : ShellableRank (pre σ K) r := by
  induction h with
  | simplex s =>
    rw [pre_simplex]
    have := ShellableRank.simplex (n := m) (s.map σ.symm.toEmbedding)
    simpa using this
  | attach hK hs hinter ihK ihinter =>
    rename_i K s r
    have e : pre σ (K ∪ simplex s) = pre σ K ∪ simplex (s.map σ.symm.toEmbedding) := by
      rw [← pre_simplex]; rfl
    have e2 : pre σ (K ∩ simplex s) = pre σ K ∩ simplex (s.map σ.symm.toEmbedding) := by
      rw [← pre_simplex]; rfl
    rw [e]
    rw [e2] at ihinter
    exact ShellableRank.attach ihK (by simpa using hs) ihinter

lemma pre_pre {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : ∀ x, σ (σ x) = x) (K : Code m) :
    pre σ (pre σ K) = K := by
  ext t
  simp only [pre, Set.mem_setOf_eq]
  have hs : σ.symm = σ := Equiv.ext fun x => by rw [Equiv.symm_apply_eq]; exact (hσ x).symm
  have : (t.map σ.toEmbedding).map σ.toEmbedding = t := by
    ext x; simp [hs, hσ]
  rw [this]

def τ {n : ℕ} (g : Finset (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl i => if i ∈ g then Sum.inr i else Sum.inl i
  | Sum.inr i => if i ∈ g then Sum.inl i else Sum.inr i

lemma τ_inv {n : ℕ} (g : Finset (Fin n)) : Function.Involutive (τ g) := by
  intro x
  rcases x with i | i <;> by_cases h : i ∈ g <;> simp [τ, h]

def σ {n : ℕ} (g : Finset (Fin n)) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.symm.trans (((τ_inv g).toPerm _).trans finSumFinEquiv)

lemma σ_cast {n : ℕ} (g : Finset (Fin n)) (i : Fin n) :
    σ g (Fin.castAdd n i) = if i ∈ g then Fin.natAdd n i else Fin.castAdd n i := by
  by_cases h : i ∈ g <;> simp [σ, τ, h, Function.Involutive.toPerm]

lemma σ_nat {n : ℕ} (g : Finset (Fin n)) (i : Fin n) :
    σ g (Fin.natAdd n i) = if i ∈ g then Fin.castAdd n i else Fin.natAdd n i := by
  by_cases h : i ∈ g <;>
  simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Function.Involutive.coe_toPerm, τ, h, if_true, if_false, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

lemma σ_inv {n : ℕ} (g : Finset (Fin n)) (x : Fin (n + n)) : σ g (σ g x) = x := by
  induction x using Fin.addCases with
  | left i => by_cases h : i ∈ g <;> simp only [σ_cast, σ_nat, h, if_true, if_false]
  | right i => by_cases h : i ∈ g <;> simp only [σ_cast, σ_nat, h, if_true, if_false]

lemma mem_pf_cast {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Fin.castAdd n i ∈ polarFacet s ↔ i ∈ s := by
  simp only [polarFacet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · have := Fin.castAdd_injective n n e; subst this; exact hj
    · exact absurd e (by intro e; have := congrArg Fin.val e; simp at this; omega)
  · intro h; exact Or.inl ⟨i, h, rfl⟩

lemma mem_pf_nat {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Fin.natAdd n i ∈ polarFacet s ↔ i ∉ s := by
  simp only [polarFacet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩)
    · exact absurd e (by intro e; have := congrArg Fin.val e; simp at this; omega)
    · have := Fin.natAdd_injective n n e; subst this; exact hj
  · intro h; exact Or.inr ⟨i, h, rfl⟩

lemma key {n : ℕ} (g : Finset (Fin n)) (s : Finset (Fin n)) (x : Fin (n + n)) :
    x ∈ polarFacet ((s \ g) ∪ (g \ s)) ↔ σ g x ∈ polarFacet s := by
  induction x using Fin.addCases with
  | left i =>
    by_cases h : i ∈ g <;> by_cases h2 : i ∈ s <;>
      simp only [σ_cast, h, h2, mem_pf_cast, mem_pf_nat, if_true, if_false, Finset.mem_union, Finset.mem_sdiff, true_and, false_and, and_false, or_false, false_or, not_true, not_false_eq_true, and_true, iff_self]
  | right i =>
    by_cases h : i ∈ g <;> by_cases h2 : i ∈ s <;>
      simp only [σ_nat, h, h2, mem_pf_cast, mem_pf_nat, if_true, if_false, Finset.mem_union, Finset.mem_sdiff, true_and, false_and, and_false, or_false, false_or, not_true, not_false_eq_true, and_true, iff_self]

lemma E {n : ℕ} (C : Code n) (g : Finset (Fin n)) :
    polarComplex (bitflip C g) = pre (σ g) (polarComplex C) := by
  ext t
  simp only [polarComplex, bitflip, pre, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, ht⟩
    refine ⟨s, hs, ?_⟩
    intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (key g s x).1 (ht hx)
  · rintro ⟨s, hs, ht⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    intro x hx
    rw [key]
    apply ht
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨x, hx, rfl⟩

end BitSol

theorem solution
    (n : ℕ) (C : Code n) (g : Finset (Fin n)) :
    MindUploadOpen.PolarBitflip.PolarShellable (MindUploadOpen.PolarBitflip.bitflip C g) ↔
      MindUploadOpen.PolarBitflip.PolarShellable C := by
  have hemp : ∀ D : Code n, MindUploadOpen.PolarBitflip.bitflip D g = ∅ → D = ∅ := by
    intro D h
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hs
    have : (s \ g) ∪ (g \ s) ∈ MindUploadOpen.PolarBitflip.bitflip D g := ⟨s, hs, rfl⟩
    rw [h] at this
    exact this
  have hemp2 : C = ∅ → MindUploadOpen.PolarBitflip.bitflip C g = ∅ := by
    intro h; subst h; ext s; simp [MindUploadOpen.PolarBitflip.bitflip]
  have hS : MindUploadOpen.ShellableBalls.Shellable (MindUploadOpen.PolarBitflip.polarComplex (MindUploadOpen.PolarBitflip.bitflip C g)) ↔
      MindUploadOpen.ShellableBalls.Shellable (MindUploadOpen.PolarBitflip.polarComplex C) := by
    rw [BitSol.E]
    constructor
    · rintro ⟨r, hr⟩
      have := BitSol.pre_rank (BitSol.σ g) hr
      rw [BitSol.pre_pre _ (BitSol.σ_inv g)] at this
      exact ⟨r, this⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, BitSol.pre_rank _ hr⟩
  unfold MindUploadOpen.PolarBitflip.PolarShellable
  rw [hS]
  constructor
  · rintro (h | h)
    · exact Or.inl (hemp C h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (hemp2 h)
    · exact Or.inr h
