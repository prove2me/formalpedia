-- Prove2me | solution 1 for BrauerIdem.Splitting.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:13:11.724481+00:00
-- url     : https://prove2.me/submissions/bf478ac9-5b0d-420e-9fa7-ddf81856319c

import Mathlib
import Definitions.hex_95.hex_ab.Def_BrauerIdem_Splitting_Brauer

open BrauerIdem.Splitting

namespace P2M_31a8dcae

/-! ### Conjugating a diagram by a permutation of the nodes -/

def conjD {n : ℕ} (e : Node n ≃ Node n) (D : Diagram n) : Diagram n :=
  ⟨fun x => e (D.1 (e.symm x)),
   by intro x; simp only [Equiv.symm_apply_apply]; rw [D.2.1]; simp,
   by intro x h; apply D.2.2 (e.symm x); apply e.injective; simpa using h⟩

@[simp] theorem conjD_apply {n : ℕ} (e : Node n ≃ Node n) (D : Diagram n) (x : Node n) :
    (conjD e D).1 x = e (D.1 (e.symm x)) := rfl

theorem conjD_conjD {n : ℕ} (e e' : Node n ≃ Node n) (D : Diagram n) :
    conjD e (conjD e' D) = conjD (e'.trans e) D := by
  apply Subtype.ext; funext x; simp

theorem conjD_refl {n : ℕ} (D : Diagram n) : conjD (Equiv.refl _) D = D := by
  apply Subtype.ext; funext x; simp

theorem smul_eq_conjD {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Diagram n) :
    σ • D = conjD (relabel σ) D := rfl

/-! ### Permutation diagrams -/

def permFun {n : ℕ} (π : Equiv.Perm (Fin n)) : Node n → Node n
  | .inl i => .inr (π i)
  | .inr j => .inl (π.symm j)

def permDiag {n : ℕ} (π : Equiv.Perm (Fin n)) : Diagram n :=
  ⟨permFun π, by intro x; cases x <;> simp [permFun], by intro x; cases x <;> simp [permFun]⟩

@[simp] theorem permDiag_inl {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (permDiag π).1 (.inl i) = .inr (π i) := rfl

@[simp] theorem permDiag_inr {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (permDiag π).1 (.inr j) = .inl (π.symm j) := rfl

theorem propCount_permDiag {n : ℕ} (π : Equiv.Perm (Fin n)) : propCount (permDiag π) = n := by
  unfold propCount
  have : ∀ i : Fin n, ∃ j : Fin n, (permDiag π).1 (.inl i) = .inr j := fun i => ⟨π i, rfl⟩
  rw [Finset.filter_true_of_mem (fun i _ => this i), Finset.card_univ, Fintype.card_fin]

theorem exists_perm_of_propCount {n : ℕ} (A : Diagram n) (hA : propCount A = n) :
    ∃ π : Equiv.Perm (Fin n), A = permDiag π := by
  have hall : ∀ i : Fin n, ∃ j, A.1 (.inl i) = .inr j := by
    unfold propCount at hA
    intro i
    have h1 := Finset.eq_univ_of_card _ (hA.trans (Fintype.card_fin n).symm)
    have h2 : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [← h1] at h2
    exact (Finset.mem_filter.1 h2).2
  choose f hf using hall
  have finj : Function.Injective f := by
    intro i i' h
    have h1 : A.1 (.inl i) = A.1 (.inl i') := by rw [hf, hf, h]
    have h2 := congrArg A.1 h1
    rw [A.2.1, A.2.1] at h2
    exact Sum.inl_injective h2
  have fbij : Function.Bijective f := finj.bijective_of_finite
  refine ⟨Equiv.ofBijective f fbij, Subtype.ext (funext (fun x => ?_))⟩
  cases x with
  | inl i => rw [hf]; rfl
  | inr j =>
    have hj : f ((Equiv.ofBijective f fbij).symm j) = j :=
      Equiv.ofBijective_apply_symm_apply f fbij j
    show A.1 (.inr j) = .inl ((Equiv.ofBijective f fbij).symm j)
    conv_lhs => rw [← hj, ← hf]
    rw [A.2.1]

/-! ### Products with a basis element -/

theorem bmul_basis_left {n : ℕ} (A : Diagram n) (x : Br n) :
    bmul (basis A) x = ∑ B, x B • basisMul A B := by
  unfold bmul
  rw [Finset.sum_eq_single A]
  · simp [basis]
  · intro A' _ hA'
    apply Finset.sum_eq_zero; intro B _
    simp [basis, hA']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bmul_basis_right {n : ℕ} (A : Diagram n) (x : Br n) :
    bmul x (basis A) = ∑ B, x B • basisMul B A := by
  unfold bmul
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Finset.sum_eq_single A]
  · simp [basis]
  · intro A' _ hA'; simp [basis, hA']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_basis_conj {n : ℕ} (x : Br n) (e : Node n ≃ Node n) (E : Diagram n) :
    (∑ B, x B • basis (conjD e B)) E = x (conjD e.symm E) := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, basis, smul_eq_mul]
  rw [Finset.sum_eq_single (conjD e.symm E)]
  · rw [conjD_conjD, Equiv.symm_trans_self, conjD_refl]; simp
  · intro B _ hB
    rw [if_neg, mul_zero]
    intro hE; apply hB; rw [hE, conjD_conjD, Equiv.self_trans_symm, conjD_refl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Composites in the stacked graph -/

theorem reach_inv {n : ℕ} (A B : Diagram n) (f : Fin 3 × Fin n → Sym2 (Node n))
    (hA : ∀ a, f (upper a) = f (upper (A.1 a)))
    (hB : ∀ b, f (lower b) = f (lower (B.1 b))) :
    ∀ u v, (stackGraph A B).Reachable u v → f u = f v := by
  have hedge : ∀ u v, stackEdge A B u v → f u = f v := by
    rintro u v ⟨_, ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩⟩
    · exact hA a
    · exact hB b
  have hadj : ∀ u v, (stackGraph A B).Adj u v → f u = f v := by
    intro u v huv
    rcases huv with h | h
    · exact hedge u v h
    · exact (hedge v u h).symm
  rintro u v ⟨w⟩
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

theorem basisMul_eq {n : ℕ} (A B C₀ : Diagram n) (g : Fin 3 × Fin n → Node n)
    (hg : ∀ x, g (outer x) = x)
    (hA : ∀ a, s(g (upper a), C₀.1 (g (upper a))) =
      s(g (upper (A.1 a)), C₀.1 (g (upper (A.1 a)))))
    (hB : ∀ b, s(g (lower b), C₀.1 (g (lower b))) =
      s(g (lower (B.1 b)), C₀.1 (g (lower (B.1 b)))))
    (hR : ∀ x, (stackGraph A B).Reachable (outer x) (outer (C₀.1 x)))
    (hV : ∀ j : Fin n, ∃ z : Node n, (stackGraph A B).Reachable (outer z) (1, j)) :
    basisMul A B = basis C₀ := by
  have hinv := reach_inv A B (fun v => s(g v, C₀.1 (g v))) hA hB
  have hcomp : IsComposite A B C₀ := by
    intro x y hxy
    constructor
    · rintro rfl; exact hR x
    · intro hr
      have h1 := hinv _ _ hr
      simp only [hg] at h1
      rcases Sym2.eq_iff.1 h1 with ⟨h2, _⟩ | ⟨_, h2⟩
      · exact absurd h2 hxy
      · exact h2
  have huniq : ∀ C : Diagram n, IsComposite A B C → C = C₀ := by
    intro C hC
    apply Subtype.ext; funext x
    have hne : x ≠ C.1 x := fun h => C.2.2 x h.symm
    have hr := (hC x (C.1 x) hne).1 rfl
    exact ((hcomp x (C.1 x) hne).2 hr).symm
  have hloops : loops A B = 0 := by
    unfold loops
    refine @Fintype.card_eq_zero _ (Fintype.ofFinite _) ⟨?_⟩
    rintro ⟨c, hc⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨r, j⟩ := v
      have : ∃ z : Node n, (stackGraph A B).Reachable (outer z) (r, j) := by
        fin_cases r
        · exact ⟨.inl j, SimpleGraph.Reachable.refl _⟩
        · exact hV j
        · exact ⟨.inr j, SimpleGraph.Reachable.refl _⟩
      obtain ⟨z, hz⟩ := this
      have h1 := hc (outer z) (SimpleGraph.ConnectedComponent.eq.2 hz)
      cases z <;> simp [outer] at h1
  funext C
  unfold basisMul basis
  by_cases hC : C = C₀
  · subst hC; simp [hcomp, hloops]
  · rw [if_neg (fun h => hC (huniq C h)), if_neg hC]

/-! ### The two composites with a permutation diagram -/

def gTop {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin 3 × Fin n) : Node n :=
  if v.1 = 0 then .inl v.2 else if v.1 = 1 then .inl (π.symm v.2) else .inr v.2

def gBot {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin 3 × Fin n) : Node n :=
  if v.1 = 0 then .inl v.2 else if v.1 = 1 then .inr (π v.2) else .inr v.2

theorem lower_injective {n : ℕ} : Function.Injective (lower (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [lower]

theorem upper_injective {n : ℕ} : Function.Injective (upper (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [upper]

theorem lower_ne {n : ℕ} (D : Diagram n) (b : Node n) : lower b ≠ lower (D.1 b) :=
  fun h => D.2.2 b (lower_injective h).symm

theorem upper_ne {n : ℕ} (D : Diagram n) (a : Node n) : upper a ≠ upper (D.1 a) :=
  fun h => D.2.2 a (upper_injective h).symm

theorem basisMul_perm_left {n : ℕ} (π : Equiv.Perm (Fin n)) (D : Diagram n) :
    basisMul (permDiag π) D =
      basis (conjD (Equiv.sumCongr π.symm (Equiv.refl (Fin n))) D) := by
  set ρ := Equiv.sumCongr π.symm (Equiv.refl (Fin n)) with hρ
  have hgl : ∀ b, gTop π (lower b) = ρ b := by
    intro b; cases b <;> simp [gTop, lower, ρ]
  have hgu : ∀ a, gTop π (upper a) = gTop π (upper ((permDiag π).1 a)) := by
    intro a; cases a <;> simp [gTop, upper]
  have R1 : ∀ z, (stackGraph (permDiag π) D).Reachable (outer z) (lower (ρ.symm z)) := by
    intro z
    cases z with
    | inl i =>
      apply SimpleGraph.Adj.reachable
      left
      refine ⟨?_, Or.inl ⟨.inl i, rfl, ?_⟩⟩
      · simp [outer, lower, ρ]
      · simp [upper, lower, ρ]
    | inr i =>
      have : lower (ρ.symm (.inr i)) = outer (.inr i) := by simp [outer, lower, ρ]
      rw [this]
  have R2 : ∀ b, (stackGraph (permDiag π) D).Reachable (lower b) (lower (D.1 b)) := by
    intro b
    apply SimpleGraph.Adj.reachable
    left
    exact ⟨lower_ne D b, Or.inr ⟨b, rfl, rfl⟩⟩
  apply basisMul_eq _ _ _ (gTop π)
  · intro x; cases x <;> simp [gTop, outer]
  · intro a; rw [hgu a]
  · intro b
    rw [hgl, hgl]
    simp only [conjD_apply, Equiv.symm_apply_apply, D.2.1 b]
    exact Sym2.eq_swap
  · intro x
    have h1 := R1 x
    have h2 := R2 (ρ.symm x)
    have h3 := R1 ((conjD ρ D).1 x)
    simp only [conjD_apply, Equiv.symm_apply_apply] at h3
    exact h1.trans (h2.trans h3.symm)
  · intro j
    refine ⟨.inl (π.symm j), ?_⟩
    have := R1 (.inl (π.symm j))
    simpa [lower, ρ] using this

theorem basisMul_perm_right {n : ℕ} (π : Equiv.Perm (Fin n)) (D : Diagram n) :
    basisMul D (permDiag π) =
      basis (conjD (Equiv.sumCongr (Equiv.refl (Fin n)) π) D) := by
  set τ := Equiv.sumCongr (Equiv.refl (Fin n)) π with hτ
  have hgu : ∀ a, gBot π (upper a) = τ a := by
    intro a; cases a <;> simp [gBot, upper, τ]
  have hgl : ∀ b, gBot π (lower b) = gBot π (lower ((permDiag π).1 b)) := by
    intro b; cases b <;> simp [gBot, lower]
  have R1 : ∀ z, (stackGraph D (permDiag π)).Reachable (outer z) (upper (τ.symm z)) := by
    intro z
    cases z with
    | inl i =>
      have : upper (τ.symm (.inl i)) = outer (.inl i) := by simp [outer, upper, τ]
      rw [this]
    | inr i =>
      apply SimpleGraph.Adj.reachable
      right
      refine ⟨?_, Or.inr ⟨.inl (π.symm i), ?_, ?_⟩⟩
      · simp [outer, upper, τ]
      · simp [upper, lower, τ]
      · simp [outer, lower]
  have R2 : ∀ a, (stackGraph D (permDiag π)).Reachable (upper a) (upper (D.1 a)) := by
    intro a
    apply SimpleGraph.Adj.reachable
    left
    exact ⟨upper_ne D a, Or.inl ⟨a, rfl, rfl⟩⟩
  apply basisMul_eq _ _ _ (gBot π)
  · intro x; cases x <;> simp [gBot, outer]
  · intro a
    rw [hgu, hgu]
    simp only [conjD_apply, Equiv.symm_apply_apply, D.2.1 a]
    exact Sym2.eq_swap
  · intro b; rw [hgl b]
  · intro x
    have h1 := R1 x
    have h2 := R2 (τ.symm x)
    have h3 := R1 ((conjD τ D).1 x)
    simp only [conjD_apply, Equiv.symm_apply_apply] at h3
    exact h1.trans (h2.trans h3.symm)
  · intro j
    refine ⟨.inr (π j), ?_⟩
    have := R1 (.inr (π j))
    simpa [upper, τ] using this

/-! ### Orbit sums -/

theorem mk_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Diagram n) :
    (⟦σ • E⟧ : Orbit n) = ⟦E⟧ :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit E σ))

theorem linIndep (n : ℕ) : LinearIndependent F (fun O : Orbit n => orbitSum O) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrFun hg i.out
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, orbitSum, smul_eq_mul, Quotient.out_eq, mul_ite, mul_one, mul_zero,
    Pi.zero_apply] at this
  rw [Finset.sum_ite_eq] at this
  simpa [hi] using this

theorem mem_span_iff (n : ℕ) (x : Br n) :
    x ∈ Submodule.span F (Set.range (fun O : Orbit n => orbitSum O)) ↔
      ∀ (σ : Equiv.Perm (Fin n)) (E : Diagram n), x (σ • E) = x E := by
  constructor
  · intro hx σ E
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨O, rfl⟩ := hy
      have h1 := mk_smul σ E
      simp only [orbitSum]
      split_ifs with h2 h3 h3
      · rfl
      · exact absurd (h1.symm.trans h2) h3
      · exact absurd (h1.trans h3) h2
      · rfl
    | zero => rfl
    | add y z _ _ hy hz => simp only [Pi.add_apply, hy, hz]
    | smul a y _ hy => simp only [Pi.smul_apply, hy]
  · intro h
    classical
    have hx : x = ∑ O : Orbit n, x O.out • orbitSum O := by
      funext E
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, orbitSum, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.1
        (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel (Equiv.Perm (Fin n)) (Diagram n)) E))
      rw [← hσ, h]
    rw [hx]
    exact Submodule.sum_mem _ (fun O _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨O, rfl⟩))

end P2M_31a8dcae

open P2M_31a8dcae in
theorem solution (n : ℕ) :
    LinearIndependent F (fun O : Orbit n => orbitSum O) ∧
    ∀ x : Br n,
      (∀ A : Diagram n, propCount A = n → bmul (basis A) x = bmul x (basis A)) ↔
        x ∈ Submodule.span F (Set.range (fun O : Orbit n => orbitSum O)) := by
  refine ⟨linIndep n, fun x => ?_⟩
  rw [mem_span_iff]
  have e1 : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.sumCongr (Equiv.refl (Fin n)) σ).trans
        (Equiv.sumCongr σ.symm (Equiv.refl (Fin n))).symm = relabel σ := by
    intro σ; ext x; cases x <;> simp [relabel]
  have e2 : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.sumCongr (Equiv.refl (Fin n)) σ).symm.trans (relabel σ) =
        (Equiv.sumCongr σ.symm (Equiv.refl (Fin n))).symm := by
    intro σ; ext x; cases x <;> simp [relabel]
  constructor
  · intro h σ E
    have h1 := h (permDiag σ) (propCount_permDiag σ)
    rw [bmul_basis_left, bmul_basis_right] at h1
    simp_rw [basisMul_perm_left, basisMul_perm_right] at h1
    have h2 := congrFun h1 (conjD (Equiv.sumCongr (Equiv.refl (Fin n)) σ) E)
    rw [sum_basis_conj, sum_basis_conj, conjD_conjD, conjD_conjD, Equiv.self_trans_symm,
      conjD_refl, e1] at h2
    rw [smul_eq_conjD]
    exact h2
  · intro hinv A hA
    obtain ⟨σ, rfl⟩ := exists_perm_of_propCount A hA
    rw [bmul_basis_left, bmul_basis_right]
    simp_rw [basisMul_perm_left, basisMul_perm_right]
    funext E
    rw [sum_basis_conj, sum_basis_conj]
    have : conjD (Equiv.sumCongr σ.symm (Equiv.refl (Fin n))).symm E =
        σ • conjD (Equiv.sumCongr (Equiv.refl (Fin n)) σ).symm E := by
      rw [smul_eq_conjD, conjD_conjD, e2]
    rw [this, hinv]
