-- Prove2me | solution 1 for ApproxPolySatCH.Main.permuted_annihilator_data
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:31:32.987002+00:00
-- url     : https://prove2.me/submissions/0214a858-f567-4ea2-baba-5d9e789d0835

import Definitions.hex_ae.hex_0a.Def_ApproxPolySatCH_Main_ResultantLanguages

set_option autoImplicit false

open ApproxPolySatCH.Main

namespace P2M_09a38f7d

theorem eval_perm {F : Type} [Field F] {n m : ℕ} (g : Fin m → Poly F n)
    (σ : Equiv.Perm (Fin m)) (p : Poly F m) :
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => g (σ i)) p =
      MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.rename σ p) :=
  (MvPolynomial.eval₂Hom_rename MvPolynomial.C (⇑σ) g p).symm

theorem rename_symm_rename {F : Type} [Field F] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : Poly F m) : MvPolynomial.rename σ.symm (MvPolynomial.rename σ p) = p := by
  rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]

theorem rename_rename_symm {F : Type} [Field F] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : Poly F m) : MvPolynomial.rename σ (MvPolynomial.rename σ.symm p) = p := by
  rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id_apply]

theorem annihilator_perm {F : Type} [Field F] {n m : ℕ} (g : Fin m → Poly F n)
    (σ : Equiv.Perm (Fin m)) (P : Poly F m) (h : annihilator g = Ideal.span {P}) :
    annihilator (fun i => g (σ i)) = Ideal.span {MvPolynomial.rename σ.symm P} := by
  ext p
  have hker : ∀ q, q ∈ annihilator g ↔ P ∣ q := by
    intro q; rw [h, Ideal.mem_span_singleton]
  have hp : p ∈ annihilator (fun i => g (σ i)) ↔ MvPolynomial.rename σ p ∈ annihilator g := by
    unfold annihilator
    rw [RingHom.mem_ker, RingHom.mem_ker, eval_perm]
  rw [hp, hker, Ideal.mem_span_singleton]
  constructor
  · intro hd
    have := map_dvd (MvPolynomial.rename σ.symm) hd
    rwa [rename_symm_rename] at this
  · intro hd
    have := map_dvd (MvPolynomial.rename σ) hd
    rwa [rename_rename_symm] at this

theorem injective_perm_iff {F : Type} [Field F] {n m : ℕ} (g : Fin m → Poly F n)
    (σ : Equiv.Perm (Fin m)) :
    Function.Injective (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => g (σ i))) ↔
      Function.Injective (MvPolynomial.eval₂Hom MvPolynomial.C g) := by
  constructor
  · intro hinj p q hpq
    have h1 := eval_perm g σ (MvPolynomial.rename σ.symm p)
    have h2 := eval_perm g σ (MvPolynomial.rename σ.symm q)
    rw [rename_rename_symm] at h1 h2
    have := hinj (h1.trans (hpq.trans h2.symm))
    have h3 := congrArg (MvPolynomial.rename σ) this
    rwa [rename_rename_symm, rename_rename_symm] at h3
  · intro hinj p q hpq
    rw [eval_perm, eval_perm] at hpq
    exact MvPolynomial.rename_injective _ σ.injective (hinj hpq)

theorem minimallyDependent_perm {k : Type} [Field k] {n : ℕ} (f : Fin (n + 1) → Poly k n)
    (hf : MinimallyDependent f) (σ : Equiv.Perm (Fin (n + 1))) :
    MinimallyDependent (fun i => f (σ i)) := by
  refine ⟨fun hinj => hf.1 ((injective_perm_iff f σ).mp hinj), ?_⟩
  intro s hs
  classical
  have hs'ne : s.image σ ≠ Finset.univ := by
    intro heq
    apply hs
    ext j
    simp only [Finset.mem_univ, iff_true]
    have : σ j ∈ s.image σ := by rw [heq]; exact Finset.mem_univ _
    rw [Finset.mem_image] at this
    obtain ⟨i, hi, hij⟩ := this
    rwa [σ.injective hij] at hi
  have hinj := hf.2 (s.image σ) hs'ne
  let e : s → (s.image σ) := fun i => ⟨σ i.val, Finset.mem_image_of_mem σ i.property⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    exact σ.injective (congrArg Subtype.val hij)
  have key : ∀ p : MvPolynomial s k,
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : s => f (σ i.val)) p =
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : (s.image σ) => f i.val)
          (MvPolynomial.rename e p) := fun p =>
    (MvPolynomial.eval₂Hom_rename MvPolynomial.C e (fun i : (s.image σ) => f i.val) p).symm
  intro p q hpq
  exact MvPolynomial.rename_injective e he (hinj ((key p).symm.trans (hpq.trans (key q))))

theorem APS_perm {F : Type} [Field F] {n m : ℕ} (g : Fin m → Poly F n)
    (σ : Equiv.Perm (Fin m)) : APS (fun i => g (σ i)) → APS g := by
  unfold APS RSCapacity.zClosure
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  intro h p hp
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
  have hp' : MvPolynomial.rename σ.symm p ∈ MvPolynomial.vanishingIdeal (AlgebraicClosure F)
      (Set.range fun x : Fin n → AlgebraicClosure F =>
        fun i => MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (g (σ i))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, rfl⟩
    rw [MvPolynomial.aeval_rename]
    have hfun : ((fun i => MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (g (σ i))) ∘
        σ.symm) = fun i => MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (g i) := by
      funext j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hfun]
    exact hp _ ⟨x, rfl⟩
  have h1 := h _ hp'
  have h0 : ((0 : Fin m → AlgebraicClosure F) ∘ σ.symm) = 0 := by
    funext j; rfl
  rw [MvPolynomial.aeval_rename, h0] at h1
  exact h1

theorem maxDegree_perm {F : Type} [Field F] {n m : ℕ} (g : Fin m → Poly F n)
    (σ : Equiv.Perm (Fin m)) : maxDegree (fun i => g (σ i)) = maxDegree g := by
  unfold maxDegree
  apply le_antisymm
  · exact Finset.sup_le (fun i _ =>
      Finset.le_sup (f := fun i => (g i).totalDegree) (Finset.mem_univ (σ i)))
  · refine Finset.sup_le (fun i _ => ?_)
    calc (g i).totalDegree = (g (σ (σ.symm i))).totalDegree := by
          rw [Equiv.apply_symm_apply]
      _ ≤ _ := Finset.le_sup (f := fun i => (g (σ i)).totalDegree) (Finset.mem_univ (σ.symm i))

end P2M_09a38f7d

theorem solution {k : Type} [Field k] {n : ℕ}
    (f : Fin (n + 1) → Poly k n) (hf : MinimallyDependent f)
    (sigma : Equiv.Perm (Fin (n + 1))) (H : Poly k (n + 1))
    (hH : ApproxPolySatCH.Main.AnnihilatorPresentation f H) :
    ApproxPolySatCH.Main.MinimallyDependent (fun i => f (sigma i)) ∧
      ApproxPolySatCH.Main.AnnihilatorPresentation (fun i => f (sigma i)) (MvPolynomial.rename sigma.symm H) ∧
      (ApproxPolySatCH.Main.APS (fun i => f (sigma i)) ↔ ApproxPolySatCH.Main.APS f) ∧
      ApproxPolySatCH.Main.maxDegree (fun i => f (sigma i)) = ApproxPolySatCH.Main.maxDegree f := by
  obtain ⟨hirr, hann, hext⟩ := hH
  refine ⟨P2M_09a38f7d.minimallyDependent_perm f hf sigma, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    P2M_09a38f7d.maxDegree_perm f sigma⟩
  · have := hirr.map (MvPolynomial.renameEquiv k sigma.symm)
    exact this
  · exact P2M_09a38f7d.annihilator_perm f sigma H hann
  · rw [MvPolynomial.map_rename]
    exact P2M_09a38f7d.annihilator_perm (extendedSystem f) sigma _ hext
  · exact P2M_09a38f7d.APS_perm f sigma
  · intro h
    have := P2M_09a38f7d.APS_perm (fun i => f (sigma i)) sigma.symm
    simp only [Equiv.apply_symm_apply] at this
    exact this h
