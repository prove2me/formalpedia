-- Prove2me | solution 1 for APSCounting893.Main.homogeneous_prefix_system_data
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:03:28.374644+00:00
-- url     : https://prove2.me/submissions/32de6ef3-c10c-4c2a-b358-b95b1059bacd

import Theorems.hex_90.hex_22.Thm_APSCounting893_Main_homogeneous_affine_coefficient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main

lemma homogeneous_killCompl {R σ τ : Type} [CommRing R]
    (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial τ R) (d : ℕ) (hp : p.IsHomogeneous d) :
    (MvPolynomial.killCompl hf p).IsHomogeneous d := by
  classical
  let g : τ → MvPolynomial σ R:=fun i=>if h : i ∈ Set.range f then
    MvPolynomial.X ((Equiv.ofInjective f hf).symm ⟨i,h⟩) else 0
  have hg : ∀ i,(g i).IsHomogeneous 1 := by
    intro i
    dsimp only [g]
    split_ifs
    · exact MvPolynomial.isHomogeneous_X R _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hh : (MvPolynomial.aeval g p).IsHomogeneous ((1 : ℕ)*d):=hp.aeval g hg
  rw [Nat.one_mul] at hh
  exact hh

lemma homogeneous_prefix_system_data_proof {R : Type} [CommRing R]
    (N : ℕ) (degree : ℕ → ℕ)
    (F : Fin (N+1) → MvPolynomial (Fin (N+1)) R)
    (hF : ∀ k,(F k).IsHomogeneous (degree k.val)) :
    ∃ U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) R,
      U N=F ∧
      (∀ s,s ≤ N → ∀ k,(U s k).IsHomogeneous (degree k.val)) ∧
      (∀ s,s < N → ∀ k : Fin (s+1),
        MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) ∧
      ∀ (s : ℕ) (hs : s ≤ N) (k : Fin (s+1)) (e : Fin s →₀ ℕ),
        (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)).coeff e=
          if e.degree ≤ degree k.val then
            (F (Fin.castLE (Nat.add_le_add_right hs 1) k)).coeff
              ((e.mapDomain Fin.castSucc+Finsupp.single (Fin.last s) (degree k.val-e.degree)).mapDomain
                (Fin.castLE (Nat.add_le_add_right hs 1)))
          else 0 := by
  classical
  let U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) R:=fun s k=>
    if hs : s ≤ N then
      MvPolynomial.killCompl (Fin.castLE_injective (Nat.add_le_add_right hs 1))
        (F (Fin.castLE (Nat.add_le_add_right hs 1) k))
    else 0
  have hCoefficients (s : ℕ) (hs : s ≤ N) (k : Fin (s+1)) (e : Fin (s+1) →₀ ℕ) :
      (U s k).coeff e=
        (F (Fin.castLE (Nat.add_le_add_right hs 1) k)).coeff
          (e.mapDomain (Fin.castLE (Nat.add_le_add_right hs 1))) := by
    simp only [U,dif_pos hs,MvPolynomial.coeff_killCompl]
  have hHomogeneous (s : ℕ) (hs : s ≤ N) (k : Fin (s+1)) :
      (U s k).IsHomogeneous (degree k.val) := by
    simp only [U,dif_pos hs]
    exact homogeneous_killCompl _ _ _ _ (hF _)
  refine ⟨U,?_,hHomogeneous,?_,?_⟩
  · funext k
    apply MvPolynomial.ext
    intro e
    rw [hCoefficients N le_rfl k e]
    simp only [Fin.castLE_rfl,Finsupp.mapDomain_id,id_eq]
  · intro s hs k
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_killCompl,hCoefficients (s+1) (by omega),hCoefficients s (by omega)]
    have hIndex : Fin.castLE (Nat.add_le_add_right (show s+1 ≤ N by omega) 1) k.castSucc=
        Fin.castLE (Nat.add_le_add_right (show s ≤ N by omega) 1) k := by
      apply Fin.ext
      rfl
    rw [hIndex,←Finsupp.mapDomain_comp]
    rfl
  · intro s hs k e
    rw [homogeneous_affine_coefficient (U s k) (degree k.val) (hHomogeneous s hs k) e]
    split_ifs
    · exact hCoefficients s hs k _
    · rfl

end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution {R : Type} [CommRing R]
    (N : ℕ) (degree : ℕ → ℕ)
    (F : Fin (N+1) → MvPolynomial (Fin (N+1)) R)
    (hF : ∀ k,(F k).IsHomogeneous (degree k.val)) :
    ∃ U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) R,
      U N=F ∧
      (∀ s,s ≤ N → ∀ k,(U s k).IsHomogeneous (degree k.val)) ∧
      (∀ s,s < N → ∀ k : Fin (s+1),
        MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) ∧
      ∀ (s : ℕ) (hs : s ≤ N) (k : Fin (s+1)) (e : Fin s →₀ ℕ),
        (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)).coeff e=
          if e.degree ≤ degree k.val then
            (F (Fin.castLE (Nat.add_le_add_right hs 1) k)).coeff
              ((e.mapDomain Fin.castSucc+Finsupp.single (Fin.last s) (degree k.val-e.degree)).mapDomain
                (Fin.castLE (Nat.add_le_add_right hs 1)))
          else 0 := by
  exact homogeneous_prefix_system_data_proof N degree F hF
