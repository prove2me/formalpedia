-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.to_wach_module_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:33:39.315543+00:00
-- url     : https://prove2.me/submissions/cdde0293-2b74-4c32-9a34-b68f171a7eeb

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_51.hex_4b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ToWachModuleHolds
import Theorems.hex_39.hex_df.Thm_Formalism_CoboundaryTransfers_gammaStableOfGammaQUnit_holds
import Theorems.hex_1e.hex_1a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_wach_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : ToWach := by
  intro O A _ _ _ S ι _ pr D _ _ _ _ W M h M₀ h₀ hrad hP2 hP5 hM hh
  classical
  cases nonempty_fintype ι
  have hGQ : S.base.GammaQ := (base_wach_holds O A S).2.2 hrad
  let N' : Submodule A (ι → D) := Submodule.pi Set.univ W.N
  let Φ : (ι → D) →ₗ[O] (ι → D) := LinearMap.pi (fun i => (W.φ i).comp (LinearMap.proj (pr i)))
  let Γ : (ι → D) →ₗ[O] (ι → D) := LinearMap.pi (fun i => (W.γ i).comp (LinearMap.proj i))
  have hΦ : ∀ x i, Φ x i = W.φ i (x (pr i)) := fun _ _ => rfl
  have hΓ : ∀ x i, Γ x i = W.γ i (x i) := fun _ _ => rfl
  have hmem : ∀ x : ι → D, x ∈ N' ↔ ∀ i, x i ∈ W.N i := by
    intro x
    simp [N', Submodule.mem_pi]
  have hΓs : ∀ (a : A) (x : ι → D), Γ (a • x) = S.base.γ a • Γ x := by
    intro a x
    funext i
    rw [hΓ, Pi.smul_apply, W.γ_smul, Pi.smul_apply, hΓ]
    rfl
  have hQbij : Function.Bijective (fun x : ι → D => S.base.Q • x) := by
    constructor
    · intro x y hxy
      funext i
      exact W.Q_bij.1 (congrFun hxy i)
    · intro y
      choose x hx using fun i => W.Q_bij.2 (y i)
      exact ⟨x, funext hx⟩
  have hΓN : ∀ x ∈ N', ∃ x' ∈ N', Γ x - x = S.base.X • x' := by
    intro x hx
    choose x' hx' hx'' using fun i => hP2 i (x i) ((hmem x).1 hx i)
    exact ⟨x', (hmem x').2 hx', funext fun i => hx'' i⟩
  let W' : WachMod S.base M₀ (ι → D) :=
    { N := N'
      φ := Φ
      γ := Γ
      φ_smul := by
        intro a x
        funext i
        rw [hΦ, Pi.smul_apply, W.φ_smul, Pi.smul_apply, hΦ]
        rfl
      γ_smul := hΓs
      comm := by
        intro x
        funext i
        rw [hΦ, hΓ, hΓ, hΦ, W.comm]
      X_inj := by
        intro x hx
        funext i
        apply W.X_bij.1
        have h0 : S.X • x i = 0 := congrFun hx i
        simpa using h0
      Q_bij := hQbij
      φ_N := by
        intro x hx
        rw [hmem]
        intro i
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hM i)
        rw [Pi.smul_apply, hΦ, hk, pow_add, mul_comm, mul_smul]
        exact (W.N i).smul_mem _ (hP5.1 i _ ((hmem x).1 hx (pr i)))
      γ_N := hΓN
      γ_QN := gammaStableOfGammaQUnit_holds O A S.base M₀ (ι → D) N' Γ hGQ hQbij hΓs hΓN }
  refine ⟨W', rfl, hΦ, hΓ, ?_⟩
  intro y hy
  set T := Submodule.span A (W'.φ '' (W'.N : Set (ι → D))) with hT
  have hsingle : ∀ i, (Submodule.span A (W.φ i '' (W.N (pr i) : Set D))).map
      (LinearMap.single A (fun _ => D) i) ≤ T := by
    intro i
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨Pi.single (pr i) n, ?_, ?_⟩
    · show Pi.single (pr i) n ∈ N'
      rw [hmem]
      intro j
      by_cases hj : j = pr i
      · subst hj; simpa using hn
      · rw [Pi.single_eq_of_ne hj]; exact (W.N j).zero_mem
    · funext j
      show W.φ j ((Pi.single (pr i) n : ι → D) (pr j)) = (Pi.single i (W.φ i n) : ι → D) j
      by_cases hj : j = i
      · subst hj; simp
      · have : pr j ≠ pr i := fun h => hj (pr.injective h)
        rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne this, map_zero]
  have hsum : S.base.Q ^ h₀ • y = ∑ i, Pi.single i (S.Q ^ h₀ • y i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp; rfl
    · intro i _ hij
      rw [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum]
  refine T.sum_mem fun i _ => hsingle i ⟨_, ?_, rfl⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hh i)
  rw [hk, pow_add, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (hP5.2 i _ ((hmem y).1 hy i))
end Formalism.RepresentationBoundsCohomology.N1
