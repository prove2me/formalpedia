-- Prove2me | solution 1 for UpperTheory.V.Hi.ordAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:13:10.417197+00:00
-- url     : https://prove2.me/submissions/d6c38eb3-703a-4c47-9509-591f56b8184a

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAdicLimitMemAutomorphicSpace
import Definitions.hex_39.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UOperatorPowEventuallyInvariantModPow
import Definitions.hex_bc.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteIwahoriDoubleCosetRepresentatives
import Definitions.hex_82.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemValInOfInvariantAndValuesMemPow
import Definitions.hex_19.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSectionAutomorphicSpaceWithPrescribedValue
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Theorems.hex_8b.hex_d8.Thm_UpperTheory_exists_linear_preimage_of_successive_approximation
import Theorems.hex_fd.hex_95.Thm_UpperTheory_exists_ordinaryProjector_of_eventually_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Matrix UpperTheory.V.Hi
private theorem ordFree_smul {A N ι : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype ι]
    (σ : (ι → A) →ₗ[A] N) (J : Ideal A) (a : ι → A) (ha : ∀ i, a i ∈ J) : σ a ∈ (J • ⊤ : Submodule A N) := by
  classical
  have key : a = ∑ i, a i • (Pi.single i (1 : A) : ι → A) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [key, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem_smul (ha i) Submodule.mem_top
private theorem ordFree_bij {A N : Type} [CommRing A] [IsLocalRing A] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (φ : N →ₗ[A] N) (h : ∀ f, ∃ g, f - φ g ∈ (maximalIdeal A • ⊤ : Submodule A N)) : Function.Bijective φ := by
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) Module.Finite.fg_top
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    intro f _
    obtain ⟨g, hg⟩ := h f
    have : f = φ g + (f - φ g) := by abel
    rw [this]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self φ g) hg
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism φ hsurj, hsurj⟩
private theorem linearMap_pi_eq_sum_single {A N ι : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype ι]
    [DecidableEq ι] (σ : (ι → A) →ₗ[A] N) (b : ι → A) :
    σ b = ∑ i, b i • σ (Pi.single i (1 : A) : ι → A) := by
  have hb : b = ∑ i, b i • (Pi.single i (1 : A) : ι → A) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  simp only [map_sum, map_smul]
private theorem exists_eventually_periodic_mod_V {A M : Type} [CommRing A] [IsCNL A] [AddCommGroup M] [Module A M]
    (V : ℕ → Submodule A M) (T : Module.End A M)
    (hm : ∀ k, (maximalIdeal A ^ k • ⊤ : Submodule A M) ≤ V k)
    (hlev : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (s : (ι → A) →ₗ[A] M) (ev : M →ₗ[A] (ι → A)),
      (∀ j, ∀ f ∈ V j, ∀ i, ev f i ∈ maximalIdeal A ^ j) ∧
        ∀ f, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (T ^ n) f - s (ev ((T ^ n) f)) ∈ V k)
    (f : M) (k : ℕ) : ∃ a p : ℕ, (T ^ (a + (p + 1))) f - (T ^ a) f ∈ V k := by
  obtain ⟨ι, hι, s, ev, -, hs⟩ := hlev k
  obtain ⟨n₀, hn₀⟩ := hs f
  haveI : Finite (A ⧸ maximalIdeal A) := (IsCNL.finite : Finite (ResidueField A))
  haveI : Finite (A ⧸ maximalIdeal A ^ k) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  let F : ℕ → (ι → A ⧸ maximalIdeal A ^ k) :=
    fun n i => Ideal.Quotient.mk _ (ev ((T ^ (n₀ + n)) f) i)
  have key : ∀ x y : ℕ, x < y → F x = F y → ∃ a p : ℕ, (T ^ (a + (p + 1))) f - (T ^ a) f ∈ V k := by
    intro x y hxy hF
    refine ⟨n₀ + x, y - x - 1, ?_⟩
    have hy : n₀ + x + (y - x - 1 + 1) = n₀ + y := by omega
    rw [hy]
    have hd : ∀ i, ev ((T ^ (n₀ + y)) f - (T ^ (n₀ + x)) f) i ∈ maximalIdeal A ^ k := by
      intro i
      have := congrFun hF i
      simp only [F] at this
      rw [map_sub, Pi.sub_apply]
      exact Ideal.Quotient.eq.1 this.symm
    have h3 := hm k (ordFree_smul s _ _ hd)
    have h1 := hn₀ (n₀ + y) (by omega)
    have h2 := hn₀ (n₀ + x) (by omega)
    have eq : (T ^ (n₀ + y)) f - (T ^ (n₀ + x)) f =
        ((T ^ (n₀ + y)) f - s (ev ((T ^ (n₀ + y)) f))) - ((T ^ (n₀ + x)) f - s (ev ((T ^ (n₀ + x)) f)))
          + s (ev ((T ^ (n₀ + y)) f - (T ^ (n₀ + x)) f)) := by
      simp only [map_sub]
      abel
    rw [eq]
    exact add_mem (sub_mem h1 h2) h3
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite F
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x y h hxy
  · exact key y x h hxy.symm
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
end
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
namespace UpperTheory.V.Hi
theorem _root_.solution {A M : Type} [CommRing A] [IsCNL A] [AddCommGroup M] [Module A M] (V : ℕ → Submodule A M)
    (T : Module.End A M) (O : Submodule A M) (hanti : Antitone V)
    (hm : ∀ k, (maximalIdeal A ^ k • ⊤ : Submodule A M) ≤ V k)
    (hm1 : ∀ k, ∀ r ∈ maximalIdeal A ^ k, ∀ f ∈ V 1, r • f ∈ V (k + 1))
    (hT : ∀ k, ∀ f ∈ V k, T f ∈ V k) (hsep : ∀ f, (∀ k, f ∈ V k) → f = 0)
    (hcomp : ∀ a : ℕ → M, (∀ k, a (k + 1) - a k ∈ V k) → ∃ L, ∀ k, L - a k ∈ V k)
    (hlev : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (s : (ι → A) →ₗ[A] M) (ev : M →ₗ[A] (ι → A)),
      (∀ j, ∀ f ∈ V j, ∀ i, ev f i ∈ maximalIdeal A ^ j) ∧
        ∀ f, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (T ^ n) f - s (ev ((T ^ n) f)) ∈ V k)
    (hO : ∀ f, f ∈ O ↔ ∀ k, ∃ n : ℕ, (T ^ (n + 1)) f - f ∈ V k) :
    Module.Finite A O ∧ Module.Free A O ∧ Set.BijOn T O O ∧
      (∀ j, ∀ f : O, (f : M) ∈ V j → f ∈ (maximalIdeal A ^ j • ⊤ : Submodule A O)) ∧
      ∃ e : Module.End A M, (∀ f, e f ∈ O) ∧ (∀ f ∈ O, e f = f) ∧
        ∀ f k, ∃ J : ℕ, ∀ j, J ≤ j → (T ^ j.factorial) f - e f ∈ V k := by
  classical
  haveI : IsAdicComplete (maximalIdeal A) A := IsCNL.complete
  obtain ⟨e, he⟩ := UpperTheory.exists_ordinaryProjector_of_eventually_periodic A M V T hanti hT hsep hcomp (fun f k => exists_eventually_periodic_mod_V V T hm hlev f k)
  have heO : ∀ f, e f ∈ O := fun f => (hO _).2 fun k => (he f k).2.1
  have heV : ∀ k f, f ∈ V k → e f ∈ V k := fun k f hf => (he f k).2.2.1 hf
  have heid : ∀ f ∈ O, e f = f := by
    intro f hf
    exact sub_eq_zero.1 (hsep _ fun k => (he f k).2.2.2 ((hO f).1 hf k))
  have happ : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (s : (ι → A) →ₗ[A] M) (ev : M →ₗ[A] (ι → A)),
      (∀ j, ∀ f ∈ V j, ∀ i, ev f i ∈ maximalIdeal A ^ j) ∧ ∀ f ∈ O, f - e (s (ev f)) ∈ V k := by
    intro k
    obtain ⟨ι, hι, s, ev, hev, hs⟩ := hlev k
    refine ⟨ι, hι, s, ev, hev, fun f hf => ?_⟩
    obtain ⟨n₀, hn₀⟩ := hs f
    obtain ⟨J, hJ⟩ := (he f k).1
    have h1 : (T ^ (max J n₀).factorial) f - f ∈ V k := by
      have := hJ (max J n₀) (le_max_left _ _)
      rwa [heid f hf] at this
    have h2 := hn₀ (max J n₀).factorial ((le_max_right _ _).trans (Nat.self_le_factorial _))
    have h3 := hm k (ordFree_smul s _ _ (hev k _ h1))
    have h4 : f - s (ev f) ∈ V k := by
      have eq : f - s (ev f) = ((T ^ (max J n₀).factorial) f - s (ev ((T ^ (max J n₀).factorial) f)))
          - ((T ^ (max J n₀).factorial) f - f) + s (ev ((T ^ (max J n₀).factorial) f - f)) := by
        simp only [map_sub]
        abel
      rw [eq]
      exact add_mem (sub_mem h2 h1) h3
    have h5 := heV k _ h4
    rwa [map_sub, heid f hf] at h5
  obtain ⟨ι₁, hι₁, s₁, ev₁, hev₁, h₁⟩ := happ 1
  have hstep : ∀ j, ∀ f ∈ O, f ∈ V j → ∃ a : ι₁ → A, (∀ i, a i ∈ maximalIdeal A ^ j) ∧
      f - e (s₁ a) ∈ V (j + 1) := by
    intro j f hf hfj
    obtain ⟨ι', hι', s', ev', hev', h'⟩ := happ (j + 1)
    have hb : ∀ i, ev' f i ∈ maximalIdeal A ^ j := hev' j f hfj
    refine ⟨∑ i, ev' f i • ev₁ (e (s' (Pi.single i (1 : A) : ι' → A))), fun i' => ?_, ?_⟩
    · rw [Finset.sum_apply]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (hb i)
    · have e1 : e (s' (ev' f)) = ∑ i, ev' f i • e (s' (Pi.single i (1 : A) : ι' → A)) := by
        rw [linearMap_pi_eq_sum_single s' (ev' f), map_sum]
        simp only [map_smul]
      have e2 : f - e (s₁ (∑ i, ev' f i • ev₁ (e (s' (Pi.single i (1 : A) : ι' → A))))) =
          (f - e (s' (ev' f))) + ∑ i, ev' f i • (e (s' (Pi.single i (1 : A) : ι' → A))
            - e (s₁ (ev₁ (e (s' (Pi.single i (1 : A) : ι' → A)))))) := by
        rw [e1]
        simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
        abel
      rw [e2]
      exact add_mem (h' f hf) (Submodule.sum_mem _ fun i _ => hm1 j _ (hb i) _ (h₁ _ (heO _)))
  let σ : (ι₁ → A) →ₗ[A] O := (e ∘ₗ s₁).codRestrict O (fun x => heO _)
  have hσ : ∀ a, (σ a : M) = e (s₁ a) := fun a => rfl
  have hlift := UpperTheory.exists_linear_preimage_of_successive_approximation A O ι₁ (maximalIdeal A) (fun j => (V j).comap O.subtype) σ
    (fun i j h => Submodule.comap_mono (hanti h))
    (by
      intro k x hx
      have h := Submodule.mem_map_of_mem (f := O.subtype) hx
      rw [Submodule.map_smul''] at h
      exact hm k (Submodule.smul_mono le_rfl le_top h))
    (fun f hf => Subtype.ext (hsep _ hf))
    (by
      intro j f hf
      obtain ⟨a, ha, hfa⟩ := hstep j f f.2 hf
      exact ⟨a, ha, by simpa [hσ] using hfa⟩)
  have hV0 : ∀ f : M, f ∈ V 0 := fun f => hm 0 (by simp)
  have hsurj : Function.Surjective σ := by
    intro f
    obtain ⟨a, -, ha⟩ := hlift 0 f (hV0 _)
    exact ⟨a, ha⟩
  haveI hfin : Module.Finite A O := Module.Finite.of_surjective σ hsurj
  have hfilt : ∀ j, ∀ f : O, (f : M) ∈ V j → f ∈ (maximalIdeal A ^ j • ⊤ : Submodule A O) := by
    intro j f hf
    obtain ⟨a, ha, rfl⟩ := hlift j f hf
    exact ordFree_smul σ _ a ha
  let ι : O →ₗ[A] (ι₁ → A) := ev₁ ∘ₗ O.subtype
  have hφ : Function.Bijective (σ ∘ₗ ι) := by
    refine ordFree_bij (σ ∘ₗ ι) fun f => ⟨f, ?_⟩
    have := hfilt 1 (f - (σ ∘ₗ ι) f) (by simpa [ι, hσ] using h₁ f f.2)
    simpa using this
  let φe := LinearEquiv.ofBijective (σ ∘ₗ ι) hφ
  haveI : Module.Projective A O := by
    refine Module.Projective.of_split ι (φe.symm.toLinearMap ∘ₗ σ) ?_
    ext f
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact congrArg Subtype.val (φe.symm_apply_apply f)
  have hmaps : ∀ f ∈ O, T f ∈ O := by
    intro f hf
    refine (hO _).2 fun k => ?_
    obtain ⟨n, hn⟩ := (hO f).1 hf k
    refine ⟨n, ?_⟩
    have : (T ^ (n + 1)) (T f) - T f = T ((T ^ (n + 1)) f - f) := by
      rw [map_sub, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
    rw [this]
    exact hT k _ hn
  have hmapsn : ∀ n : ℕ, ∀ f ∈ O, (T ^ n) f ∈ O := by
    intro n
    induction n with
    | zero => intro f hf; simpa using hf
    | succ n ih =>
      intro f hf
      rw [pow_succ', Module.End.mul_apply]
      exact hmaps _ (ih f hf)
  let TO : O →ₗ[A] O := T.restrict hmaps
  have hTO : Function.Bijective TO := by
    refine ordFree_bij TO fun f => ?_
    obtain ⟨n, hn⟩ := (hO f).1 f.2 1
    refine ⟨⟨(T ^ n) f, hmapsn n f f.2⟩, ?_⟩
    have h := hfilt 1 (f - TO ⟨(T ^ n) f, hmapsn n f f.2⟩) (by
      have : ((f - TO ⟨(T ^ n) f, hmapsn n f f.2⟩ : O) : M) = -((T ^ (n + 1)) f - f) := by
        simp only [TO, Submodule.coe_sub, LinearMap.restrict_coe_apply]
        rw [pow_succ', Module.End.mul_apply]
        abel
      rw [this]
      exact neg_mem hn)
    simpa using h
  refine ⟨hfin, Module.free_of_flat_of_isLocalRing, ⟨hmaps, ?_, ?_⟩, hfilt, e, heO, heid, fun f k => (he f k).1⟩
  · intro x hx y hy hxy
    have := hTO.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · intro y hy
    obtain ⟨x, hx⟩ := hTO.2 ⟨y, hy⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
end UpperTheory.V.Hi
