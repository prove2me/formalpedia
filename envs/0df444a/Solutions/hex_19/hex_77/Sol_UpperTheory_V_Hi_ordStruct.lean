-- Prove2me | solution 1 for UpperTheory.V.Hi.ordStruct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:26:22.751739+00:00
-- url     : https://prove2.me/submissions/20fd1096-add6-4ef1-a87e-6f173f551762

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
import Theorems.hex_24.hex_61.Thm_UpperTheory_V_Hi_ordAbs
import Theorems.hex_71.hex_b3.Thm_UpperTheory_V_Hi_mem_ord_iff
import Theorems.hex_ae.hex_b8.Thm_UpperTheory_V_Hi_spStab
import Theorems.hex_e8.hex_5b.Thm_UpperTheory_exists_adic_limit_mem_automorphicSpace
import Theorems.hex_f6.hex_7a.Thm_UpperTheory_exists_finite_iwahori_doubleCoset_representatives
import Theorems.hex_e2.hex_83.Thm_UpperTheory_exists_section_automorphicSpace_with_prescribed_values
import Theorems.hex_5f.hex_ca.Thm_UpperTheory_mem_valIn_of_invariant_and_values_mem_pow
import Theorems.hex_c2.hex_cf.Thm_UpperTheory_uOperator_pow_eventually_invariant_mod_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Matrix UpperTheory.V.Hi
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
private theorem ordFree_val (k : ℕ) (f : X.Fn A m) : f ∈ X.valIn A m k ↔ ∀ g i, f g i ∈ maximalIdeal A ^ k := by
  simp only [Frame.valIn, Submodule.mem_pi, Set.mem_univ, true_implies]
private theorem ordFree_valU (k : ℕ) {a : Gp} (ha : a ∈ X.I.P) (f : X.Fn A m) (hf : f ∈ X.valIn A m k) :
    X.U A m a f ∈ X.valIn A m k := by
  have hterm : ∀ y : Gp, X.rp A m y f ∈ X.valIn A m k := by
    intro y
    rw [ordFree_val] at hf ⊢
    intro g i
    exact hf _ i
  show X.I.uOp (X.rp A m) a f ∈ X.valIn A m k
  unfold Iwa.uOp
  exact finsum_induction (fun φ : Module.End A (X.Fn A m) => φ f ∈ X.valIn A m k)
    (by simp) (fun φ ψ hφ hψ => by simpa using Submodule.add_mem _ hφ hψ) (fun q => hterm _)
end
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
namespace UpperTheory.V.Hi
theorem _root_.solution (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ) (hθ : X.I.ContChar θ) (U : Subgroup X.Ub)
    (hU : X.FinLevel U) (hF : X.Free τ θ U) :
    Module.Finite A (X.Ord τ θ U) ∧ Module.Free A (X.Ord τ θ U) ∧
      Set.BijOn (X.U A m X.I.z) (X.Ord τ θ U) (X.Ord τ θ U) ∧
      (∀ j, ∀ f : X.Ord τ θ U, (f : X.Fn A m) ∈ X.valIn A m j →
        f ∈ (maximalIdeal A ^ j • ⊤ : Submodule A (X.Ord τ θ U))) ∧
      ∃ e : X.Sp τ θ U →ₗ[A] X.Ord τ θ U, (∀ f : X.Sp τ θ U, (f : X.Fn A m) ∈ X.Ord τ θ U → (e f : X.Fn A m) = f) ∧
        ∀ (f : X.Sp τ θ U) (k : ℕ), ∃ J : ℕ, ∀ j, J ≤ j →
          (X.U A m X.I.z ^ j.factorial) f - e f ∈ X.valIn A m k := by
  classical
  have hSp : ∀ f ∈ X.Sp τ θ U, X.U A m X.I.z f ∈ X.Sp τ θ U :=
    ((spStab Γ Ga Gp X A m τ θ hθ).2.2.2.1 U X.I.z X.I.z_mem).1
  let S := X.Sp τ θ U
  let T : Module.End A S := (X.U A m X.I.z).restrict hSp
  have hTpow : ∀ (n : ℕ) (f : S), ((T ^ n) f : X.Fn A m) = (X.U A m X.I.z ^ n) f := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  let V : ℕ → Submodule A S := fun k => (X.valIn A m k).comap S.subtype
  have hV : ∀ k (f : S), f ∈ V k ↔ ∀ g i, (f : X.Fn A m) g i ∈ maximalIdeal A ^ k :=
    fun k f => Submodule.mem_comap.trans (ordFree_val X k _)
  let O : Submodule A S := (X.Ord τ θ U).comap S.subtype
  have hOS : X.Ord τ θ U ≤ S := fun f hf => ((mem_ord_iff X τ θ U f).1 hf).1
  have hanti : Antitone V := by
    intro a b hab f hf
    rw [hV] at hf ⊢
    intro g i
    exact Ideal.pow_le_pow_right hab (hf g i)
  have hm : ∀ k, (maximalIdeal A ^ k • ⊤ : Submodule A S) ≤ V k := by
    intro k
    rw [Submodule.smul_le]
    intro r hr f _
    rw [hV]
    intro g i
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  have hm1 : ∀ k, ∀ r ∈ maximalIdeal A ^ k, ∀ f ∈ V 1, r • f ∈ V (k + 1) := by
    intro k r hr f hf
    rw [hV] at hf ⊢
    intro g i
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [pow_succ]
    exact Ideal.mul_mem_mul hr (by simpa using hf g i)
  have hTV : ∀ k, ∀ f ∈ V k, T f ∈ V k := by
    intro k f hf
    exact ordFree_valU X k X.I.z_mem _ hf
  have hsep : ∀ f, (∀ k, f ∈ V k) → f = 0 := by
    intro f hf
    apply Subtype.ext
    funext g i
    have hmem : (f : X.Fn A m) g i ∈ ⨅ k, maximalIdeal A ^ k :=
      Submodule.mem_iInf _ |>.2 fun k => (hV k f).1 (hf k) g i
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top] at hmem
    simpa using hmem
  have hcomp : ∀ a : ℕ → S, (∀ k, a (k + 1) - a k ∈ V k) → ∃ L, ∀ k, L - a k ∈ V k := by
    intro a ha
    obtain ⟨L, hL, hLk⟩ := exists_adic_limit_mem_automorphicSpace Γ Ga Gp X A m τ θ U (fun k => (a k : X.Fn A m)) (fun k => (a k).2)
      (fun k => ha k)
    exact ⟨⟨L, hL⟩, hLk⟩
  have hlev : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (s : (ι → A) →ₗ[A] S) (ev : S →ₗ[A] (ι → A)),
      (∀ j, ∀ f ∈ V j, ∀ i, ev f i ∈ maximalIdeal A ^ j) ∧
        ∀ f, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → (T ^ n) f - s (ev ((T ^ n) f)) ∈ V k := by
    intro k
    obtain ⟨c, hc⟩ := hθ k
    obtain ⟨N, x, hcov, huniq⟩ := exists_finite_iwahori_doubleCoset_representatives Γ Ga Gp X U hU c
    obtain ⟨s, hs⟩ := exists_section_automorphicSpace_with_prescribed_values Γ Ga Gp X A m τ θ hθ U hF c N x hcov huniq
    let ev : S →ₗ[A] (Fin N × Fin m → A) :=
      { toFun := fun f p => (f : X.Fn A m) (x p.1) p.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine ⟨Fin N × Fin m, inferInstance, LinearMap.codRestrict S s (fun v => (hs v).1), ev, ?_, ?_⟩
    · intro j f hf p
      exact (hV j f).1 hf _ _
    · intro f
      obtain ⟨n₀, hn₀⟩ := uOperator_pow_eventually_invariant_mod_pow Γ Ga Gp X A m θ hθ f.1 (Submodule.mem_inf.1 f.2).1 k c hc
      refine ⟨n₀, fun n hn => ?_⟩
      show ((T ^ n) f - LinearMap.codRestrict S s (fun v => (hs v).1) (ev ((T ^ n) f)) : S).1 ∈ X.valIn A m k
      refine mem_valIn_of_invariant_and_values_mem_pow Γ Ga Gp X A m τ θ U k c N x hcov _ (Subtype.prop _) ?_ ?_
      · intro y hy
        have e1 : ((T ^ n) f - LinearMap.codRestrict S s (fun v => (hs v).1) (ev ((T ^ n) f)) : S).1 =
            (X.U A m X.I.z ^ n) f - s (ev ((T ^ n) f)) := by
          rw [Submodule.coe_sub, hTpow]
          rfl
        rw [e1, map_sub]
        have e2 : X.rp A m y ((X.U A m X.I.z ^ n) f) - X.rp A m y (s (ev ((T ^ n) f))) -
            ((X.U A m X.I.z ^ n) f - s (ev ((T ^ n) f))) =
            (X.rp A m y ((X.U A m X.I.z ^ n) f) - (X.U A m X.I.z ^ n) f) -
            (X.rp A m y (s (ev ((T ^ n) f))) - s (ev ((T ^ n) f))) := by abel
        rw [e2]
        exact Submodule.sub_mem _ (hn₀ n hn y hy) ((hs _).2.2 k hc y hy)
      · intro i j
        have e3 : (((T ^ n) f - LinearMap.codRestrict S s (fun v => (hs v).1) (ev ((T ^ n) f)) : S) :
            X.Fn A m) (x i) j = 0 := by
          simp only [Submodule.coe_sub, LinearMap.codRestrict_apply, Pi.sub_apply, (hs _).2.1]
          simp [ev]
        rw [e3]
        exact Submodule.zero_mem _
  have hO : ∀ f, f ∈ O ↔ ∀ k, ∃ n : ℕ, (T ^ (n + 1)) f - f ∈ V k := by
    intro f
    show (f : X.Fn A m) ∈ X.Ord τ θ U ↔ _
    rw [mem_ord_iff]
    constructor
    · rintro ⟨_, h⟩ k
      obtain ⟨n, hn⟩ := h k
      refine ⟨n, ?_⟩
      show (((T ^ (n + 1)) f - f : S) : X.Fn A m) ∈ X.valIn A m k
      rw [Submodule.coe_sub, hTpow]
      exact hn
    · intro h
      refine ⟨f.2, fun k => ?_⟩
      obtain ⟨n, hn⟩ := h k
      refine ⟨n, ?_⟩
      have h' : (((T ^ (n + 1)) f - f : S) : X.Fn A m) ∈ X.valIn A m k := hn
      rwa [Submodule.coe_sub, hTpow] at h'
  obtain ⟨hfin, hfree, hbij, hfilt, e, heO, heid, hconv⟩ :=
    ordAbs V T O hanti hm hm1 hTV hsep hcomp hlev hO
  let E := Submodule.comapSubtypeEquivOfLe hOS
  refine ⟨Module.Finite.equiv E, Module.Free.of_equiv E, ?_, ?_, ?_⟩
  · refine ⟨fun f hf => ?_, fun f hf g hg hfg => ?_, fun f hf => ?_⟩
    · exact hbij.mapsTo (show (⟨f, hOS hf⟩ : S) ∈ O from hf)
    · have := hbij.injOn (show (⟨f, hOS hf⟩ : S) ∈ O from hf) (show (⟨g, hOS hg⟩ : S) ∈ O from hg)
        (Subtype.ext hfg)
      exact congrArg Subtype.val this
    · obtain ⟨y, hy, hTy⟩ := hbij.surjOn (show (⟨f, hOS hf⟩ : S) ∈ O from hf)
      exact ⟨y.1, hy, congrArg Subtype.val hTy⟩
  · intro j f hf
    have h1 := hfilt j (E.symm f) hf
    have h2 : E (E.symm f) ∈ Submodule.map E.toLinearMap (maximalIdeal A ^ j • ⊤) :=
      Submodule.mem_map_of_mem h1
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at h2
    simpa using h2
  · refine ⟨E.toLinearMap ∘ₗ LinearMap.codRestrict O e heO, ?_, ?_⟩
    · intro f hf
      exact congrArg Subtype.val (heid f hf)
    · intro f k
      obtain ⟨J, hJ⟩ := hconv f k
      refine ⟨J, fun j hj => ?_⟩
      have h' : (((T ^ j.factorial) f - e f : S) : X.Fn A m) ∈ X.valIn A m k := hJ j hj
      rw [Submodule.coe_sub, hTpow] at h'
      exact h'
end UpperTheory.V.Hi
