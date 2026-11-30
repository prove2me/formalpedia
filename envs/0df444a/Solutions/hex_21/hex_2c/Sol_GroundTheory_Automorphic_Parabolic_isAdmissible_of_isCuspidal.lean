-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isAdmissible_of_isCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:37.597827+00:00
-- url     : https://prove2.me/submissions/1e156b6a-b81d-4b6a-b364-f673922a347c

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Theorems.hex_fc.hex_3d.Thm_GroundTheory_Automorphic_Parabolic_fixedProj_act_of_normalizes
import Theorems.hex_24.hex_5a.Thm_GroundTheory_Automorphic_Parabolic_diagPow_add
import Theorems.hex_7c.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_diagPow_mem_center
import Theorems.hex_f2.hex_8b.Thm_GroundTheory_Automorphic_Parabolic_diagPow_conj_mem_congruenceSubgroup
import Theorems.hex_7c.hex_7b.Thm_GroundTheory_Automorphic_Parabolic_gap_or_bounded
import Theorems.hex_31.hex_22.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_of_isCuspidal
import Theorems.hex_30.hex_02.Thm_GroundTheory_Automorphic_Parabolic_apply_eq_or_gap
import Theorems.hex_98.hex_f0.Thm_GroundTheory_Automorphic_Parabolic_exists_subgroupOf_congruenceSubgroup_subset
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_eb.hex_c8.Thm_GroundTheory_Automorphic_GLnLocal_conj_mem_congruenceSubgroup
import Theorems.hex_ad.hex_ec.Thm_GroundTheory_Automorphic_GLnLocal_exists_pow_mul_mem_of_isCompact
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_06.hex_ca.Thm_GroundTheory_Automorphic_Parabolic_exists_eq_mul_diagPow_mul_levi
import Theorems.hex_b0.hex_2d.Thm_GroundTheory_Automorphic_Parabolic_isClosed_levi
import Theorems.hex_95.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_isCompact_subgroupOf_levi
import Theorems.hex_64.hex_4a.Thm_GroundTheory_Automorphic_Parabolic_isOpen_subgroupOf_levi
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_5c.hex_26.Thm_GroundTheory_Automorphic_exists_central_character
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_df.hex_36.Thm_GroundTheory_Automorphic_fixedVectors_antitone
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {σ : Representation ℂ (levi F n β) W} [σ.IsIrreducible]
    (hσ : IsSmooth σ) (hc : IsCuspidal σ) : IsAdmissible σ := by
  classical
  haveI : LocallyCompactSpace (levi F n β) :=
    isClosed_levi.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let KM : ℕ → Subgroup (levi F n β) := fun m => (congruenceSubgroup F n m).subgroupOf (levi F n β)
  have hKMc : ∀ m, IsCompact (KM m : Set (levi F n β)) := fun m =>
    isCompact_subgroupOf_levi (isCompact_congruenceSubgroup F n m)
  have hKMo : ∀ m, IsOpen (KM m : Set (levi F n β)) := fun m =>
    isOpen_subgroupOf_levi (isOpen_congruenceSubgroup F n m)
  have hKManti : ∀ {m m' : ℕ}, m ≤ m' → KM m' ≤ KM m := fun h x hx =>
    Subgroup.mem_subgroupOf.2 (congruenceSubgroup_antitone F n h (Subgroup.mem_subgroupOf.1 hx))
  obtain ⟨v, hv0⟩ := exists_ne_zero_of_isIrreducible (ρ := σ)

  have hspan : Submodule.span ℂ (Set.range fun g : levi F n β => σ g v) = ⊤ := by
    have hstable : ∀ g : levi F n β, Submodule.span ℂ (Set.range fun h : levi F n β => σ h v) ≤
        (Submodule.span ℂ (Set.range fun h : levi F n β => σ h v)).comap (σ g) := by
      intro g
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp [map_mul, Module.End.mul_apply]⟩
    let Wsub : Subrepresentation σ :=
      ⟨Submodule.span ℂ (Set.range fun h : levi F n β => σ h v), fun g _ hx => hstable g hx⟩
    have hW : Wsub = ⊤ := (eq_bot_or_eq_top Wsub).resolve_left fun h => hv0 (by
      have hvW : v ∈ Wsub.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
      rw [h] at hvW
      exact (Submodule.mem_bot ℂ).1 hvW)
    exact congrArg Subrepresentation.toSubmodule hW
  obtain ⟨m₀, hm₀⟩ := exists_subgroupOf_congruenceSubgroup_subset
    ((hσ v).mem_nhds (one_mem (stabilizerOf σ v)))
  have hvm₀ : v ∈ fixedVectors σ (KM m₀) := fun k hk => hm₀ hk
  suffices hmain : ∀ m, m₀ ≤ m → FiniteDimensional ℂ (fixedVectors σ (KM m)) by
    refine ⟨hσ, fun K hKc hKo => ?_⟩
    obtain ⟨m₁, hm₁⟩ := exists_subgroupOf_congruenceSubgroup_subset (hKo.mem_nhds K.one_mem)
    have hle : KM (max m₀ m₁) ≤ K := fun x hx => hm₁ (hKManti (le_max_right _ _) hx)
    have := hmain (max m₀ m₁) (le_max_left _ _)
    exact Submodule.finiteDimensional_of_le (fixedVectors_antitone _ hle)
  intro m hm
  set K := KM m with hKdef
  set e := fixedProj σ hσ (hKMc m) (hKMo m) with hedef
  have hvK : v ∈ fixedVectors σ K := fixedVectors_antitone _ (hKManti hm) hvm₀

  let K₀ : Subgroup (levi F n β) := (integralGL F n).subgroupOf (levi F n β)
  have hK₀c : IsCompact (K₀ : Set (levi F n β)) := isCompact_subgroupOf_levi (isCompact_integralGL F n)
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀c
  have hQ : Finite (K₀ ⧸ K.subgroupOf K₀) := by
    refine Subgroup.quotient_finite_of_isOpen _ ?_
    rw [Subgroup.coe_subgroupOf]
    exact (hKMo m).preimage continuous_subtype_val
  have := Fintype.ofFinite (K₀ ⧸ K.subgroupOf K₀)
  let R : Finset (levi F n β) :=
    Finset.univ.image fun q : K₀ ⧸ K.subgroupOf K₀ => ((Quotient.out q : K₀) : levi F n β)
  have hR : ∀ k ∈ K₀, ∃ r ∈ R, ∀ w ∈ fixedVectors σ K, σ k w = σ r w := by
    intro k hk
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk (⟨k, hk⟩ : K₀))),
      fun w hw => ?_⟩
    exact act_eq_of_mk_eq σ hw (a := ⟨k, hk⟩)
      (b := Quotient.out (QuotientGroup.mk (⟨k, hk⟩ : K₀) : K₀ ⧸ K.subgroupOf K₀))
      (QuotientGroup.out_eq' _).symm
  have hnorm : ∀ k ∈ K₀, ∀ x ∈ K, k * x * k⁻¹ ∈ K := fun k hk x hx =>
    Subgroup.mem_subgroupOf.2 (by
      simpa using conj_mem_congruenceSubgroup F n (Subgroup.mem_subgroupOf.1 hk)
        (Subgroup.mem_subgroupOf.1 hx))
  have hnorm' : ∀ k ∈ K₀, ∀ x ∈ K, k⁻¹ * x * k ∈ K := fun k hk x hx => by
    simpa using hnorm k⁻¹ (K₀.inv_mem hk) x hx
  have hecomm : ∀ k ∈ K₀, ∀ y : W, ((e (σ k y) : fixedVectors σ K) : W) =
      σ k (e y : fixedVectors σ K) := fun k hk y =>
    fixedProj_act_of_normalizes hσ (hKMc m) (hKMo m) (hnorm k hk) (hnorm' k hk) y

  let V₂ : Finset W := R.image fun r => σ r v

  have hU : ∀ S : Finset (Fin n), (∃ i j, β i = β j ∧ i ∈ S ∧ j ∉ S) → ∀ w : W,
      ∃ U : Finset (levi F n β), (∀ u ∈ U, (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun S)) ∧
        w ∈ Submodule.span ℂ {y | ∃ u ∈ U, ∃ x, y = σ u x - x} :=
    fun S hS w => exists_finset_of_isCuspidal hc hS w
  choose! Uf hUf1 hUf2 using hU
  let Uall : Finset (levi F n β) := Finset.univ.biUnion fun S : Finset (Fin n) => V₂.biUnion (Uf S)
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_isCompact F n
    (((Uall.image fun u : levi F n β => u.1) ∪ (Uall.image fun u : levi F n β => u.1⁻¹) :
      Finset (GL (Fin n) F)) : Set (GL (Fin n) F)).toFinite.isCompact
  have hbu : ∀ u ∈ Uall, ∀ i j, (uniformizer F : F) ^ t * (u : GL (Fin n) F) i j ∈ 𝒪[F] :=
    fun u hu => ht _ (by simp only [Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe]; exact Or.inl ⟨u, hu, rfl⟩)
  have hbu' : ∀ u ∈ Uall, ∀ i j,
      (uniformizer F : F) ^ t * ((u : GL (Fin n) F)⁻¹ : GL (Fin n) F) i j ∈ 𝒪[F] :=
    fun u hu => ht _ (by simp only [Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe]; exact Or.inr ⟨u, hu, rfl⟩)
  set C : ℤ := ((t + m : ℕ) : ℤ) + 1 with hCdef
  have hC : ((t + m : ℕ) : ℤ) < C := lt_add_one _
  have hC0 : 0 < C := by positivity

  let Nset : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (n * C)
  let T₀ : Finset W := (Nset ×ˢ V₂).image fun p =>
    ((e (σ ⟨Cartan.diagPow F n p.1, diagPow_mem_levi p.1⟩ p.2) : fixedVectors σ K) : W)
  let T : Finset W := (R ×ˢ T₀).image fun p => σ p.1 p.2
  have hT₀K : ∀ x ∈ T₀, x ∈ fixedVectors σ K := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    exact (e _).2
  have hclaim : ∀ g : levi F n β,
      ((e (σ g v) : fixedVectors σ K) : W) ∈ Submodule.span ℂ (T : Set W) := by
    intro g
    obtain ⟨μ, k₁, hk₁, k₂, hk₂, hg⟩ := exists_eq_mul_diagPow_mul_levi g.2
    set a : levi F n β := ⟨Cartan.diagPow F n μ, diagPow_mem_levi μ⟩ with hadef
    have hk₁K : (⟨k₁, hk₁.1⟩ : levi F n β) ∈ K₀ := Subgroup.mem_subgroupOf.2 hk₁.2
    have hk₂K : (⟨k₂, hk₂.1⟩ : levi F n β) ∈ K₀ := Subgroup.mem_subgroupOf.2 hk₂.2
    have hgeq : g = ⟨k₁, hk₁.1⟩ * a * ⟨k₂, hk₂.1⟩ := Subtype.ext hg
    obtain ⟨r₂, hr₂, hr₂v⟩ := hR _ hk₂K
    obtain ⟨r₁, hr₁, hr₁v⟩ := hR _ hk₁K
    have hwV : σ r₂ v ∈ V₂ := Finset.mem_image_of_mem _ hr₂
    have he : ((e (σ g v) : fixedVectors σ K) : W) =
        σ ⟨k₁, hk₁.1⟩ ((e (σ a (σ r₂ v)) : fixedVectors σ K) : W) := by
      rw [hgeq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hr₂v v hvK,
        hecomm _ hk₁K]
    rw [he]
    rcases gap_or_bounded (β := β) μ hC0 with
      ⟨θ, b, ⟨i, hib, hiθ⟩, ⟨j, hjb, hjθ⟩, hgap⟩ | hbd
    ·
      set S : Finset (Fin n) := Finset.univ.filter fun j => β j = b ∧ θ ≤ μ j with hSdef
      have hS : ∃ i j, β i = β j ∧ i ∈ S ∧ j ∉ S :=
        ⟨i, j, hib.trans hjb.symm, by simp [S, hib, hiθ], by simp [S, hjb, not_le.2 hjθ]⟩
      have hzero : ((e (σ a (σ r₂ v)) : fixedVectors σ K) : W) = 0 := by
        have hsp := hUf2 S hS (σ r₂ v)
        have hker : Submodule.span ℂ {y | ∃ u ∈ Uf S (σ r₂ v), ∃ x, y = σ u x - x} ≤
            LinearMap.ker ((fixedVectors σ K).subtype ∘ₗ e ∘ₗ σ a) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨u, hu, x, rfl⟩
          have huA : u ∈ Uall := Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _,
            Finset.mem_biUnion.2 ⟨σ r₂ v, hwV, hu⟩⟩
          have huN := hUf1 S hS (σ r₂ v) u hu
          have hconj : a * u * a⁻¹ ∈ K := by
            refine Subgroup.mem_subgroupOf.2 ?_
            have hco : ((a * u * a⁻¹ : levi F n β) : GL (Fin n) F) =
                Cartan.diagPow F n μ * (u : GL (Fin n) F) * (Cartan.diagPow F n μ)⁻¹ := rfl
            rw [hco]
            exact diagPow_conj_mem_congruenceSubgroup hC (apply_eq_or_gap hgap u.2 huN)
              (apply_eq_or_gap hgap ((levi F n β).inv_mem u.2)
                ((unipotentRadical F n _).inv_mem huN)) (hbu u huA) (hbu' u huA)
          simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            Submodule.coe_subtype, map_sub]
          have h1 : σ a (σ u x) = σ (a * u * a⁻¹) (σ a x) := by
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
              inv_mul_cancel_right]
          rw [h1, fixedProj_apply_act hσ (hKMc m) (hKMo m) hconj, sub_self]
        have := hker hsp
        simpa using this
      rw [hzero, map_zero]
      exact Submodule.zero_mem _
    ·
      let cb : α → ℤ := fun b => if h : ∃ k, β k = b then
        ((Finset.univ.filter fun k => β k = b).image μ).min' (by
          obtain ⟨k, hk⟩ := h
          exact ⟨μ k, Finset.mem_image_of_mem _ (by simp [hk])⟩) else 0
      have hcb_le : ∀ k, cb (β k) ≤ μ k := by
        intro k
        simp only [cb, dif_pos (⟨k, rfl⟩ : ∃ j, β j = β k)]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp))
      have hcb_mem : ∀ j, ∃ k, β k = β j ∧ cb (β j) = μ k := by
        intro j
        simp only [cb, dif_pos (⟨j, rfl⟩ : ∃ k, β k = β j)]
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.1
          (Finset.min'_mem ((Finset.univ.filter fun k => β k = β j).image μ) _)
        exact ⟨k, (Finset.mem_filter.1 hk).2, hkeq.symm⟩
      let c : Fin n → ℤ := fun j => cb (β j)
      let ν : Fin n → ℤ := μ - c
      have hν : ν ∈ Nset := by
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_Icc]
        obtain ⟨k, hk, hkeq⟩ := hcb_mem j
        have h1 := hcb_le j
        have h2 := hbd j k hk.symm
        constructor
        · show 0 ≤ μ j - cb (β j)
          linarith
        · show μ j - cb (β j) ≤ n * C
          linarith
      have hμ : μ = c + ν := by
        funext j
        simp [ν]
      have hz := diagPow_mem_center (F := F) (β := β) (c := c) (fun i j h => by simp [c, h])
      obtain ⟨lam, hlam⟩ := exists_central_character hσ hz
      have ha : a = ⟨Cartan.diagPow F n c, diagPow_mem_levi c⟩ *
          ⟨Cartan.diagPow F n ν, diagPow_mem_levi ν⟩ := by
        apply Subtype.ext
        show Cartan.diagPow F n μ = Cartan.diagPow F n c * Cartan.diagPow F n ν
        rw [← diagPow_add, ← hμ]
      have hmemT₀ : ((e (σ ⟨Cartan.diagPow F n ν, diagPow_mem_levi ν⟩ (σ r₂ v)) :
          fixedVectors σ K) : W) ∈ T₀ :=
        Finset.mem_image.2 ⟨(ν, σ r₂ v), Finset.mem_product.2 ⟨hν, hwV⟩, rfl⟩
      rw [ha, map_mul, Module.End.mul_apply, hlam, map_smul, Submodule.coe_smul, map_smul,
        hr₁v _ (hT₀K _ hmemT₀)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(r₁, _), Finset.mem_product.2 ⟨hr₁, hmemT₀⟩, rfl⟩)))
  have hle : fixedVectors σ K ≤ Submodule.span ℂ (T : Set W) := by
    intro x hx
    have hx' : x = ((e x : fixedVectors σ K) : W) :=
      (fixedProj_apply_of_mem hσ (hKMc m) (hKMo m) hx).symm
    rw [hx']
    have hxtop : x ∈ Submodule.span ℂ (Set.range fun g : levi F n β => σ g v) := by
      rw [hspan]
      exact Submodule.mem_top
    have hmap : Submodule.map ((fixedVectors σ K).subtype ∘ₗ e)
        (Submodule.span ℂ (Set.range fun g : levi F n β => σ g v)) ≤
          Submodule.span ℂ (T : Set W) := by
      rw [Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact hclaim g
    exact hmap ⟨x, hxtop, rfl⟩
  exact Submodule.finiteDimensional_of_le hle
end GroundTheory.Automorphic.Parabolic
