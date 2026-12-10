-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.corollary_1_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T16:10:51.107132+00:00
-- url     : https://prove2.me/submissions/4d341b5f-cce5-4e95-ba1f-70f94b60518e

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl
open scoped MonoidAlgebra

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem intertwining_asAlgebraHom_apply (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : Representation.IntertwiningMap σ ρ) (a : MonoidAlgebra ℂ G) (v : W) :
    f.toLinearMap (σ.asAlgebraHom a v) = ρ.asAlgebraHom a (f.toLinearMap v) := by
  classical
  have h1 : ∀ g : G, f.toLinearMap (σ g v) = ρ g (f.toLinearMap v) := by
    intro g
    have h2 := LinearMap.congr_fun (f.isIntertwining' g) v
    simpa using h2
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    exact h1 g
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha]

theorem schur_scalar (σ : Representation ℂ G W) [σ.IsIrreducible] [FiniteDimensional ℂ W]
    (f : Representation.IntertwiningMap σ σ) : ∃ c : ℂ, f.toLinearMap = c • LinearMap.id := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 f
  refine ⟨c, ?_⟩
  have h : f = algebraMap ℂ _ c := hc.symm
  rw [h]
  have h2 : (algebraMap ℂ (Representation.IntertwiningMap σ σ) c).toLinearMap =
      c • (1 : Representation.IntertwiningMap σ σ).toLinearMap := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h2]
  have h1lm : (1 : Representation.IntertwiningMap σ σ).toLinearMap = LinearMap.id := rfl
  rw [h1lm]

theorem asAlgebraHom_smul_id_of_central (σ : Representation ℂ G W) [σ.IsIrreducible]
    [FiniteDimensional ℂ W] (a : MonoidAlgebra ℂ G)
    (ha : ∀ b : MonoidAlgebra ℂ G, b * a = a * b) :
    ∃ c : ℂ, σ.asAlgebraHom a = c • LinearMap.id := by
  classical
  let f : Representation.IntertwiningMap σ σ :=
    { toLinearMap := σ.asAlgebraHom a
      isIntertwining' := by
        intro g
        have h := ha (MonoidAlgebra.of ℂ G g)
        have h2 := congrArg σ.asAlgebraHom h
        simp only [map_mul, Representation.asAlgebraHom_of] at h2
        ext v
        have h3 := LinearMap.congr_fun h2 v
        simpa [Module.End.mul_apply] using h3.symm }
  obtain ⟨c, hc⟩ := schur_scalar σ f
  exact ⟨c, hc⟩

noncomputable instance invertibleNatCardComplex : Invertible (Nat.card G : ℂ) :=
  ⟨(Nat.card G : ℂ)⁻¹, by simp, by simp⟩

theorem char_eq (σ : Representation ℂ G W) (g : G) :
    BipartiteQS.SchurWeyl.character σ g = Representation.character σ g := rfl

theorem charProjection_central (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    ∀ b : MonoidAlgebra ℂ G, b * charProjection τ = charProjection τ * b := by
  classical
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply]
    unfold charProjection
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ h : G, MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) =
        MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    have hterm2 : ∀ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) * MonoidAlgebra.single g (1 : ℂ) =
        MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_congr rfl (fun h _ => hterm2 h)]
    have hre1 : (∑ h : G, MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (g⁻¹ * h)) := by
      have hh := Equiv.sum_comp (Equiv.mulLeft g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (g⁻¹ * h)))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : g⁻¹ * (g * h) = h := by group
      simp [hgg]
    rw [hre1]
    have hre2 : (∑ h : G, MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (h * g⁻¹)) := by
      have hh := Equiv.sum_comp (Equiv.mulRight g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (h * g⁻¹)))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : (h * g) * g⁻¹ = h := by group
      simp [hgg]
    rw [hre2]
    apply Finset.sum_congr rfl; intro h _
    have hc1 : character τ (g⁻¹ * h) = character τ (h * g⁻¹) := by
      have hcm := Representation.char_mul_comm τ (g := h) (h := g⁻¹)
      exact hcm
    rw [hc1]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul r a ha =>
    simp only [smul_mul_assoc, mul_smul_comm, ha]

theorem trace_asAlgebraHom_single (σ : Representation ℂ G W) [FiniteDimensional ℂ W]
    (g : G) (c : ℂ) :
    LinearMap.trace ℂ W (σ.asAlgebraHom (MonoidAlgebra.single g c)) = c * Representation.character σ g := by
  simp [Representation.asAlgebraHom_single, Representation.character]

noncomputable def charProjInv (τ : Representation ℂ G U) : MonoidAlgebra ℂ G :=
  ∑ g : G, MonoidAlgebra.single g
    ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g⁻¹)

theorem charProjInv_central (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    ∀ b : MonoidAlgebra ℂ G, b * charProjInv τ = charProjInv τ * b := by
  classical
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply]
    unfold charProjInv
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ h : G, MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) =
        MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    have hterm2 : ∀ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * MonoidAlgebra.single g (1 : ℂ) =
        MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_congr rfl (fun h _ => hterm2 h)]
    have hre1 : (∑ h : G, MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * h)⁻¹) := by
      have hh := Equiv.sum_comp (Equiv.mulLeft g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * h)⁻¹))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : g⁻¹ * (g * h) = h := by group
      simp [hgg]
    rw [hre1]
    have hre2 : (∑ h : G, MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (h * g⁻¹)⁻¹) := by
      have hh := Equiv.sum_comp (Equiv.mulRight g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (h * g⁻¹)⁻¹))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : (h * g) * g⁻¹ = h := by group
      simp [hgg]
    rw [hre2]
    apply Finset.sum_congr rfl; intro h _
    have hc1 : Representation.character τ (g⁻¹ * h)⁻¹ = Representation.character τ (h * g⁻¹)⁻¹ := by
      have hcm := Representation.char_mul_comm τ (g := h) (h := g⁻¹)
      have hinv : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by group
      have hinv2 : (h * g⁻¹)⁻¹ = g * h⁻¹ := by group
      rw [hinv, hinv2]
      have hcm2 := Representation.char_mul_comm τ (g := h⁻¹) (h := g)
      exact hcm2.symm
    rw [hc1]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul r a ha =>
    simp only [smul_mul_assoc, mul_smul_comm, ha]

theorem asAlgebraHom_charProjInv_scalar (σ : Representation ℂ G W) [σ.IsIrreducible]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G U) [τ.IsIrreducible] [FiniteDimensional ℂ U] :
    ∃ c : ℂ, σ.asAlgebraHom (charProjInv τ) = c • LinearMap.id ∧
      (c ≠ 0 ↔ Nonempty (Representation.Equiv τ σ)) := by
  classical
  obtain ⟨c, hc⟩ := asAlgebraHom_smul_id_of_central σ (charProjInv τ) (charProjInv_central τ)
  refine ⟨c, hc, ?_⟩
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast ne_of_gt hpos
  have hcardF : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  have hdimW : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] σ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
    have hnt : Nontrivial W := IsSimpleModule.nontrivial ℂ[G] σ.asModule
    have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have hdimU : (Module.finrank ℂ U : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    have hnt : Nontrivial U := IsSimpleModule.nontrivial ℂ[G] τ.asModule
    have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have htrace : LinearMap.trace ℂ W (σ.asAlgebraHom (charProjInv τ)) =
      (Module.finrank ℂ W : ℂ) * c := by
    rw [hc]
    simp [LinearMap.trace_id, mul_comm]
  have htrace2 : LinearMap.trace ℂ W (σ.asAlgebraHom (charProjInv τ)) =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) *
        ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ := by
    unfold charProjInv
    rw [map_sum, map_sum]
    simp only [trace_asAlgebraHom_single]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have horth : (Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ =
      if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0 :=
    Representation.char_orthonormal σ τ
  have keyeq : (Module.finrank ℂ W : ℂ) * c =
      (Module.finrank ℂ U : ℂ) * (if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0) := by
    rw [← htrace, htrace2, hcardF]
    have hsum : ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ =
        (Nat.card G : ℂ) * (if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0) := by
      rw [← horth]
      field_simp
    rw [hsum]
    field_simp
  constructor
  · intro hc0
    by_contra hcon
    rw [if_neg hcon] at keyeq
    simp only [ne_eq, not_false_eq_true, mul_zero] at keyeq
    have h0 : (Module.finrank ℂ W : ℂ) * c = 0 := keyeq
    have hdisj := mul_eq_zero.mp h0
    rcases hdisj with h | h
    · exact hdimW h
    · exact hc0 h
  · intro hnon
    rw [if_pos hnon] at keyeq
    simp only [mul_one] at keyeq
    intro hc0
    rw [hc0, mul_zero] at keyeq
    exact hdimU keyeq.symm

theorem minimal_central_mul_eq_zero_or (p : MonoidAlgebra ℂ G) (hp : IsMinimalCentralProjection p)
    (q : MonoidAlgebra ℂ G) (hq_cent : ∀ a : MonoidAlgebra ℂ G, a * q = q * a) (hq_idem : q * q = q) :
    p * q = 0 ∨ p * q = p := by
  classical
  obtain ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ := hp
  by_cases h0 : p * q = 0
  · exact Or.inl h0
  · right
    by_contra hne
    -- p = p*q + p*(1-q), both central idempotents, p*q≠0, p*(1-q)=p-p*q≠0
    apply hpmin
    refine ⟨p * q, p * (1 - q), ?_, ?_, h0, ?_, ?_⟩
    · constructor
      · intro a
        calc a * (p * q) = (a * p) * q := by rw [mul_assoc]
          _ = p * (a * q) := by rw [hpcent a, mul_assoc]
          _ = p * (a * q) := rfl
          _ = p * (q * a) := by rw [hq_cent a]
          _ = (p * q) * a := by simp [mul_assoc]
      · calc (p * q) * (p * q) = p * (q * p) * q := by simp [mul_assoc]
          _ = p * (p * q) * q := by rw [← hpcent q]
          _ = (p * p) * (q * q) := by simp [mul_assoc]
          _ = p * q := by rw [hpidem, hq_idem]
    · constructor
      · intro a
        calc a * (p * (1 - q)) = (a * p) * (1 - q) := by rw [mul_assoc]
          _ = (p * a) * (1 - q) := by rw [hpcent a]
          _ = p * (a * (1 - q)) := by rw [mul_assoc]
          _ = p * ((1 - q) * a) := by
              have h1 : a * (1 - q) = (1 - q) * a := by
                have hq1 : a * q = q * a := hq_cent a
                calc a * (1 - q) = a - a * q := by simp [mul_sub]
                  _ = a - q * a := by rw [hq1]
                  _ = (1 - q) * a := by simp [sub_mul]
              rw [h1]
          _ = (p * (1 - q)) * a := by simp [mul_assoc]
      · have hcomm : q * p = p * q := hpcent q
        calc (p * (1 - q)) * (p * (1 - q)) = p * ((1 - q) * p) * (1 - q) := by simp [mul_assoc]
          _ = p * (p * (1 - q)) * (1 - q) := by
              have h1 : (1 - q) * p = p * (1 - q) := by
                calc (1 - q) * p = p - q * p := by simp [sub_mul]
                  _ = p - p * q := by rw [hcomm]
                  _ = p * (1 - q) := by simp [mul_sub]
              rw [h1]
          _ = (p * p) * ((1 - q) * (1 - q)) := by simp [mul_assoc]
          _ = p * (1 - q) := by
              have h1qq : (1 - q) * (1 - q) = 1 - q := by
                calc (1 - q) * (1 - q) = 1 - q - q + q * q := by simp [sub_mul, mul_sub]; abel
                  _ = 1 - q := by rw [hq_idem]; simp
              rw [hpidem, h1qq]
    · intro h1
      apply hne
      have : p * (1 - q) = p - p * q := by simp [mul_sub]
      rw [h1] at this
      -- this : 0 = p - p*q → p = p*q
      have := sub_eq_zero.mp this.symm
      exact this.symm
    · have : p * q + p * (1 - q) = p := by simp [← mul_add]
      exact this.symm

theorem charProjInv_idem (τ : Representation ℂ G U) [τ.IsIrreducible] [FiniteDimensional ℂ U] :
    charProjInv τ * charProjInv τ = charProjInv τ := by
  classical
  have hdimU : (Module.finrank ℂ U : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    have hnt : Nontrivial U := IsSimpleModule.nontrivial ℂ[G] τ.asModule
    have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast ne_of_gt hpos
  have hcardF : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  -- step 1: τ(charProjInv τ) = id, i.e. ∑_h χ(h⁻¹)τ(h) = (|G|/dτ) id as operators after scaling
  obtain ⟨c, hc, hciff⟩ := asAlgebraHom_charProjInv_scalar τ τ
  have hc1 : c = 1 := by
    have hnon : Nonempty (Representation.Equiv τ τ) := ⟨Representation.Equiv.refl τ⟩
    have hne := (hciff).mpr hnon
    -- trace: dτ * c = (dτ/|G|) ∑ χ(g)χ(g⁻¹) = dτ * 1 by orthonormality (σ=τ)
    have htrace : LinearMap.trace ℂ U (τ.asAlgebraHom (charProjInv τ)) =
        (Module.finrank ℂ U : ℂ) * c := by
      rw [hc]
      simp [LinearMap.trace_id, mul_comm]
    have htrace2 : LinearMap.trace ℂ U (τ.asAlgebraHom (charProjInv τ)) =
        (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) *
          ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ := by
      unfold charProjInv
      rw [map_sum, map_sum]
      simp only [trace_asAlgebraHom_single]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    have horth := Representation.char_orthonormal τ τ
    rw [if_pos ⟨Representation.Equiv.refl τ⟩] at horth
    have hsum : ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ = (Nat.card G : ℂ) := by
      have hh : (Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ = 1 := horth
      have hne : (Nat.card G : ℂ) ≠ 0 := hcard
      have h1 : (∑ g : G, Representation.character τ g * Representation.character τ g⁻¹) =
          (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹) := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1, hh, mul_one]
    rw [htrace2, hsum, hcardF] at htrace
    have hne : (Nat.card G : ℂ) ≠ 0 := hcard
    field_simp at htrace
    -- htrace should simplify to c = 1 or dτ*c=dτ
    have h2 : (Module.finrank ℂ U : ℂ) * c = (Module.finrank ℂ U : ℂ) := by
      have ht1 : c = 1 := htrace.symm
      rw [ht1, mul_one]
    have h3 : (Module.finrank ℂ U : ℂ) * (c - 1) = 0 := by
      rw [mul_sub, mul_one, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hdimU
    · exact sub_eq_zero.mp h
  -- step 2: convolution identity for characters
  have hconv : ∀ x : G, ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) =
      (Nat.card G : ℂ) / (Module.finrank ℂ U : ℂ) * Representation.character τ x := by
    intro x
    have hop : ∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h =
        LinearMap.id := by
      have h1 : τ.asAlgebraHom (charProjInv τ) = ∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h := by
        unfold charProjInv
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [Representation.asAlgebraHom_single]
      rw [hc1, one_smul] at hc
      rw [← hc, h1]
    have hopx : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        τ x := by
      have h2 : ∀ h : G, τ (h * x) = τ h ∘ₗ τ x := by
        intro h
        rw [map_mul]
        rfl
      have h3 : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h) ∘ₗ τ x = τ x := by
        rw [hop]
        simp
      rw [← h3]
      ext v
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro h _
      rw [h2 h]
      simp [LinearMap.smul_comp, LinearMap.comp_apply]
    have htr : LinearMap.trace ℂ U (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        Representation.character τ x := by
      rw [hopx]
      rfl
    rw [map_sum] at htr
    have htermtr : ∀ h : G, LinearMap.trace ℂ U (((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * Representation.character τ (h * x) := by
      intro h
      rw [map_smul]
      simp [Representation.character, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun h _ => htermtr h)] at htr
    have hne1 : (Fintype.card G : ℂ) ≠ 0 := by rw [hcardF]; exact hcard
    have hne2 : (Module.finrank ℂ U : ℂ) ≠ 0 := hdimU
    have hsum2 : ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) =
        (Fintype.card G : ℂ) / (Module.finrank ℂ U : ℂ) * Representation.character τ x := by
      have h1 : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * Representation.character τ (h * x)) =
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)) * ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      rw [h1] at htr
      field_simp at htr ⊢
      linear_combination htr
    rw [hcardF] at hsum2
    exact hsum2
  -- step 3: coeff computation
  apply MonoidAlgebra.ext
  -- goal is coeff finsupp equality; use Finsupp.ext pointwise below via `ext x`? MonoidAlgebra.ext reduces to coeff eq; then apply Finsupp.ext
  have hcoeffq : ∀ y : G, (charProjInv τ).coeff y =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ y⁻¹ := by
    intro y
    unfold charProjInv
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem
      exact absurd (Finset.mem_univ y) hmem
  ext x
  -- coeff of q*q at x: ∑_{g} coeff_g * coeff_{g⁻¹x}... use MonoidAlgebra.coeff_mul
  have hmul : (charProjInv τ * charProjInv τ).coeff x =
      ∑ g : G, (charProjInv τ).coeff g * (charProjInv τ).coeff (g⁻¹ * x) := by
    classical
    have hsum : ∀ (f : G →₀ ℂ) (F : G → ℂ → ℂ), (∀ g, F g (0:ℂ) = 0) → f.sum F = ∑ g : G, F g (f g) := by
      intro f F hF
      rw [Finsupp.sum]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      have hg0 : f g = 0 := by simpa using hg
      rw [hg0, hF]
    rw [MonoidAlgebra.coeff_mul, hsum _ _ (by intro g; simp)]
    apply Finset.sum_congr rfl
    intro g _
    rw [hsum _ _ (by intro h; simp)]
    rw [Finset.sum_eq_single (g⁻¹ * x)]
    · rw [if_pos (by group : g * (g⁻¹ * x) = x)]
    · intro h _ hh
      rw [if_neg]
      intro hprod
      apply hh
      calc h = g⁻¹ * (g * h) := by group
        _ = g⁻¹ * x := by rw [hprod]
    · simp
  rw [hmul]
  rw [Finset.sum_congr rfl (fun g _ => by rw [hcoeffq g, hcoeffq (g⁻¹ * x)])]
  -- = ∑_g (d/|G|)² χ(g⁻¹) χ((g⁻¹x)⁻¹) = (d/|G|)² ∑_g χ(g⁻¹) χ(x⁻¹g)
  have hterm : ∀ g : G, (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g⁻¹ *
        ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * x)⁻¹) =
      ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)) ^ 2 * (Representation.character τ g⁻¹ * Representation.character τ (x⁻¹ * g)) := by
    intro g
    have hinv : (g⁻¹ * x)⁻¹ = x⁻¹ * g := by group
    rw [hinv]
    ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  rw [← Finset.mul_sum]
  have hre : (∑ g : G, Representation.character τ g⁻¹ * Representation.character τ (x⁻¹ * g)) =
      ∑ g : G, Representation.character τ g⁻¹ * Representation.character τ (g * x⁻¹) := by
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    have hcm := Representation.char_mul_comm τ (g := g) (h := x⁻¹)
    exact hcm
  rw [hre, hconv x⁻¹]
  rw [hcoeffq x]
  have hne1 : (Fintype.card G : ℂ) ≠ 0 := by rw [hcardF]; exact hcard
  have hne2 : (Module.finrank ℂ U : ℂ) ≠ 0 := hdimU
  have hcard' : (Nat.card G : ℂ) ≠ 0 := hcard
  field_simp
  rw [hcardF]

theorem smul_id_ne_zero {X : Type} [AddCommGroup X] [Module ℂ X] [Nontrivial X] {c : ℂ} (hc : c ≠ 0) :
    (c • LinearMap.id : X →ₗ[ℂ] X) ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have h1 := LinearMap.congr_fun h0 v
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact hc h
  · exact hv h

theorem associated_unique {p : MonoidAlgebra ℂ G} (hp : IsMinimalCentralProjection p)
    {σ : Representation ℂ G W} [σ.IsIrreducible] [FiniteDimensional ℂ W] (hσp : σ.asAlgebraHom p ≠ 0)
    {τ : Representation ℂ G U} [τ.IsIrreducible] [FiniteDimensional ℂ U] (hτp : τ.asAlgebraHom p ≠ 0) :
    Nonempty (Representation.Equiv τ σ) := by
  classical
  obtain ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ := hp
  obtain ⟨cσ, hcσ⟩ := asAlgebraHom_smul_id_of_central σ p hpcent
  have hcσne : cσ ≠ 0 := by
    intro h0
    apply hσp
    rw [hcσ, h0, zero_smul]
  obtain ⟨cτ, hcτ, hcτiff⟩ := asAlgebraHom_charProjInv_scalar σ τ
  obtain ⟨dτ, hdτ, hdτiff⟩ := asAlgebraHom_charProjInv_scalar τ τ
  haveI : Nontrivial W := by
    haveI : IsSimpleModule ℂ[G] σ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] σ.asModule
  haveI : Nontrivial U := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] τ.asModule
  have hdτne : dτ ≠ 0 := hdτiff.mpr ⟨Representation.Equiv.refl τ⟩
  have hτqne : τ.asAlgebraHom (charProjInv τ) ≠ 0 := by
    rw [hdτ]
    exact smul_id_ne_zero hdτne
  -- dichotomy for p * qτ
  have hdich := minimal_central_mul_eq_zero_or p ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ (charProjInv τ)
    (charProjInv_central τ) (charProjInv_idem τ)
  have hpq_ne_zero : p * charProjInv τ ≠ 0 := by
    intro h0
    apply hτp
    have h1 : τ.asAlgebraHom (p * charProjInv τ) = 0 := by rw [h0]; simp
    rw [map_mul] at h1
    rw [hdτ] at h1
    -- τ(p) * (dτ • id) = dτ • τ(p) = 0, dτ≠0 ⇒ τ(p)=0 contradiction
    have h2 : dτ • τ.asAlgebraHom p = 0 := by
      have h3 : ∀ v : U, (τ.asAlgebraHom p) ((dτ • (LinearMap.id : U →ₗ[ℂ] U)) v) = dτ • (τ.asAlgebraHom p v) := by
        intro v
        simp
      have h4 : (τ.asAlgebraHom p) * (dτ • (LinearMap.id : U →ₗ[ℂ] U)) = dτ • τ.asAlgebraHom p := by
        ext v
        rw [Module.End.mul_apply, h3 v]
        rfl
      rw [← h4]
      exact h1
    exact (smul_eq_zero.mp h2).resolve_left hdτne
  have hpq : p * charProjInv τ = p := by
    rcases hdich with h | h
    · exact absurd h hpq_ne_zero
    · exact h
  -- σ(p) = σ(p*qτ) = σ(p)σ(qτ) = cσ • (cτ • id) = (cσ*cτ)•id; but σ(p)=cσ•id cσ≠0 ⇒ cτ≠0
  have hσq : σ.asAlgebraHom (charProjInv τ) ≠ 0 := by
    intro h0
    apply hσp
    have h1 : σ.asAlgebraHom (p * charProjInv τ) = σ.asAlgebraHom p := by rw [hpq]
    rw [map_mul, h0] at h1
    simp at h1
    exact h1.symm
  have hcτne : cτ ≠ 0 := by
    intro h0
    apply hσq
    rw [hcτ, h0, zero_smul]
  exact hcτiff.mp hcτne

theorem asAlgebraHom_p_eq_zero_of_not_equiv {p : MonoidAlgebra ℂ G} (hp : IsMinimalCentralProjection p)
    {σ : Representation ℂ G W} [σ.IsIrreducible] [FiniteDimensional ℂ W] (hσp : σ.asAlgebraHom p ≠ 0)
    {τ : Representation ℂ G U} [τ.IsIrreducible] [FiniteDimensional ℂ U]
    (hempty : IsEmpty (Representation.Equiv τ σ)) :
    τ.asAlgebraHom p = 0 := by
  classical
  by_contra hne
  have hnon := associated_unique hp hσp hne
  exact hempty.false hnon.some


theorem isotypic_eq_isotypicComponent (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [σ.IsIrreducible] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    isotypic ρ σ = (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ := by
  classical
  apply le_antisymm
  · intro x hx
    have key : ∀ y : V, y ∈ isotypic ρ σ → y ∈ (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ := by
      intro y hy
      unfold isotypic at hy
      refine Submodule.iSup_induction _ hy ?_ (motive := fun y => y ∈ (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ) ?_ ?_
      · intro f y hyf
        by_cases hf : f = 0
        · subst hf
          simp at hyf
          rw [hyf]
          exact Submodule.zero_mem _
        · haveI : IsSimpleModule ℂ[G] σ.asModule :=
            (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
          have hinj : Function.Injective f.toLinearMap := by
            have h := Representation.IsIrreducible.injective_or_eq_zero (ρ := σ) (σ := ρ) f
            rcases h with h | h
            · exact h
            · exfalso; apply hf; exact h
          set F : σ.asModule →ₗ[ℂ[G]] ρ.asModule :=
            Representation.IntertwiningMap.equivLinearMapAsModule σ ρ f with hFdef
          have hyF : y ∈ LinearMap.range F := hyf
          have hmem : (LinearMap.range F) ≤ isotypicComponent ℂ[G] ρ.asModule σ.asModule := by
            apply le_sSup
            exact ⟨(LinearEquiv.ofInjective F hinj).symm⟩
          exact hmem hyF
      · exact Submodule.zero_mem _
      · intro a b ha hb
        exact Submodule.add_mem _ ha hb
    exact key x hx
  · intro x hx
    have hstab : ∀ (g : G) (y : V), y ∈ isotypic ρ σ → ρ g y ∈ isotypic ρ σ := by
      intro g y hy
      have key : ∀ z : V, z ∈ isotypic ρ σ → ρ g z ∈ isotypic ρ σ := by
        intro z hz
        unfold isotypic at hz ⊢
        refine Submodule.iSup_induction _ hz ?_ (motive := fun z => ρ g z ∈ ⨆ f : Representation.IntertwiningMap σ ρ, LinearMap.range f.toLinearMap) ?_ ?_
        · intro f z hzf
          obtain ⟨w, hw⟩ := hzf
          rw [← hw]
          have h1 : ρ g (f.toLinearMap w) = f.toLinearMap (σ g w) := by
            have h2 := LinearMap.congr_fun (f.isIntertwining' g) w
            simpa using h2.symm
          rw [h1]
          exact Submodule.mem_iSup_of_mem f ⟨σ g w, rfl⟩
        · simp
        · intro a b ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      exact key y hy
    set Ssub : Subrepresentation ρ := ⟨isotypic ρ σ, fun g {z} hz => hstab g z hz⟩ with hSdef
    set N : Submodule ℂ[G] ρ.asModule := Subrepresentation.subrepresentationSubmoduleOrderIso Ssub with hNdef
    have hv' : (x : ρ.asModule) ∈ isotypicComponent ℂ[G] ρ.asModule σ.asModule := hx
    unfold isotypicComponent at hv'
    have hv'' := (Submodule.mem_sSup (R := ℂ[G]) (M := ρ.asModule)).mp hv'
    have hxN : (x : ρ.asModule) ∈ N := by
      apply hv''
      intro m hm
      obtain ⟨e⟩ := hm
      set F : σ.asModule →ₗ[ℂ[G]] ρ.asModule := m.subtype ∘ₗ e.symm.toLinearMap with hFdef
      set f : Representation.IntertwiningMap σ ρ :=
        (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm F with hfdef
      intro z hz
      have hz2 : z = F (e ⟨z, hz⟩) := by
        rw [hFdef]
        simp
      have hmem : (z : V) ∈ isotypic ρ σ := by
        have h3 : (F (e ⟨z, hz⟩ : σ.asModule) : V) = f.toLinearMap (e ⟨z, hz⟩ : W) := rfl
        have hmem2 : f.toLinearMap (e ⟨z, hz⟩ : W) ∈ isotypic ρ σ :=
          Submodule.mem_iSup_of_mem f ⟨(e ⟨z, hz⟩ : W), rfl⟩
        rw [← h3, ← hz2] at hmem2
        exact hmem2
      exact hmem
    exact hxN


theorem subrepToRep_irreducible (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule)
    [IsSimpleModule ℂ[G] N] :
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation.IsIrreducible := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  have hequiv : N ≃ₗ[ℂ[G]] τN.asModule := LinearEquiv.ofBijective F hFbij
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IsSimpleModule.congr hequiv.symm

theorem subrepToRep_equiv_iff (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule)
    (σ : Representation ℂ G W) :
    Nonempty (Representation.Equiv (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation σ) ↔
    Nonempty (N ≃ₗ[ℂ[G]] σ.asModule) := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  have E : N ≃ₗ[ℂ[G]] τN.asModule := LinearEquiv.ofBijective F hFbij
  constructor
  · rintro ⟨e⟩
    set Ft : τN.asModule →ₗ[ℂ[G]] σ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule τN σ e.toIntertwiningMap with hFtdef
    have hFtbij : Function.Bijective Ft := by
      have h1 : Function.Bijective (e.toIntertwiningMap) := by
        constructor
        · intro x y hxy
          exact e.injective hxy
        · intro z
          obtain ⟨x, hx⟩ := e.toLinearEquiv.surjective z
          exact ⟨x, hx⟩
      exact h1
    exact ⟨E.trans (LinearEquiv.ofBijective Ft hFtbij)⟩
  · rintro ⟨eN⟩
    -- G : τN.asModule →ₗ[ℂ[G]] σ.asModule := Ft ∘ E.symm... E : N ≃ τN.asModule, eN : N ≃ σ.asModule. G := eN ∘ E.symm
    set Gmod : τN.asModule →ₗ[ℂ[G]] σ.asModule := eN.toLinearMap ∘ₗ E.symm.toLinearMap with hGdef
    set f : Representation.IntertwiningMap τN σ :=
      (Representation.IntertwiningMap.equivLinearMapAsModule τN σ).symm Gmod with hfdef
    have hfbij : Function.Bijective f := by
      have hGbij : Function.Bijective Gmod := (eN.bijective).comp (E.symm.bijective)
      have h1 : ∀ x, f x = Gmod x := fun x => rfl
      constructor
      · intro x y hxy
        apply hGbij.injective
        rw [← h1 x, ← h1 y]
        exact hxy
      · intro z
        obtain ⟨x, hx⟩ := hGbij.surjective z
        exact ⟨x, by rw [h1 x]; exact hx⟩
    exact ⟨f.ofBijective hfbij⟩


theorem subrepToRep_asModule_equiv (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule) :
    Nonempty (N ≃ₗ[ℂ[G]] ((Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation).asModule) := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  exact ⟨LinearEquiv.ofBijective F hFbij⟩

theorem corollary_1_4_aux (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (p : MonoidAlgebra ℂ G) (hp : IsMinimalCentralProjection p)
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    (hσ : σ.IsIrreducible) (hσp : AssociatedWith σ p) :
    ρ.asAlgebraHom p * ρ.asAlgebraHom p = ρ.asAlgebraHom p ∧
      LinearMap.range (ρ.asAlgebraHom p) = isotypic ρ σ ∧
      ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
        (τ : Representation ℂ G W'), τ.IsIrreducible → IsEmpty (Representation.Equiv τ σ) →
          isotypic ρ τ ≤ LinearMap.ker (ρ.asAlgebraHom p) := by
  classical
  haveI := hσ
  obtain ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, hpidem]
  · -- range = isotypic σ
    haveI := hσ
    haveI : IsSemisimpleModule ℂ[G] ρ.asModule := inferInstance
    rw [isotypic_eq_isotypicComponent ρ σ]
    have hpcent' : p ∈ Submonoid.center (MonoidAlgebra ℂ G) := by
      rw [Submonoid.mem_center_iff]
      intro a
      exact hpcent a
    set Fp_int : Representation.IntertwiningMap ρ ρ :=
      Representation.IntertwiningMap.centralAlgebraMul ρ hpcent' with hFpdef
    set Fp : ρ.asModule →ₗ[ℂ[G]] ρ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ Fp_int with hFpdef2
    have hFp_apply : ∀ v, Fp v = ρ.asAlgebraHom p v := fun v => rfl
    have hrangeFp : LinearMap.range (ρ.asAlgebraHom p) =
        (LinearMap.range Fp).restrictScalars ℂ := rfl
    rw [hrangeFp]
    congr 1
    -- Goal (as ℂ[G]-submodules): range Fp = isotypicComponent ℂ[G] ρ.asModule σ.asModule
    have hFp_idem : Fp ∘ₗ Fp = Fp := by
      ext v
      simp only [LinearMap.comp_apply]
      rw [hFp_apply]
      have h1 : (ρ.asAlgebraHom p) ((ρ.asAlgebraHom p) (v : V)) = (ρ.asAlgebraHom (p * p)) (v : V) := by
        rw [map_mul]
        rfl
      rw [hpidem] at h1
      exact h1
    have hiso_invar : (isotypicComponent ℂ[G] ρ.asModule σ.asModule).IsFullyInvariant :=
      Submodule.IsFullyInvariant.isotypicComponent ℂ[G] ρ.asModule σ.asModule
    have hrange_invar : (LinearMap.range Fp).IsFullyInvariant := by
      intro F
      -- range Fp ≤ (range Fp).comap F? Need: ∀ x∈range Fp, F x ∈ range Fp. x=Fp y ⇒ F x = Fp (F y) since Fp commutes with all ℂ[G]-linear F? Fp is ℂ[G]-linear endo from algebra element p central: Fp = p • id as ℂ[G]-module endo? In ρ.asModule, Fp v = p • v. Any ℂ[G]-linear F commutes with p• : F (p•v) = p•(F v). So F(Fp y) = Fp (F y) ∈ range.
      intro x hx
      obtain ⟨y, hy⟩ := hx
      rw [Submodule.mem_comap]
      refine ⟨F y, ?_⟩
      rw [← hy]
      show Fp (F y) = F (Fp y)
      have h1 : ∀ v, Fp v = p • v := fun v => rfl
      rw [h1, h1, map_smul]
    -- isotypicComponent σ ⊆ range Fp
    have hσscalar : ∃ c : ℂ, c ≠ 0 ∧ σ.asAlgebraHom p = c • LinearMap.id := by
      obtain ⟨c, hc⟩ := asAlgebraHom_smul_id_of_central σ p hpcent
      refine ⟨c, ?_, hc⟩
      intro h0
      exact hσp (by rw [hc, h0, zero_smul])
    obtain ⟨cσ, hcσne, hcσ⟩ := hσscalar
    have hcomp_le_range : isotypicComponent ℂ[G] ρ.asModule σ.asModule ≤ LinearMap.range Fp := by
      unfold isotypicComponent
      apply sSup_le
      rintro m ⟨e⟩
      -- intertwining f : σ → ρ from e.symm ∘ subtype; range f = m; Fp ∘ f = f ∘ σ(p) = cσ • f, so range f ⊆ range Fp
      set Fm : σ.asModule →ₗ[ℂ[G]] ρ.asModule := m.subtype ∘ₗ e.symm.toLinearMap with hFmdef
      set f : Representation.IntertwiningMap σ ρ :=
        (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm Fm with hfdef
      have hrange_f : (LinearMap.range Fm).restrictScalars ℂ = (LinearMap.range f.toLinearMap) := rfl
      have hm_le : ∀ x : ρ.asModule, x ∈ m → x ∈ LinearMap.range Fp := by
        intro x hx
        -- f (e ⟨x,hx⟩) = x; Fp (f w) = f (σ(p) w) = cσ • f w = cσ • x; so x = Fp (cσ⁻¹ • f w) with w = e⟨x,hx⟩
        set w : W := e ⟨x, hx⟩ with hwdef
        have hfw : f.toLinearMap w = x := by
          show Fm w = x
          rw [hFmdef]
          simp [hwdef]
        have h1 : Fp (f.toLinearMap w) = cσ • x := by
          have h2 : ∀ (u : W), Fp (f.toLinearMap u) = f.toLinearMap (σ.asAlgebraHom p u) := by
            intro u
            have h3 := intertwining_asAlgebraHom_apply ρ σ f p u
            exact h3.symm
          have step1 : Fp (f.toLinearMap w) = f.toLinearMap (σ.asAlgebraHom p w) := h2 w
          have step2 : f.toLinearMap (σ.asAlgebraHom p w) = f.toLinearMap (cσ • w) := by
            rw [hcσ]
            simp
          have step3 : f.toLinearMap (cσ • w) = cσ • f.toLinearMap w :=
            map_smul f.toLinearMap cσ w
          have step4 : cσ • f.toLinearMap w = cσ • x := congrArg (fun y => cσ • y) hfw
          exact step1.trans (step2.trans (step3.trans step4))
        have h4 : Fp ((cσ⁻¹) • f.toLinearMap w) = x := by
          have hsm : Fp ((cσ⁻¹) • f.toLinearMap w) = (cσ⁻¹) • Fp (f.toLinearMap w) := by
            exact LinearMap.map_smul_of_tower Fp (cσ⁻¹) (f.toLinearMap w)
          rw [hsm, h1]
          simp [hcσne]
        exact ⟨(cσ⁻¹) • f.toLinearMap w, h4⟩
      exact hm_le
    -- range Fp ⊆ isotypicComponent σ: range fully invariant ⇒ sSup of components; each other component killed.
    have hrange_le : LinearMap.range Fp ≤ isotypicComponent ℂ[G] ρ.asModule σ.asModule := by
      obtain ⟨s, hs_sub, hs_eq⟩ := (isFullyInvariant_iff_sSup_isotypicComponents).mp hrange_invar
      rw [hs_eq]
      apply sSup_le
      intro tc htc
      have htc' : tc ∈ isotypicComponents ℂ[G] ρ.asModule := hs_sub htc
      obtain ⟨S, hSsimple, htc_eq⟩ := htc'
      by_cases hteq : tc = isotypicComponent ℂ[G] ρ.asModule σ.asModule
      · rw [hteq]
      · -- S is a simple ℂ[G]-submodule of ρ.asModule; let τS := Representation.ofModule ↥S, irreducible.
        -- Fp acts on tc = isotypicComponent S: show tc ≤ ker Fp via: Fp maps tc into tc (fully invariant? tc is isotypicComponent, fully invariant) and Fp|m=0 for simple m≅S by vanishing (τS not equiv σ since components distinct... need: if τS ≃ σ then S ≅ σ.asModule over ℂ[G] (via asModule equivs) then tc = σ-component by LinearEquiv.isotypicComponent_eq, contradiction).
        haveI : IsSimpleModule ℂ[G] σ.asModule := by
          haveI := hσ
          exact (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
        -- τS := subrep rep of S; show IsEmpty (Equiv τS σ), else components equal.
        haveI : IsSimpleModule ℂ[G] S := hSsimple
        set τS := (Subrepresentation.subrepresentationSubmoduleOrderIso.symm S).toRepresentation with hτSdef
        haveI : τS.IsIrreducible := subrepToRep_irreducible ρ S
        haveI : FiniteDimensional ℂ ↥(Subrepresentation.subrepresentationSubmoduleOrderIso.symm S).toSubmodule := inferInstance
        have hempty : IsEmpty (Representation.Equiv τS σ) := by
          constructor
          intro e
          obtain ⟨eS⟩ := (subrepToRep_equiv_iff ρ S σ).mp ⟨e⟩
          apply hteq
          rw [htc_eq]
          exact LinearEquiv.isotypicComponent_eq eS
        have hτp : τS.asAlgebraHom p = 0 :=
          asAlgebraHom_p_eq_zero_of_not_equiv ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ hσp hempty
        -- isotypic ρ τS ≤ ker ρ(p)
        have hvan : isotypic ρ τS ≤ LinearMap.ker (ρ.asAlgebraHom p) := by
          unfold isotypic
          apply iSup_le
          intro f
          rw [LinearMap.range_le_ker_iff]
          ext v
          simp only [LinearMap.comp_apply, LinearMap.zero_apply]
          have h1 := intertwining_asAlgebraHom_apply ρ τS f p v
          rw [hτp] at h1
          simp at h1
          exact h1.symm
        obtain ⟨E⟩ := subrepToRep_asModule_equiv ρ S
        have hcomp_eq : isotypicComponent ℂ[G] ρ.asModule τS.asModule =
            isotypicComponent ℂ[G] ρ.asModule S := LinearEquiv.isotypicComponent_eq E.symm
        have hker : ∀ x : ρ.asModule, x ∈ tc → Fp x = 0 := by
          intro x hx
          have hxiso : (x : V) ∈ isotypic ρ τS := by
            rw [isotypic_eq_isotypicComponent ρ τS, hcomp_eq]
            rw [htc_eq] at hx
            exact hx
          have hxker := hvan hxiso
          have hxker2 : ρ.asAlgebraHom p (x : V) = 0 := hxker
          rw [hFp_apply]
          exact hxker2
        intro x hx
        have hxR : x ∈ LinearMap.range Fp := by
          rw [hs_eq]
          exact Submodule.mem_sSup_of_mem htc hx
        obtain ⟨y, hy⟩ := hxR
        have hx0 : Fp x = 0 := hker x hx
        have : x = 0 := by
          have h1 : Fp x = x := by
            rw [← hy]
            have h2 := congrFun (congrArg DFunLike.coe hFp_idem) y
            simpa using h2
          rw [hx0] at h1
          exact h1.symm
        rw [this]
        exact Submodule.zero_mem _
    exact le_antisymm hrange_le hcomp_le_range 

  · intro W' _ _ _ τ hτirr hempty
    haveI := hτirr
    have hτp : τ.asAlgebraHom p = 0 := asAlgebraHom_p_eq_zero_of_not_equiv ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ hσp hempty
    unfold isotypic
    apply iSup_le
    intro f
    rw [LinearMap.range_le_ker_iff]
    ext v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have h1 := intertwining_asAlgebraHom_apply ρ τ f p v
    rw [hτp] at h1
    simp at h1
    exact h1.symm

end BipartiteQS.SchurWeyl

theorem solution (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (p : MonoidAlgebra ℂ G) (hp : BipartiteQS.SchurWeyl.IsMinimalCentralProjection p)
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    (hσ : σ.IsIrreducible) (hσp : BipartiteQS.SchurWeyl.AssociatedWith σ p) :
    ρ.asAlgebraHom p * ρ.asAlgebraHom p = ρ.asAlgebraHom p ∧
      LinearMap.range (ρ.asAlgebraHom p) = BipartiteQS.SchurWeyl.isotypic ρ σ ∧
      ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
        (τ : Representation ℂ G W'), τ.IsIrreducible → IsEmpty (Representation.Equiv τ σ) →
          BipartiteQS.SchurWeyl.isotypic ρ τ ≤ LinearMap.ker (ρ.asAlgebraHom p) :=
  BipartiteQS.SchurWeyl.corollary_1_4_aux G V ρ p hp W σ hσ hσp
