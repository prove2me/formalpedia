-- Prove2me | solution 1 for DiazModulus.finrank_pencil_ker_subalgebra_mul_add_ge
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:18.312598+00:00
-- url     : https://prove2.me/submissions/70e11565-1392-4619-a3b5-e3ce495c054e

import Mathlib
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree
import Theorems.hex_f8.hex_05.Thm_DiazModulus_residue_pairing_degreeLT_nondegenerate
import Theorems.hex_4d.hex_ea.Thm_DiazModulus_finrank_ker_mul_adjoinRoot_mk_le_natDegree

open Polynomial

namespace DiazModulus

/-- The residue functional `τ(mk f) = coeff_n (f % w)` is well defined and `k`-linear on `k[X]/(w)`. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge_aux_tau {k : Type*} [Field k] (w : k[X]) (n : ℕ) :
    ∃ τ : AdjoinRoot w →ₗ[k] k, ∀ f : k[X], τ (AdjoinRoot.mk w f) = (f % w).coeff n := by
  let τ₀ : k[X] →ₗ[k] k := (lcoeff k n).comp (modByMonicHom (w * C w.leadingCoeff⁻¹))
  have hτ₀ : ∀ f, τ₀ f = (f % w).coeff n := by
    intro f; simp [τ₀, mod_def]
  have hk : ∀ f g : k[X], AdjoinRoot.mk w f = AdjoinRoot.mk w g → τ₀ f = τ₀ g := by
    intro f g h
    rw [AdjoinRoot.mk_eq_mk, ← EuclideanDomain.mod_eq_zero] at h
    have : τ₀ (f - g) = 0 := by rw [hτ₀, h, coeff_zero]
    rwa [map_sub, sub_eq_zero] at this
  let s := Function.surjInv (AdjoinRoot.mk_surjective (g := w))
  have hs : ∀ a, AdjoinRoot.mk w (s a) = a := Function.surjInv_eq _
  refine ⟨{ toFun := fun a => τ₀ (s a), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro a b
    rw [← map_add]
    exact hk _ _ (by rw [hs, map_add, hs, hs])
  · intro c a
    simp only [RingHom.id_apply]
    rw [← map_smul]
    exact hk _ _ (by
      rw [hs]
      simp [Algebra.smul_def, AdjoinRoot.algebraMap_eq, hs])
  · intro f
    show τ₀ (s _) = _
    rw [← hτ₀]
    exact hk _ _ (hs _)

/-- (L1) on `A = k[X]/(w)`: the residue pairing is nondegenerate. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge_aux_nondeg {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ)
    (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ) (τ : AdjoinRoot w →ₗ[k] k)
    (hτ : ∀ f : k[X], τ (AdjoinRoot.mk w f) = (f % w).coeff (ρ - 1)) :
    ∀ a : AdjoinRoot w, (∀ u, τ (a * u) = 0) → a = 0 := by
  intro a ha
  obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective a
  have hmk : AdjoinRoot.mk w (s % w) = AdjoinRoot.mk w s := by
    rw [AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨-(s / w), by ring⟩
  have hdeg : s % w ∈ degreeLT k ρ := by
    rw [mem_degreeLT]
    have := degree_mod_lt s hw
    rwa [degree_eq_natDegree hw, hρ] at this
  have h0 := residue_pairing_degreeLT_nondegenerate w hw ρ hρ h1 (s % w) hdeg (by
    intro f _
    rw [← hτ, map_mul, hmk, mul_comm]
    exact ha _)
  rw [← hmk, h0, map_zero]

/-- (i)+(ii) of the plan: `codim V ≤ 3p − ρ + deg δ`, where
`V = {y : a₁ y ∈ B ∧ a₂ y ∈ B}`, via the relations `(q̄₂ b, −q̄₁ b)`, `b ∈ B`, and duality. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge_aux_codim {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (B : Subalgebra k A) (p D : ℕ)
    (hp : Module.finrank k A = Module.finrank k B + p) (τ : A →ₗ[k] k)
    (hτ : ∀ a : A, (∀ u, τ (a * u) = 0) → a = 0)
    (a₁ a₂ d s t : A) (hst : s * a₁ + t * a₂ = 1)
    (hB₁ : ∀ b ∈ B, τ (d * a₁ * b) = 0) (hB₂ : ∀ b ∈ B, τ (d * a₂ * b) = 0)
    (hD : Module.finrank k (LinearMap.ker (LinearMap.mulLeft k d)) ≤ D) :
    2 * Module.finrank k A ≤ Module.finrank k
      (((Subalgebra.toSubmodule B).prod (Subalgebra.toSubmodule B)).comap
        ((LinearMap.mulLeft k a₁).prod (LinearMap.mulLeft k a₂))) + 3 * p + D := by
  set B' := Subalgebra.toSubmodule B with hB'
  set E := B'.prod B' with hE
  set φ := (LinearMap.mulLeft k a₁).prod (LinearMap.mulLeft k a₂) with hφ
  set V := E.comap φ with hV
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy1 : a₁ * y = 0 := congrArg Prod.fst hy
    have hy2 : a₂ * y = 0 := congrArg Prod.snd hy
    calc y = (s * a₁ + t * a₂) * y := by rw [hst, one_mul]
      _ = s * (a₁ * y) + t * (a₂ * y) := by ring
      _ = 0 := by rw [hy1, hy2]; ring
  let Λ : A →ₗ[k] Module.Dual k (A × A) :=
    LinearMap.mk₂ k (fun b u => τ (d * a₂ * b * u.1) - τ (d * a₁ * b * u.2))
      (by intros; simp only [mul_add, add_mul, map_add]; ring)
      (by intros; simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_sub])
      (by intros; simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
      (by intros; simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul, smul_sub])
  have hΛ : ∀ b u, Λ b u = τ (d * a₂ * b * u.1) - τ (d * a₁ * b * u.2) := fun _ _ => rfl
  set M := LinearMap.range (Λ ∘ₗ B'.subtype) with hM
  have hle : E ⊔ LinearMap.range φ ≤ M.dualCoannihilator := by
    apply sup_le
    · intro x hx
      rw [Submodule.mem_dualCoannihilator]
      rintro ψ ⟨⟨b, hb⟩, rfl⟩
      rw [hE, Submodule.mem_prod] at hx
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hΛ]
      have hb1 : b * x.1 ∈ B := B.mul_mem hb hx.1
      have hb2 : b * x.2 ∈ B := B.mul_mem hb hx.2
      rw [mul_assoc (d * a₂), mul_assoc (d * a₁), hB₂ _ hb1, hB₁ _ hb2, sub_zero]
    · rintro x ⟨y, rfl⟩
      rw [Submodule.mem_dualCoannihilator]
      rintro ψ ⟨⟨b, hb⟩, rfl⟩
      show τ (d * a₂ * b * (a₁ * y)) - τ (d * a₁ * b * (a₂ * y)) = 0
      rw [show d * a₂ * b * (a₁ * y) = d * a₁ * b * (a₂ * y) by ring, sub_self]
  -- dimension bookkeeping
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq M
  have h2 : Module.finrank k ↥(E ⊔ LinearMap.range φ) ≤
      Module.finrank k ↥M.dualCoannihilator := Submodule.finrank_mono hle
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq E (LinearMap.range φ)
  have h4 : Module.finrank k ↥(E ⊓ LinearMap.range φ) = Module.finrank k V := by
    rw [inf_comm, ← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective φ hφinj V).finrank_eq.symm
  have h5 : Module.finrank k ↥(LinearMap.range φ) = Module.finrank k A :=
    LinearMap.finrank_range_of_inj hφinj
  have h6 : Module.finrank k ↥E = 2 * Module.finrank k B := by
    have hr : E = LinearMap.range (B'.subtype.prodMap B'.subtype) := by
      rw [LinearMap.range_prodMap, Submodule.range_subtype]
    have hinj : Function.Injective (B'.subtype.prodMap B'.subtype) := by
      rw [LinearMap.coe_prodMap]
      exact Prod.map_injective.mpr ⟨B'.injective_subtype, B'.injective_subtype⟩
    rw [hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hB',
      Subalgebra.finrank_toSubmodule]
    ring
  have h7 : Module.finrank k (A × A) = 2 * Module.finrank k A := by
    rw [Module.finrank_prod]; ring
  have h8 := LinearMap.finrank_range_add_finrank_ker (Λ ∘ₗ B'.subtype)
  have h8' : Module.finrank k ↥B' = Module.finrank k B := Subalgebra.finrank_toSubmodule B
  have h9 : Module.finrank k ↥(LinearMap.ker (Λ ∘ₗ B'.subtype)) ≤
      Module.finrank k (LinearMap.ker (LinearMap.mulLeft k d)) := by
    have hmem : ∀ x : LinearMap.ker (Λ ∘ₗ B'.subtype),
        (B'.subtype ∘ₗ (LinearMap.ker (Λ ∘ₗ B'.subtype)).subtype) x ∈
          LinearMap.ker (LinearMap.mulLeft k d) := by
      rintro ⟨⟨b, hb⟩, hker⟩
      rw [LinearMap.mem_ker] at hker
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.mem_ker, LinearMap.mulLeft_apply]
      have hz : ∀ u : A × A, Λ b u = 0 := by
        intro u
        have := congrArg (fun ψ : Module.Dual k (A × A) => ψ u) hker
        simpa using this
      have e2 : d * a₂ * b = 0 := hτ _ (fun u => by simpa [hΛ] using hz (u, 0))
      have e1 : d * a₁ * b = 0 := hτ _ (fun u => by simpa [hΛ] using hz (0, u))
      calc d * b = d * b * (s * a₁ + t * a₂) := by rw [hst, mul_one]
        _ = s * (d * a₁ * b) + t * (d * a₂ * b) := by ring
        _ = 0 := by rw [e1, e2]; ring
    clear h1 h2 h3 h4 h5 h6 h7 h8 h8'
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict _ (B'.subtype ∘ₗ (LinearMap.ker (Λ ∘ₗ B'.subtype)).subtype) hmem)
    intro x y hxy
    have := congrArg Subtype.val hxy
    simp only [LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at this
    exact Subtype.ext (Subtype.ext this)
  rw [h7] at h1
  rw [h8', ← hM] at h8
  omega

/-- Degree bookkeeping for the parametrisation `f = q₁′ x`. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge_aux_deg {k : Type*} [Field k] (a x : k[X]) (r' m : ℕ) (ha : a.natDegree ≤ r')
    (hx : x ∈ degreeLT k (m + 1 - r')) : a * x ∈ degreeLT k (m + 1) := by
  rw [mem_degreeLT] at *
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [degree_eq_natDegree hx0] at hx
  have hx' : x.natDegree < m + 1 - r' := by exact_mod_cast hx
  calc (a * x).degree ≤ ((a * x).natDegree : WithBot ℕ) := degree_le_natDegree
    _ < ((m + 1 : ℕ) : WithBot ℕ) := by
        have := natDegree_mul_le (p := a) (q := x)
        exact_mod_cast (by omega : (a * x).natDegree < m + 1)
    _ = (↑(m + 1) : WithBot ℕ) := rfl

/-- Elementary Lemma G, Proposition U (pencil form, any field): for independent `q₁, q₂` of degree
`≤ r` with classes in `B^⊥`, and `qᵢ = δ qᵢ′` with `q₁′, q₂′` coprime,
`dim {x : q₁′x, q₂′x ∈ N} ≥ (m + 1 − p) − (r + 2p − ρ)`. -/
theorem finrank_pencil_ker_subalgebra_mul_add_ge {k : Type*} [Field k] (m ρ p r : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (h1 : 1 ≤ ρ) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (q₁ q₂ : k[X]) (hq : LinearIndependent k ![q₁, q₂]) (hr₁ : q₁.natDegree ≤ r)
    (hr₂ : q₂.natDegree ≤ r)
    (hB₁ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₁) % w).coeff (ρ - 1) = 0)
    (hB₂ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₂) % w).coeff (ρ - 1) = 0)
    (δ q₁' q₂' : k[X]) (hd₁ : q₁ = δ * q₁') (hd₂ : q₂ = δ * q₂') (hcop : IsCoprime q₁' q₂') :
    m + 1 + ρ ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k q₁') ⊓ N.comap (LinearMap.mulLeft k q₂')) + r + 3 * p := by
  have hA : Module.finrank k (AdjoinRoot w) = ρ := (finrank_adjoinRoot_eq_natDegree w hw).trans hρ
  haveI : FiniteDimensional k (AdjoinRoot w) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨τ, hτ⟩ := finrank_pencil_ker_subalgebra_mul_add_ge_aux_tau w (ρ - 1)
  have hnd := finrank_pencil_ker_subalgebra_mul_add_ge_aux_nondeg w hw ρ hρ h1 τ hτ
  obtain ⟨s, t, hst⟩ := hcop
  obtain ⟨g₀, h₀, hg₀⟩ := hf₀
  have hq1 : q₁ ≠ 0 := by simpa using hq.ne_zero 0
  have hδ : δ ≠ 0 := by rintro rfl; exact hq1 (by simp [hd₁])
  have hq1' : q₁' ≠ 0 := by rintro rfl; exact hq1 (by simp [hd₁])
  have hq2' : q₂' ≠ 0 := by
    rintro rfl
    have : q₂ = 0 := by simp [hd₂]
    simpa [this] using hq.ne_zero 1
  have hdeg1 : δ.natDegree + q₁'.natDegree ≤ r := by
    rw [← natDegree_mul hδ hq1', ← hd₁]; exact hr₁
  have hdeg2 : δ.natDegree + q₂'.natDegree ≤ r := by
    rw [← natDegree_mul hδ hq2', ← hd₂]; exact hr₂
  set mk := AdjoinRoot.mk w with hmk
  -- (i)+(ii): the codimension of V
  have hV := finrank_pencil_ker_subalgebra_mul_add_ge_aux_codim B p δ.natDegree hp τ hnd (mk q₁') (mk q₂') (mk δ) (mk s) (mk t)
    (by rw [← map_mul, ← map_mul, ← map_add, hst, map_one])
    (by
      intro b hb
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
      rw [← map_mul, ← map_mul, mul_comm, ← hd₁, hτ]
      exact hB₁ f hb)
    (by
      intro b hb
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
      rw [← map_mul, ← map_mul, mul_comm, ← hd₂, hτ]
      exact hB₂ f hb)
    ((finrank_ker_mul_adjoinRoot_mk_le_natDegree w δ hw hδ))
  set V := ((Subalgebra.toSubmodule B).prod (Subalgebra.toSubmodule B)).comap
        ((LinearMap.mulLeft k (mk q₁')).prod (LinearMap.mulLeft k (mk q₂'))) with hVdef
  rw [hA] at hV
  -- (iii): X = {x ∈ P_{m − r′} : x̂ ∈ V} lies in the pencil kernel
  set r' := r - δ.natDegree with hr'
  set L := m + 1 - r' with hL
  let e : k[X] →ₗ[k] AdjoinRoot w :=
    LinearMap.mulRight k (mk g₀) ∘ₗ (AdjoinRoot.mkₐ w).toLinearMap
  have he : ∀ x, e x = mk x * mk g₀ := fun x => rfl
  have hg₀f₀ : mk g₀ * mk f₀ = 1 := by
    rw [← map_mul]
    have : mk (g₀ * f₀ + h₀ * w) = 1 := by rw [hg₀, map_one]
    rwa [map_add, map_mul (f := mk) h₀, hmk, AdjoinRoot.mk_self, mul_zero, add_zero] at this
  set D := degreeLT k L with hD
  let F := V.mkQ ∘ₗ e ∘ₗ D.subtype
  set K := N.comap (LinearMap.mulLeft k q₁') ⊓ N.comap (LinearMap.mulLeft k q₂') with hK
  have hKle : K ≤ degreeLT k (m + 1) := by
    intro x hx
    have hx1 : q₁' * x ∈ degreeLT k (m + 1) := ((hN _).1 hx.1).1
    rw [mem_degreeLT] at hx1 ⊢
    calc x.degree ≤ q₁'.degree + x.degree := le_add_of_nonneg_left (zero_le_degree_iff.mpr hq1')
      _ = (q₁' * x).degree := (degree_mul).symm
      _ < _ := hx1
  haveI : FiniteDimensional k ↥(degreeLT k (m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (m + 1)).symm
  haveI : FiniteDimensional k ↥K := Submodule.finiteDimensional_of_le hKle
  haveI : FiniteDimensional k ↥D := LinearEquiv.finiteDimensional (degreeLTEquiv k L).symm
  have hDfin : Module.finrank k ↥D = L := by
    rw [(degreeLTEquiv k L).finrank_eq, Module.finrank_fin_fun]
  have hmemK : ∀ x : LinearMap.ker F, ((x : D) : k[X]) ∈ K := by
    rintro ⟨⟨x, hxD⟩, hx⟩
    rw [LinearMap.mem_ker] at hx
    simp only [F, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [hVdef, Submodule.mem_comap, Submodule.mem_prod] at hx
    simp only [LinearMap.prod_apply, Pi.prod, LinearMap.mulLeft_apply, he,
      Subalgebra.mem_toSubmodule] at hx
    have key : ∀ a : k[X], a.natDegree ≤ r' → mk a * (mk x * mk g₀) ∈ B →
        a * x ∈ N := by
      intro a ha hb
      rw [hN]
      refine ⟨finrank_pencil_ker_subalgebra_mul_add_ge_aux_deg a x r' m ha hxD, _, hb, ?_⟩
      rw [map_mul, mul_assoc, mul_assoc, hg₀f₀, mul_one]
    exact ⟨key q₁' (by omega) hx.1, key q₂' (by omega) hx.2⟩
  have hker : Module.finrank k ↥(LinearMap.ker F) ≤ Module.finrank k ↥K := by
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict K (D.subtype ∘ₗ (LinearMap.ker F).subtype) hmemK)
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext this)
  have hrn := LinearMap.finrank_range_add_finrank_ker F
  have hrange : Module.finrank k ↥(LinearMap.range F) ≤ Module.finrank k (AdjoinRoot w ⧸ V) :=
    Submodule.finrank_le _
  have hquot := Submodule.finrank_quotient_add_finrank V
  rw [hA] at hquot
  rw [hDfin] at hrn
  have hdr : δ.natDegree ≤ r := by omega
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m ρ p r : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ)
    (h1 : 1 ≤ ρ) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (q₁ q₂ : k[X]) (hq : LinearIndependent k ![q₁, q₂]) (hr₁ : q₁.natDegree ≤ r)
    (hr₂ : q₂.natDegree ≤ r)
    (hB₁ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₁) % w).coeff (ρ - 1) = 0)
    (hB₂ : ∀ f : k[X], AdjoinRoot.mk w f ∈ B → ((f * q₂) % w).coeff (ρ - 1) = 0)
    (δ q₁' q₂' : k[X]) (hd₁ : q₁ = δ * q₁') (hd₂ : q₂ = δ * q₂') (hcop : IsCoprime q₁' q₂') :
    m + 1 + ρ ≤ Module.finrank k ↥(N.comap (LinearMap.mulLeft k q₁') ⊓ N.comap (LinearMap.mulLeft k q₂')) + r + 3 * p :=
  DiazModulus.finrank_pencil_ker_subalgebra_mul_add_ge m ρ p r w f₀ hw hρ h1 hf₀ B hp N hN q₁ q₂ hq hr₁ hr₂ hB₁ hB₂ δ q₁' q₂' hd₁ hd₂ hcop
