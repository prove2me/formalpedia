-- Prove2me | Definitions.hex_d1.hex_9a.Def_RPLib_FX_MoB_006
-- name    : RPLib_FX_MoB_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:23:30.395277+00:00
-- url     : https://prove2.me/theorems/d19ab171-abed-5cad-872c-32ca519911c8
-- title:
--   Katz's fourth-moment reduction, library file 006
-- statement:
--   File 006 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Larsen_M4`: S4-Larsen: the fourth moment `M4` and the scalar projection
--   * `S4.Def_RP_MomentB_Sch`: S4-MomentB, part 4: Schur for `End V` (field level)
--   * `S4.Def_RP_MomentB_Ad4`: S4-MomentB, item 7 link (field level): `M4 G ≤ dim (End (End V))_Γ`
--   * `S4.Def_RP_MomentB_Bch`: S4-MomentB, item 5(b) step 1: coinvariants of a reduction
--   * `S4.Def_RP_MomentB_Rex`: S4-MomentB, item 7 link: coinvariants are right exact
--   * `S4.Def_RP_MomentB_Red`: S4-MomentB, item 5(b): the bound `|(End T_k)_Γ| ≤ |O/λ|^(k+t)` for conjugation representations
--   * `S4.Def_RP_MomentB_Bse`: S4-MomentB, item 7 sheaf link (part 1): base change of `End (Matrix d d O)`
--   * `S4.Def_RP_MomentB_M4s`: S4-MomentB, item 7 sheaf link (part 3): `M4 ≤ k` from the coinvariants of `End (End T_Λ)`
--   * `S4.Def_RP_MomentB_Lnk`: S4-MomentB, item 7 sheaf link (part 2): `H²_c(A¹, End (End F)) ≅ (End (End T_Λ))_{π₁}`
--   * `S4.Def_RP_MomentB_Qd5`: S4-MomentB, item 6a algebra (part 2): `Φ` is an onto intertwiner; the coinvariant bound
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib

/-!
# Katz's fourth-moment bound, library file 006

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Larsen_M4`: S4-Larsen: the fourth moment `M4` and the scalar projection
* `S4.Def_RP_MomentB_Sch`: S4-MomentB, part 4: Schur for `End V` (field level)
* `S4.Def_RP_MomentB_Ad4`: S4-MomentB, item 7 link (field level): `M4 G ≤ dim (End (End V))_Γ`
* `S4.Def_RP_MomentB_Bch`: S4-MomentB, item 5(b) step 1: coinvariants of a reduction
* `S4.Def_RP_MomentB_Rex`: S4-MomentB, item 7 link: coinvariants are right exact
* `S4.Def_RP_MomentB_Red`: S4-MomentB, item 5(b): the bound `|(End T_k)_Γ| ≤ |O/λ|^(k+t)` for conjugation representations
* `S4.Def_RP_MomentB_Bse`: S4-MomentB, item 7 sheaf link (part 1): base change of `End (Matrix d d O)`
* `S4.Def_RP_MomentB_M4s`: S4-MomentB, item 7 sheaf link (part 3): `M4 ≤ k` from the coinvariants of `End (End T_Λ)`
* `S4.Def_RP_MomentB_Lnk`: S4-MomentB, item 7 sheaf link (part 2): `H²_c(A¹, End (End F)) ≅ (End (End T_Λ))_{π₁}`
* `S4.Def_RP_MomentB_Qd5`: S4-MomentB, item 6a algebra (part 2): `Φ` is an onto intertwiner; the coinvariant bound
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Larsen_M4 =====
section

/-!
# S4-Larsen: the fourth moment `M4` and the scalar projection

`adComm G = End_G(End V)` (endomorphisms of `Matrix n n K` commuting with `Ad(g)`, `g ∈ G`), `M4 G = finrank (adComm G)`
(= dim (V ⊗ V ⊗ V^∨ ⊗ V^∨)^G), the counting lemmas `adComm_eq_span` / `exists_coeffs` / `le_M4`, and the
equivariant projections `piK` (onto scalars) and `piSL` (onto `sl_n`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix

noncomputable section

namespace RamanujanPetersson.Larsen

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

section Comm

/-- `End_G(End V)`: endomorphisms of `Matrix n n K` commuting with `Ad(g)` for `g ∈ G`. -/
def adComm (G : Subgroup (Matrix.GeneralLinearGroup n K)) :
    Submodule K (Matrix n n K →ₗ[K] Matrix n n K) where
  carrier := {φ | ∀ g ∈ G, ∀ x : Matrix n n K,
    φ ((g : Matrix n n K) * x * ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)) =
      (g : Matrix n n K) * φ x * ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)}
  add_mem' := by
    intro φ ψ hφ hψ g hg x
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ g hg x, hψ g hg x, Matrix.mul_add, Matrix.add_mul]
  zero_mem' := by
    intro g _ x
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := by
    intro c φ hφ g hg x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ g hg x, Matrix.mul_smul, Matrix.smul_mul]

theorem mem_adComm {G : Subgroup (Matrix.GeneralLinearGroup n K)} {φ : Matrix n n K →ₗ[K] Matrix n n K} :
    φ ∈ adComm G ↔ ∀ g ∈ G, ∀ x : Matrix n n K,
      φ ((g : Matrix n n K) * x * ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)) =
        (g : Matrix n n K) * φ x * ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) :=
  Iff.rfl

/-- The fourth absolute moment `M4(G, V) = dim (V ⊗ V ⊗ V^∨ ⊗ V^∨)^G = dim End_G(End V)`. -/
def M4 (G : Subgroup (Matrix.GeneralLinearGroup n K)) : ℕ := Module.finrank K (adComm G)

end Comm

section PiK

end PiK

end RamanujanPetersson.Larsen

end

end

-- ===== S4.Def_RP_MomentB_Sch =====
section

/-!
# S4-MomentB, part 4: Schur for `End V` (field level)

The linear-algebra core of "Schur on `H^2_c(A^1, End F)`": if every endomorphism commuting with
`G ⊆ GL_n(K)` is a scalar (absolute irreducibility, e.g. `K0_SelfDual.schur` over an algebraically
closed field), then every conjugation-invariant linear functional on `End V = Matrix n n K` is a
multiple of the trace. Dually, the coinvariants `(End V)_G` have dimension `≤ 1`
(spanned by the image of the identity; the trace shows `= 1` when `n ≠ 0`).

* `trDual`, `eq_trace_mul`: every functional is `x ↦ tr(A x)`.
* `eq_of_trace_mul`: non-degeneracy of the trace pairing.
* `invariant_functional_eq_trace`: the Schur statement above.
* `invFun`, `invFun_le_span_trace`, `finrank_invFun_le_one`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

theorem eq_of_trace_mul {B C : Matrix n n K} (h : ∀ x : Matrix n n K, (B * x).trace = (C * x).trace) :
    B = C := by
  ext j i
  have := h (single i j 1)
  simpa [Matrix.trace_mul_single] using this

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Ad4 =====
section

/-!
# S4-MomentB, item 7 link (field level): `M4 G ≤ dim (End (End V))_Γ`

Let `Γ` act on `End (End V)`, `V = K^n`, by conjugation with `Ad g` for `g` in
`G ≤ GL n K` (`hρ`: every `ρ γ` is such a conjugation). The trace form identifies
`adComm G = End_G(End V)` with a space of `Γ`-invariant functionals, which are the dual
of the coinvariants. Hence `Larsen.M4 G ≤ finrank K (Coinvariants ρ)`: an upper bound
on the coinvariants (from `H^4_c`) bounds the fourth moment, feeding `alt_of_M4_le_two`.

* `adL g`: `x ↦ g x g⁻¹` on `Matrix n n K`; `adL_mul`, `adL_inv_mul`.
* `trFormL`: `φ ↦ (ψ ↦ tr(φ ∘ ψ))`, injective (`trFormL_injective`).
* `M4_le_finrank_coinv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.MomentB

open Module Representation

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- `Ad g : x ↦ g x g⁻¹` on `Matrix n n K`. -/
def adL (g : GL n K) : Matrix n n K →ₗ[K] Matrix n n K :=
  LinearMap.mulLeft K (g : Matrix n n K) ∘ₗ LinearMap.mulRight K ((g⁻¹ : GL n K) : Matrix n n K)

theorem adL_apply (g : GL n K) (x : Matrix n n K) :
    adL g x = (g : Matrix n n K) * x * ((g⁻¹ : GL n K) : Matrix n n K) := by
  simp [adL, Matrix.mul_assoc]

theorem adL_inv_mul (g : GL n K) : adL g⁻¹ * adL g = 1 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, adL_apply, adL_apply, inv_inv, Module.End.one_apply]
  simp only [← Matrix.mul_assoc]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]

/-- The trace form `φ ↦ (ψ ↦ tr(φ ∘ ψ))` on `End (Matrix n n K)`. -/
def trFormL : Module.End K (Matrix n n K) →ₗ[K] Module.Dual K (Module.End K (Matrix n n K)) :=
  (LinearMap.mul K (Module.End K (Matrix n n K))).compr₂ (LinearMap.trace K (Matrix n n K))

theorem trFormL_apply (φ ψ : Module.End K (Matrix n n K)) :
    trFormL φ ψ = LinearMap.trace K (Matrix n n K) (φ * ψ) := rfl

theorem trFormL_injective : Function.Injective (trFormL (n := n) (K := K)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  let b := Matrix.stdBasis K n n
  have key : LinearMap.toMatrix b b φ = 0 := by
    apply eq_of_trace_mul
    intro x
    have h := LinearMap.congr_fun hφ ((LinearMap.toMatrix b b).symm x)
    rw [trFormL_apply, LinearMap.zero_apply, LinearMap.trace_eq_matrix_trace K b,
      LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply] at h
    rw [h, Matrix.zero_mul, Matrix.trace_zero]
  exact (LinearMap.toMatrix b b).injective (key.trans (map_zero _).symm)

theorem M4_le_finrank_coinv {Γ : Type*} [Group Γ]
    (ρ : Representation K Γ (Module.End K (Matrix n n K))) (G : Subgroup (GL n K))
    (hρ : ∀ γ : Γ, ∃ g ∈ G, ∀ ψ, ρ γ ψ = adL g * ψ * adL g⁻¹) :
    Larsen.M4 G ≤ finrank K (Coinvariants ρ) := by
  have hle : (Larsen.adComm G).map trFormL ≤ (Coinvariants.ker ρ).dualAnnihilator := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hw
    rintro _ ⟨⟨γ, ψ⟩, rfl⟩
    obtain ⟨g, hg, hγ⟩ := hρ γ
    have hc : φ * adL g = adL g * φ := by
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply, Module.End.mul_apply, adL_apply, adL_apply]
      exact hφ g hg x
    simp only [hγ, map_sub, trFormL_apply]
    rw [sub_eq_zero, ← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc,
      LinearMap.trace_mul_comm, mul_assoc, mul_assoc, adL_inv_mul, mul_one]
  have h1 : finrank K (Larsen.adComm G) = finrank K ((Larsen.adComm G).map trFormL) :=
    (Submodule.equivMapOfInjective trFormL trFormL_injective _).finrank_eq
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank K (Coinvariants.ker ρ).dualAnnihilator =
      finrank K (Module.End K (Matrix n n K) ⧸ Coinvariants.ker ρ) := by
    rw [← (Submodule.dualQuotEquivDualAnnihilator (Coinvariants.ker ρ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  unfold Larsen.M4
  rw [h1]
  exact h2.trans h3.le

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Bch =====
section

/-!
# S4-MomentB, item 5(b) step 1: coinvariants of a reduction

If `f : V → W` is a surjective intertwining map onto a representation `τ` whose module is
killed by an ideal `I`, then `Coinvariants τ` is a quotient of `Coinvariants ρ ⧸ I • ⊤`.
In the application `V = End_O T`, `W = End (T / λ^n)`, `I = λ^n`: the coinvariants of the
reduction are bounded by `C / λ^n C`, `C = (End_O T)_π`.

* `coinvRed`: the surjection `Coinvariants ρ ⧸ I • ⊤ → Coinvariants τ`.
* `coinvRed_surjective`.
* `length_coinv_le_of_red`: `length (Coinvariants τ) ≤ length (Coinvariants ρ ⧸ I • ⊤)`.
* `card_coinv_le_of_red`: the same for `Nat.card` (finite quotient).
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Representation

variable {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The map `Coinvariants ρ → Coinvariants τ` induced by an intertwining linear map. -/
noncomputable def coinvOf (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) :
    Coinvariants ρ →ₗ[k] Coinvariants τ :=
  Coinvariants.lift ρ (Coinvariants.mk τ ∘ₗ f) (fun g => by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply]
    have h := congrArg (fun φ : V →ₗ[k] W => φ x) (hfi g)
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    rw [h, Coinvariants.mk_self_apply])

theorem coinvOf_mk (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) (x : V) :
    coinvOf ρ τ f hfi (Coinvariants.mk ρ x) = Coinvariants.mk τ (f x) := rfl

theorem smul_top_le_ker_coinvOf (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) (I : Ideal k)
    (hI : ∀ a ∈ I, ∀ w : W, a • w = 0) :
    I • (⊤ : Submodule k (Coinvariants ρ)) ≤ LinearMap.ker (coinvOf ρ τ f hfi) := by
  rw [Submodule.smul_le]
  intro a ha c _
  rw [LinearMap.mem_ker, map_smul]
  obtain ⟨w, hw⟩ := Coinvariants.mk_surjective τ (coinvOf ρ τ f hfi c)
  rw [← hw, ← map_smul, hI a ha w, map_zero]

/-- The surjection `Coinvariants ρ ⧸ I • ⊤ → Coinvariants τ`. -/
noncomputable def coinvRed (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) (I : Ideal k)
    (hI : ∀ a ∈ I, ∀ w : W, a • w = 0) :
    (Coinvariants ρ ⧸ I • (⊤ : Submodule k (Coinvariants ρ))) →ₗ[k] Coinvariants τ :=
  (I • (⊤ : Submodule k (Coinvariants ρ))).liftQ (coinvOf ρ τ f hfi)
    (smul_top_le_ker_coinvOf ρ τ f hfi I hI)

theorem coinvRed_surjective (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f)
    (I : Ideal k) (hI : ∀ a ∈ I, ∀ w : W, a • w = 0) :
    Function.Surjective (coinvRed ρ τ f hfi I hI) := by
  intro y
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective τ y
  obtain ⟨x, rfl⟩ := hf w
  exact ⟨Submodule.Quotient.mk (Coinvariants.mk ρ x), rfl⟩

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Rex =====
section

/-!
# S4-MomentB, item 7 link: coinvariants are right exact

If `f : V → W` is a surjective intertwining map with kernel inside `I • V` and `W` is
killed by `I` (so `W = V / I V`, in the application `T/λ^n`-valued tensors), then the
surjection `coinvRed : (V_Γ) / I (V_Γ) → W_Γ` of Def_RP_MomentB_Bch is injective, hence a
linear equivalence: `(V/IV)_Γ = V_Γ / I V_Γ`.

* `coinvRed_injective`, `coinvRedEquiv`, `card_coinv_red_eq`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Representation

variable {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem map_coinvKer_eq (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f) :
    (Coinvariants.ker ρ).map f = Coinvariants.ker τ := by
  unfold Coinvariants.ker
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨⟨g, x⟩, rfl⟩, rfl⟩
    refine ⟨(g, f x), ?_⟩
    have h := LinearMap.congr_fun (hfi g) x
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    simp only [map_sub, h]
  · rintro ⟨⟨g, w⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hf w
    refine ⟨ρ g x - x, ⟨(g, x), rfl⟩, ?_⟩
    have h := LinearMap.congr_fun (hfi g) x
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    simp only [map_sub, h]

theorem coinvRed_injective (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f)
    (I : Ideal k) (hI : ∀ a ∈ I, ∀ w : W, a • w = 0)
    (hker : LinearMap.ker f ≤ I • (⊤ : Submodule k V)) :
    Function.Injective (coinvRed ρ τ f hfi I hI) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective ρ c
  have h0 : Coinvariants.mk τ (f m) = 0 := hz
  have hmem : f m ∈ Coinvariants.ker τ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact h0
  rw [← map_coinvKer_eq ρ τ f hf hfi] at hmem
  obtain ⟨y, hy, hfy⟩ := hmem
  have hd : m - y ∈ I • (⊤ : Submodule k V) := hker (by
    rw [LinearMap.mem_ker, map_sub, hfy, sub_self])
  have hc : Coinvariants.mk ρ m = Coinvariants.mk ρ (m - y) := by
    rw [map_sub, sub_eq_self.mpr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  rw [Submodule.Quotient.mk_eq_zero, hc]
  have hmap : (I • (⊤ : Submodule k V)).map (Coinvariants.mk ρ) ≤
      I • (⊤ : Submodule k (Coinvariants ρ)) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hmap ⟨m - y, hd, rfl⟩

/-- `(V / I V)_Γ ≃ V_Γ / I V_Γ`. -/
noncomputable def coinvRedEquiv (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (hfi : ∀ g, f ∘ₗ ρ g = τ g ∘ₗ f)
    (I : Ideal k) (hI : ∀ a ∈ I, ∀ w : W, a • w = 0)
    (hker : LinearMap.ker f ≤ I • (⊤ : Submodule k V)) :
    (Coinvariants ρ ⧸ I • (⊤ : Submodule k (Coinvariants ρ))) ≃ₗ[k] Coinvariants τ :=
  LinearEquiv.ofBijective (coinvRed ρ τ f hfi I hI)
    ⟨coinvRed_injective ρ τ f hf hfi I hI hker, coinvRed_surjective ρ τ f hf hfi I hI⟩

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Red =====
section

/-!
# S4-MomentB, item 5(b): the bound `|(End T_k)_Γ| ≤ |O/λ|^(k+t)` for conjugation representations

`conjRepS R r` is the conjugation representation `x ↦ r γ * x * (r γ)⁻¹` of `Γ` on
`Matrix d d S`, `R`-linear for an `R`-algebra `S`. `redGL S r` reduces `r : Γ →* GL d O`
along `O → S`.

* `coinvEquivOf`, `coinvLinHomEquiv`: in a basis, the coinvariants of `End V` under
  `linHom σ σ` are those of `conjRepS R s` for the matrices `s` of `σ`.
* `card_coinv_conj_red_le`: for a DVR `O` with finite residue field, a quotient `O ↠ Λ`
  killed by `𝔪^k`, and `r : Γ →* GL d O` with scalar commutant (`hS`),
  `|Coinvariants (conjRepS Λ (redGL Λ r))| ≤ |κ|^(k+t)` where `t` bounds the length of the
  torsion of the `O`-coinvariants of `conjRepS O r` (independent of `k`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Module IsLocalRing Representation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The conjugation representation of `Γ` on `Matrix d d S` through `r : Γ →* GL d S`,
as an `R`-linear representation. -/
noncomputable def conjRepS (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Γ : Type*} [Group Γ] (r : Γ →* GL d S) : Representation R Γ (Matrix d d S) where
  toFun γ :=
    { toFun := fun x => (r γ : Matrix d d S) * x * ((r γ)⁻¹ : GL d S)
      map_add' := fun x y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' := fun γ δ => by
    apply LinearMap.ext
    intro x
    simp only [map_mul, mul_inv_rev, Units.val_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.mul_apply]
    simp only [Matrix.mul_assoc]

theorem conjRepS_apply (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Γ : Type*} [Group Γ] (r : Γ →* GL d S) (γ : Γ) (x : Matrix d d S) :
    conjRepS R r γ x = (r γ : Matrix d d S) * x * ((r γ)⁻¹ : GL d S) := rfl

/-- Reduction of `r : Γ →* GL d O` along `O → S`. -/
noncomputable def redGL {O : Type*} (S : Type*) [CommRing O] [CommRing S] [Algebra O S]
    {Γ : Type*} [Group Γ] (r : Γ →* GL d O) : Γ →* GL d S :=
  (Units.map (algebraMap O S).mapMatrix.toMonoidHom).comp r

theorem redGL_coe {O : Type*} (S : Type*) [CommRing O] [CommRing S] [Algebra O S]
    {Γ : Type*} [Group Γ] (r : Γ →* GL d O) (γ : Γ) :
    (redGL S r γ : Matrix d d S) = (r γ : Matrix d d O).map (algebraMap O S) := rfl

theorem redGL_coe_inv {O : Type*} (S : Type*) [CommRing O] [CommRing S] [Algebra O S]
    {Γ : Type*} [Group Γ] (r : Γ →* GL d O) (γ : Γ) :
    (((redGL S r γ)⁻¹ : GL d S) : Matrix d d S) =
      (((r γ)⁻¹ : GL d O) : Matrix d d O).map (algebraMap O S) := rfl

/-- Coinvariants are invariant under an intertwining linear equivalence. -/
noncomputable def coinvEquivOf {k Γ V W : Type*} [CommRing k] [Monoid Γ] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) (ρ : Representation k Γ V)
    (σ : Representation k Γ W) (h : ∀ g v, e (ρ g v) = σ g (e v)) :
    Coinvariants ρ ≃ₗ[k] Coinvariants σ :=
  let f : IntertwiningMap ρ σ :=
    { e.toLinearMap with isIntertwining' := fun g => by ext v; exact h g v }
  let f' : IntertwiningMap σ ρ :=
    { e.symm.toLinearMap with
      isIntertwining' := fun g => by
        ext w
        show e.symm (σ g w) = ρ g (e.symm w)
        rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply] }
  { Coinvariants.map _ _ f with
    invFun := Coinvariants.map _ _ f'
    left_inv := fun x => by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ x
      simp [f, f']
    right_inv := fun x => by
      obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective _ x
      simp [f, f'] }

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Bse =====
section

/-!
# S4-MomentB, item 7 sheaf link (part 1): base change of `End (Matrix d d O)`

For an `O`-algebra `S`, `baseEnd S : End_O (Matrix d d O) →ₗ[O] End_S (Matrix d d S)` extends an
`O`-linear endomorphism of matrices to `S`-matrices (on the standard basis). It intertwines the
conjugation-of-conjugation representations (`linHom` of `conjRepS`) of `r` and `redGL S r`
(`baseEnd_conj`); it is onto for `O ↠ S` (`baseEnd_surjective`); its image spans over a
fraction field (`span_range_baseEnd`); its kernel lies in `I • ⊤` when `ker (O → S) ⊆ I`
(`ker_baseEnd_le`). These are the lattice `ι` and the reduction `f` of `M4_le_of_card_coinv_red`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation

variable {O : Type*} [CommRing O] {d : Type*} [Fintype d] [DecidableEq d]

/-- Base change of an endomorphism of `O`-matrices to `S`-matrices. -/
noncomputable def baseEnd (S : Type*) [CommRing S] [Algebra O S] :
    Module.End O (Matrix d d O) →ₗ[O] Module.End S (Matrix d d S) where
  toFun ψ := (Matrix.stdBasis S d d).constr S
    (fun p => (ψ (Matrix.stdBasis O d d p)).map (algebraMap O S))
  map_add' ψ χ := (Matrix.stdBasis S d d).ext fun p => by
    simp only [LinearMap.add_apply, Basis.constr_basis]
    ext i j
    simp
  map_smul' c ψ := (Matrix.stdBasis S d d).ext fun p => by
    simp only [Basis.constr_basis, LinearMap.smul_apply, RingHom.id_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [Algebra.smul_def]

variable (S : Type*) [CommRing S] [Algebra O S]

theorem baseEnd_basis (ψ : Module.End O (Matrix d d O)) (p : d × d) :
    baseEnd (O := O) S ψ (Matrix.stdBasis S d d p) = (ψ (Matrix.stdBasis O d d p)).map (algebraMap O S) :=
  by simp only [baseEnd, LinearMap.coe_mk, AddHom.coe_mk, Basis.constr_basis]

theorem stdBasis_map (p : d × d) :
    (Matrix.stdBasis O d d p).map (algebraMap O S) = Matrix.stdBasis S d d p := by
  rcases p with ⟨i, j⟩
  simp [Matrix.stdBasis_eq_single]

theorem baseEnd_map (ψ : Module.End O (Matrix d d O)) (x : Matrix d d O) :
    baseEnd (O := O) S ψ (x.map (algebraMap O S)) = (ψ x).map (algebraMap O S) := by
  have h : ((baseEnd (O := O) S ψ).restrictScalars O ∘ₗ (Algebra.linearMap O S).mapMatrix) =
      (Algebra.linearMap O S).mapMatrix ∘ₗ ψ := by
    refine (Matrix.stdBasis O d d).ext fun p => ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.mapMatrix_apply]
    have h1 : (Matrix.stdBasis O d d p).map (Algebra.linearMap O S) =
        Matrix.stdBasis S d d p := stdBasis_map (O := O) S p
    rw [h1, baseEnd_basis]
    rfl
  exact LinearMap.congr_fun h x

theorem conjRepS_map {Γ : Type*} [Group Γ] (r : Γ →* GL d O) (γ : Γ) (x : Matrix d d O) :
    conjRepS S (redGL S r) γ (x.map (algebraMap O S)) =
      (conjRepS O r γ x).map (algebraMap O S) := by
  rw [conjRepS_apply, conjRepS_apply, redGL_coe, redGL_coe_inv, Matrix.map_mul, Matrix.map_mul]

/-- `baseEnd` intertwines `linHom (conjRepS O r)` and `linHom (conjRepS S (redGL S r))`. -/
theorem baseEnd_conj {Γ : Type*} [Group Γ] (r : Γ →* GL d O) (γ : Γ)
    (ψ : Module.End O (Matrix d d O)) :
    baseEnd (O := O) S (linHom (conjRepS O r) (conjRepS O r) γ ψ) =
      linHom (conjRepS S (redGL S r)) (conjRepS S (redGL S r)) γ (baseEnd (O := O) S ψ) := by
  refine (Matrix.stdBasis S d d).ext fun p => ?_
  rw [baseEnd_basis, linHom_apply, linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← stdBasis_map (O := O) S p, conjRepS_map, baseEnd_map,
    conjRepS_map]

theorem baseEnd_surjective (hsur : Function.Surjective (algebraMap O S)) :
    Function.Surjective (baseEnd (O := O) (d := d) S) := by
  intro φ
  refine ⟨(Matrix.stdBasis O d d).constr O (fun p => Matrix.of fun i j =>
    Function.surjInv hsur (φ (Matrix.stdBasis S d d p) i j)), ?_⟩
  refine (Matrix.stdBasis S d d).ext fun p => ?_
  rw [baseEnd_basis, Basis.constr_basis]
  ext i j
  simp [Function.surjInv_eq hsur]

theorem span_range_baseEnd [IsDomain O] (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    Submodule.span K (Set.range (baseEnd (O := O) (d := d) K)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    (fun t : (d × d) × (d × d) => φ (Matrix.stdBasis K d d t.1) t.2.1 t.2.2)
  choose a ha using hb
  have hψ : baseEnd (O := O) K ((Matrix.stdBasis O d d).constr O (fun p => Matrix.of fun i j =>
      a (p, (i, j)))) = algebraMap O K b • φ := by
    refine (Matrix.stdBasis K d d).ext fun p => ?_
    rw [baseEnd_basis, Basis.constr_basis]
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, LinearMap.smul_apply, Matrix.smul_apply]
    rw [ha (p, (i, j)), Algebra.smul_def]
    rfl
  have hb0 : algebraMap O K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have : φ = (algebraMap O K b)⁻¹ • baseEnd (O := O) K ((Matrix.stdBasis O d d).constr O
      (fun p => Matrix.of fun i j => a (p, (i, j)))) := by
    rw [hψ, smul_smul, inv_mul_cancel₀ hb0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem mem_smul_top_of_repr {N ι : Type*} [AddCommGroup N] [Module O N] [Fintype ι]
    (B : Basis ι O N) (I : Ideal O) (x : N) (h : ∀ i, B.repr x i ∈ I) :
    x ∈ I • (⊤ : Submodule O N) := by
  rw [← B.sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem ker_baseEnd_le (I : Ideal O) (hI : ∀ a, algebraMap O S a = 0 → a ∈ I) :
    LinearMap.ker (baseEnd (O := O) (d := d) S) ≤ I • (⊤ : Submodule O (Module.End O (Matrix d d O))) := by
  intro ψ hψ
  rw [LinearMap.mem_ker] at hψ
  refine mem_smul_top_of_repr (Matrix.stdBasis O d d).end I ψ fun ij => ?_
  rw [Basis.end_repr_apply]
  apply hI
  have h := congrArg (fun φ : Module.End S (Matrix d d S) => φ (Matrix.stdBasis S d d ij.2)
    ij.1.1 ij.1.2) hψ
  simp only [baseEnd_basis, Matrix.map_apply, LinearMap.zero_apply, Matrix.zero_apply] at h
  simpa [Matrix.stdBasis, LinearMap.toMatrix_apply] using h

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_M4s =====
section

/-!
# S4-MomentB, item 7 sheaf link (part 3): `M4 ≤ k` from the coinvariants of `End (End T_Λ)`

`O` a DVR with fraction field `K` and finite residue field, `Λ = O/𝔪^n` (any `O ↠ Λ` with
kernel `𝔪^n`), `r : Γ →* GL d O`. If the `Γ`-coinvariants of `End_Λ (Matrix d d Λ)` under
`linHom` of the conjugation by `redGL Λ r` have at most `|O/𝔪|^(k n)` elements, then the
fourth moment of the image of `r` in `GL d K` is at most `k`.
`M4b` with the lattice `baseEnd K` and the reduction `baseEnd Λ` (Bse).

* `resRep`: restriction of scalars of a representation along `O → Λ`.
* `M4_le_of_card_coinvEndEnd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation IsLocalRing

variable {d : Type*} [Fintype d] [DecidableEq d]
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

theorem conj_eq_adL {Γ : Type*} [Group Γ] (s : Γ →* GL d K) (γ : Γ)
    (ψ : Module.End K (Matrix d d K)) :
    linHom (conjRepS K s) (conjRepS K s) γ ψ = adL (s γ) * ψ * adL (s γ)⁻¹ := by
  refine LinearMap.ext fun x => ?_
  simp only [linHom_apply, LinearMap.comp_apply, Module.End.mul_apply, conjRepS_apply, adL_apply,
    map_inv, inv_inv]

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Lnk =====
section

/-!
# S4-MomentB, item 7 sheaf link (part 2): `H²_c(A¹, End (End F)) ≅ (End (End T_Λ))_{π₁}`

For `F` lisse-projective on `A¹_k` with arithmetic fibre representation `ρF`, and a `Λ`-basis `b`
of `F_η̄` in which the geometric monodromy is `redGL Λ r` (`r : π₁ → GL d O`),
`H²_c(A¹, End (End F))` is the coinvariants of `π₁` acting on `End_Λ (Matrix d d Λ)` by
`linHom` of the matrix conjugation `conjRepS Λ (redGL Λ r)`: `H2cEndEnd`.

* `coinvLinHomTrans`: coinvariants of `linHom` move along an intertwining equivalence.
* `fibRep_homSh`: the geometric fibre representation of `End F` is conjugation (transported by
  `evEndGen`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open Representation

/-- Coinvariants of `End V` under `linHom` move along an intertwining equivalence `V ≃ W`. -/
def coinvLinHomTrans {k Γ V W : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) (σ : Representation k Γ V)
    (τ : Representation k Γ W) (h : ∀ g v, e (σ g v) = τ g (e v)) :
    Coinvariants (linHom σ σ) ≃ₗ[k] Coinvariants (linHom τ τ) :=
  coinvEquivOf (e.arrowCongr e) (linHom σ σ) (linHom τ τ) fun γ φ => by
    ext w
    have h' : σ γ⁻¹ (e.symm w) = e.symm (τ γ⁻¹ w) := by
      rw [LinearEquiv.eq_symm_apply, h, LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.arrowCongr_apply, linHom_apply, LinearMap.comp_apply, h, h']

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Qd5 =====
section

/-!
# S4-MomentB, item 6a algebra (part 2): `Φ` is an onto intertwiner; the coinvariant bound

* `phiEE_equivariant`: `Φ` intertwines `((σ ⊗ σ) ⊗ σ') ⊗ σ'` and `linHom (linHom σ σ) (linHom σ σ)`
  when `π : V' → V^*` is equivariant for the dual representation.
* `phiEE_surjective`: onto when `π` is (`V` free and finite).
* `card_coinvEndEnd_le`: `|(End (End V))_Γ| ≤ |(W₄)_Γ|` for any onto intertwiner `W₄ → End (End V)`,
  in the matrix form of `M4_le_of_card_coinvEndEnd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation TensorProduct

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {V' : Type*} [AddCommGroup V'] [Module R V']

variable {Γ : Type*} [Group Γ]

/-- **`|(End (End V))_Γ| ≤ |(W₄)_Γ|`** for an onto intertwiner `Φ : W₄ → End (End V)` (e.g. `phiEE`
precomposed with a stalk identification), in the matrix form (`s` the matrices of `σ` in `b`). -/
theorem card_coinvEndEnd_le {d : Type*} [Fintype d] [DecidableEq d] (b : Basis d R V)
    (σ : Representation R Γ V) (s : Γ →* GL d R)
    (hσ : ∀ γ, LinearMap.toMatrix b b (σ γ) = (s γ : Matrix d d R))
    {W₄ : Type*} [AddCommGroup W₄] [Module R W₄] (ρ₄ : Representation R Γ W₄)
    (Φ : W₄ →ₗ[R] Module.End R (Module.End R V))
    (hΦ : ∀ γ, Φ ∘ₗ ρ₄ γ = linHom (linHom σ σ) (linHom σ σ) γ ∘ₗ Φ)
    (hs : Function.Surjective Φ) [Finite (Coinvariants ρ₄)] :
    Nat.card (Coinvariants (linHom (conjRepS R s) (conjRepS R s))) ≤
      Nat.card (Coinvariants ρ₄) := by
  let fI : IntertwiningMap ρ₄ (linHom (linHom σ σ) (linHom σ σ)) :=
    { Φ with isIntertwining' := hΦ }
  have hsur : Function.Surjective (Coinvariants.map _ _ fI) := by
    intro y
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ y
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨Coinvariants.mk _ t, by simp [fI]⟩
  rw [← Nat.card_congr (coinvLinHomTrans (LinearMap.toMatrix b b) (linHom σ σ) (conjRepS R s)
    fun γ f => by
      rw [conjRepS_apply, linHom_apply, LinearMap.toMatrix_comp b b b,
        LinearMap.toMatrix_comp b b b, hσ, hσ, map_inv]
      simp only [Matrix.mul_assoc]).toEquiv]
  exact Nat.card_le_card_of_surjective _ hsur

end RamanujanPetersson.MomentB


end


