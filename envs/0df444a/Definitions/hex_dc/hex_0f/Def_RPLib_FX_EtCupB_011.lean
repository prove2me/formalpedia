-- Prove2me | Definitions.hex_dc.hex_0f.Def_RPLib_FX_EtCupB_011
-- name    : RPLib_FX_EtCupB_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:12:33.809173+00:00
-- url     : https://prove2.me/theorems/dc0fd4b4-cdb4-56bd-9ef3-16ea10bd0531
-- title:
--   Duality for the cup pairing on the affine line, library file 011
-- statement:
--   File 011 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_H1Q`: S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_ac.hex_37.Def_RPLib_FX_Lisse2D_098

/-!
# Duality for the cup pairing on the affine line, library file 011

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_H1Q`: S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}

/-- Pull back cocycles along a continuous hom of subgroups compatible with the actions. -/
def z1Pull (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a) :
    Z1 ρ₂ A₂ →ₗ[k] Z1 ρ₁ A₁ where
  toFun c := ⟨fun a => (c : A₂ → M) (f a), (mem_Z1 ρ₁ A₁ _).2
    ⟨((mem_Z1 ρ₂ A₂ _).1 c.2).1.comp_continuous hf, fun a b => by
      show (c : A₂ → M) (f (a * b)) = (c : A₂ → M) (f a) + ρ₁ a ((c : A₂ → M) (f b))
      rw [map_mul, ((mem_Z1 ρ₂ A₂ _).1 c.2).2, hρf]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem z1Pull_apply (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a) (c : Z1 ρ₂ A₂)
    (a : A₁) : (z1Pull ρ₁ ρ₂ f hf hρf c : A₁ → M) a = (c : A₂ → M) (f a) := rfl

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

/-- `Γ ⊓ I s → Γ' ⊓ I' s`, `g ↦ e⁻¹ g`. -/
def iotS (φ : G' →* G) (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g) (I : S → Subgroup G)
    (I' : S → Subgroup G') (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s) (s : S) :
    (Γ ⊓ I s : Subgroup G) →* (Γ' ⊓ I' s : Subgroup G') where
  toFun g := ⟨(e.symm ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ'), Subgroup.mem_inf.2 ⟨(e.symm _).2,
    (hI s _).2 (by rw [← he, ContinuousMulEquiv.apply_symm_apply]; exact (Subgroup.mem_inf.1 g.2).2)⟩⟩
  map_one' := Subtype.ext (by exact congrArg (fun x : Γ' => (x : G')) (map_one e.symm))
  map_mul' a b := Subtype.ext (by exact (congrArg (fun x : Γ' => (x : G'))
    (map_mul e.symm ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ ⟨b, (Subgroup.mem_inf.1 b.2).1⟩)))

/-- `Γ' ⊓ I' s → Γ ⊓ I s`, `g ↦ e g`. -/
def kapS (φ : G' →* G) (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g) (I : S → Subgroup G)
    (I' : S → Subgroup G') (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s) (s : S) :
    (Γ' ⊓ I' s : Subgroup G') →* (Γ ⊓ I s : Subgroup G) where
  toFun g := ⟨(e ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ), Subgroup.mem_inf.2 ⟨(e _).2,
    by rw [he]; exact (hI s _).1 (Subgroup.mem_inf.1 g.2).2⟩⟩
  map_one' := Subtype.ext (by exact congrArg (fun x : Γ => (x : G)) (map_one e))
  map_mul' a b := Subtype.ext (by exact (congrArg (fun x : Γ => (x : G))
    (map_mul e ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ ⟨b, (Subgroup.mem_inf.1 b.2).1⟩)))

theorem coe_iotS (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    ((iotS φ e he I I' hI s g : (Γ' ⊓ I' s : Subgroup G')) : G') =
      ((e.symm ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ') : G') := rfl

theorem coe_kapS (s : S) (g : (Γ' ⊓ I' s : Subgroup G')) :
    ((kapS φ e he I I' hI s g : (Γ ⊓ I s : Subgroup G)) : G) =
      ((e ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ) : G) := rfl

theorem continuous_iotS (s : S) : Continuous (iotS φ e he I I' hI s) :=
  (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem continuous_kapS (s : S) : Continuous (kapS φ e he I I' hI s) :=
  (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem rho_iotS (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    (ρ.comp φ) (iotS φ e he I I' hI s g : (Γ' ⊓ I' s : Subgroup G')) = ρ g := by
  rw [MonoidHom.comp_apply, coe_iotS, ← he, ContinuousMulEquiv.apply_symm_apply]

theorem rho_kapS (s : S) (g : (Γ' ⊓ I' s : Subgroup G')) :
    ρ (kapS φ e he I I' hI s g : (Γ ⊓ I s : Subgroup G)) = (ρ.comp φ) g := by
  rw [MonoidHom.comp_apply, coe_kapS, he]

/-- The cocycle transport on the boundary terms. -/
def piTr : ((s : S) → Z1 (ρ.comp φ) (Γ' ⊓ I' s)) ≃ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearEquiv.piCongrRight fun s => LinearEquiv.ofLinearMap
    (z1Pull ρ (ρ.comp φ) (iotS φ e he I I' hI s) (continuous_iotS φ e he I I' hI s) (rho_iotS ρ φ e he I I' hI s))
    (z1Pull (ρ.comp φ) ρ (kapS φ e he I I' hI s) (continuous_kapS φ e he I I' hI s) (rho_kapS ρ φ e he I I' hI s))
    (LinearMap.ext fun c => Subtype.ext (funext fun g => congrArg (c : (Γ ⊓ I s : Subgroup G) → M)
      (Subtype.ext (by exact (congrArg (fun x : Γ => (x : G))
        (e.apply_symm_apply ⟨(g : G), (Subgroup.mem_inf.1 g.2).1⟩))))))
    (LinearMap.ext fun c => Subtype.ext (funext fun g => congrArg (c : (Γ' ⊓ I' s : Subgroup G') → M)
      (Subtype.ext (by exact (congrArg (fun x : Γ' => (x : G'))
        (e.symm_apply_apply ⟨(g : G'), (Subgroup.mem_inf.1 g.2).1⟩))))))

theorem piTr_apply (x : (s : S) → Z1 (ρ.comp φ) (Γ' ⊓ I' s)) (s : S) (g : (Γ ⊓ I s : Subgroup G)) :
    (piTr ρ φ e he I I' hI x s : (Γ ⊓ I s : Subgroup G) → M) g =
      (x s : (Γ' ⊓ I' s : Subgroup G') → M) (iotS φ e he I I' hI s g) := rfl

/-- The transported degree-1 term. -/
def trP (p : Z1 (ρ.comp φ) Γ' × (S → M)) : Z1 ρ Γ × (S → M) :=
  (⟨fun g => (p.1 : Γ' → M) (e.symm g), (ambTr_mem_Z1 ρ φ e he p.1).2 p.1.2⟩, p.2)

/-- The inverse transported degree-1 term. -/
def trQ (p : Z1 ρ Γ × (S → M)) : Z1 (ρ.comp φ) Γ' × (S → M) :=
  (⟨fun g => (p.1 : Γ → M) (e g), (ambTr_mem_Z1 ρ φ e he _).1 (by
    show (fun g => (p.1 : Γ → M) (e (e.symm g))) ∈ Z1 ρ Γ
    have h : (fun g => (p.1 : Γ → M) (e (e.symm g))) = (p.1 : Γ → M) :=
      funext fun g => congrArg (p.1 : Γ → M) (e.apply_symm_apply g)
    rw [h]
    exact p.1.2)⟩, p.2)

theorem trP_trQ (p : Z1 ρ Γ × (S → M)) : trP ρ φ e he (trQ ρ φ e he p) = p :=
  Prod.ext (Subtype.ext (funext fun g => congrArg (p.1 : Γ → M) (e.apply_symm_apply g))) rfl

variable (hρ : IsOpen (ρ.ker : Set G)) (hρ' : IsOpen ((ρ.comp φ).ker : Set G'))

theorem piTr_cx1 (p : Z1 (ρ.comp φ) Γ' × (S → M)) :
    piTr ρ φ e he I I' hI (cx1 (ρ.comp φ) Γ' I' hρ' p) = cx1 ρ Γ I hρ (trP ρ φ e he p) := by
  funext s
  refine Subtype.ext (funext fun g => ?_)
  rw [piTr_apply, cx1_apply, cx1_apply, rho_iotS]
  rfl

/-- **Transport of `H2K`.** -/
def h2KTr : H2K (ρ.comp φ) Γ' I' hρ' ≃ₗ[k] H2K ρ Γ I hρ :=
  Submodule.Quotient.equiv _ _ (piTr ρ φ e he I I' hI) (by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨trP ρ φ e he p, (piTr_cx1 ρ φ e he I I' hI hρ hρ' p).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨cx1 (ρ.comp φ) Γ' I' hρ' (trQ ρ φ e he p), ⟨_, rfl⟩, ?_⟩
      show piTr ρ φ e he I I' hI (cx1 (ρ.comp φ) Γ' I' hρ' (trQ ρ φ e he p)) = cx1 ρ Γ I hρ p
      rw [piTr_cx1 ρ φ e he I I' hI hρ hρ', trP_trQ])

end Tr

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}
  (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a)

/-- `H¹(A₂) → H¹(A₁)` along `f`. -/
def h1Pull : H1 ρ₂ A₂ →ₗ[k] H1 ρ₁ A₁ :=
  ((B1 ρ₂ A₂).comap (Z1 ρ₂ A₂).subtype).liftQ (H1.mk ρ₁ A₁ ∘ₗ z1Pull ρ₁ ρ₂ f hf hρf) (by
    intro c hc
    rw [Submodule.mem_comap, mem_B1] at hc
    obtain ⟨-, m, hm⟩ := hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    show Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_B1]
    refine ⟨(z1Pull ρ₁ ρ₂ f hf hρf c).2, m, fun a => ?_⟩
    show (c : A₂ → M) (f a) = ρ₁ a m - m
    rw [← hρf]
    exact hm (f a))

theorem h1Pull_injective (hs : Function.Surjective f) : Function.Injective (h1Pull ρ₁ ρ₂ f hf hρf) := by
  rw [← LinearMap.ker_eq_bot, h1Pull, Submodule.ker_liftQ_eq_bot]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hc
  change Submodule.Quotient.mk _ = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_B1] at hc
  obtain ⟨-, m, hm⟩ := hc
  rw [Submodule.mem_comap, mem_B1]
  refine ⟨c.2, m, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hs b
  show (c : A₂ → M) (f a) = ρ₂ (f a) m - m
  rw [hρf]
  exact hm a

include hf hρf in
theorem finite_H1_of_pull (hs : Function.Surjective f) [Finite (H1 ρ₁ A₁)] : Finite (H1 ρ₂ A₂) :=
  Finite.of_injective _ (h1Pull_injective ρ₁ ρ₂ f hf hρf hs)

end Pull

section A1

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H1Q =====
section

/-!
# S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model

`h1Equiv` carries the image of `resPush : H¹(P¹, j_* G) → H¹(U, G)` onto `H¹_par` (`h1ParEquiv_apply`), so
**`card_H1_quot`**: `|H¹(U, G) / range resPush| = |H¹(π₁, G_η̄) / H¹_par|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ParExt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem map_range_resPush :
    (ParInj.resPush j G).range.map (h1Equiv A K hG).toAddMonoidHom =
      (CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
        (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    show h1Equiv A K hG (ParInj.resPush j G e) ∈ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)
    rw [← h1ParEquiv_apply]
    exact (h1ParEquiv j K hG e).2
  · intro hx
    refine ⟨ParInj.resPush j G ((h1ParEquiv j K hG).symm ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
    have h := h1ParEquiv_apply j K hG ((h1ParEquiv j K hG).symm ⟨x, hx⟩)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.symm

/-- **F8c**: `|H¹(U, G) / range resPush| = |H¹ / H¹_par|`. -/
theorem card_H1_quot :
    Nat.card (H Λ G 1 ⧸ (ParInj.resPush j G).range) =
      Nat.card (CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤ ⧸ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
        (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)) :=
  Nat.card_congr (QuotientAddGroup.congr _ _ (h1Equiv A K hG) (map_range_resPush j K hG)).toEquiv

end RamanujanPetersson.EtH2C

end

end


