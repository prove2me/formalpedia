-- Prove2me | Definitions.hex_10.hex_39.Def_RPLib_FX_EtLpsi_001
-- name    : RPLib_FX_EtLpsi_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T02:09:55.573671+00:00
-- url     : https://prove2.me/theorems/10395eeb-fc68-4cc8-9683-c8fa854ff4c4
-- title:
--   Étale Artin–Schreier sheaves L_ψ and their geometric stalks, library file 001
-- statement:
--   File 001 of the library for the étale Artin–Schreier sheaves $\mathcal{L}_\psi$ and their geometric stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--   * `S4.Def_RP_K0_Cover`: S4-ArtinSchreier K0d: the Artin-Schreier cover of the affine line
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
--
--   **Formalization note.** One file of a library formalizing the étale Artin–Schreier sheaf $\mathcal{L}_\psi$ on $\mathbb{A}^1_{\mathbb{F}_q}$, for $\psi$ an additive character of $\mathbb{F}_q$ with values in a commutative ring $\Lambda$: the sheaf of sections of the constant sheaf $\Lambda$ on the Artin–Schreier covering $y \mapsto y^q - y$ that transform by $\psi$ under the deck transformations, and the geometric stalks of its pullbacks $g^*\mathcal{L}_\psi$, which are free of rank one with the automorphisms of the geometric point acting through $\psi$. It builds on the published étale-sheaf library files (`RPLib_FX_EtPBC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in SGA 4 1/2, Lecture Notes in Math. 569, Springer (1977), §1 (the Lang torsor and the Artin-Schreier sheaves L_ψ); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116, Princeton (1988), Chapter 4

import Mathlib
import Definitions.hex_79.hex_0e.Def_RPLib_FX_EtPBC_007

/-!
# Étale Artin-Schreier sheaves L_ψ and their geometric stalks, library file 001

Declarations of the formalization of the étale Artin-Schreier sheaf L_ψ on A^1 over a finite field
F_q (ψ an additive character with values in a commutative ring Λ) and of the geometric stalks of its
pullbacks g^*L_ψ (free of rank one, Galois action through ψ), re-hosted declaration by declaration
from the library modules below, on top of the published étale-sheaf library files RPLib_FX_EtPBC_*.
Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ArtinSchreier_Field`: S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
* `S4.Def_RP_K0_Cover`: S4-ArtinSchreier K0d: the Artin-Schreier cover of the affine line
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ArtinSchreier_Field =====
section

/-!
# S4-ArtinSchreier (K1), part 1: the Artin-Schreier field of `y - y^q = f` is unramified (Katz pp.12-13)
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Basic

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem one_lt_card : 1 < Fintype.card Fq := Fintype.one_lt_card

end Basic

section Field

end Field

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

theorem add_pow_card {R : Type} [CommRing R] [Algebra Fq R] (a b : R) :
    (a + b) ^ Fintype.card Fq = a ^ Fintype.card Fq + b ^ Fintype.card Fq := by
  have hF : ∀ x : R, FiniteField.frobeniusAlgHom Fq R x = x ^ Fintype.card Fq := fun _ => rfl
  rw [← hF, map_add, hF, hF]

end Char

section Trace

end Trace

section Sheaf

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


end

-- ===== S4.Def_RP_K0_Cover =====
section

/-!
# S4-ArtinSchreier K0d: the Artin-Schreier cover of the affine line

`F_q[X]` with `F_q` acting by translations `X ↦ X + c` is a finite etale Galois cover (`GalCover`) of its
invariant ring, which is the polynomial ring in `T = X^q - X` (`asBaseEquiv`): this is the additive quotient
`A^1 → A^1/F_q`, `x ↦ x^q - x`. Its Frobenius at a point `t` is translation by `Tr_{k(t)/F_q}(t)`
(`eq_trace_of_isArithFrobAt`, `asCover_frobAt`), matching the trace formula of `L_ψ` (K1).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace K0

open ArtinSchreier

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- Translations `X ↦ X + c` (`c ∈ F_q`): the deck group of the Artin-Schreier cover. -/
noncomputable def transAct : MulSemiringAction (Multiplicative Fq) Fq[X] where
  smul c p := p.comp (X + C (Multiplicative.toAdd c))
  one_smul p := by
    show p.comp (X + C (Multiplicative.toAdd 1)) = p
    simp
  mul_smul a b p := by
    show p.comp (X + C (Multiplicative.toAdd (a * b))) =
      (p.comp (X + C (Multiplicative.toAdd b))).comp (X + C (Multiplicative.toAdd a))
    rw [comp_assoc, toAdd_mul, add_comp, X_comp, C_comp, C_add]
    congr 1
    ring
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ p q := mul_comp p q _

attribute [local instance] transAct

theorem smul_def (c : Multiplicative Fq) (p : Fq[X]) :
    c • p = p.comp (X + C (Multiplicative.toAdd c)) := rfl

theorem smulCommClass : SMulCommClass (Multiplicative Fq) Fq Fq[X] :=
  ⟨fun _ a p => smul_comp a p _⟩

attribute [local instance] smulCommClass

/-- The Artin-Schreier polynomial `X^q - X`. -/
noncomputable def asP : Fq[X] := X ^ Fintype.card Fq - X

theorem smul_asP (c : Multiplicative Fq) : c • asP Fq = asP Fq := by
  rw [smul_def, asP, sub_comp, pow_comp, X_comp, add_pow_card Fq, ← C_pow, FiniteField.pow_card]
  ring

theorem asP_natDegree : (asP Fq).natDegree = Fintype.card Fq :=
  FiniteField.X_pow_card_sub_X_natDegree_eq Fq (one_lt_card Fq)

theorem asP_ne_zero : asP Fq ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero Fq (one_lt_card Fq)

theorem asP_monic : (asP Fq).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_card Fq)

/-- The base of the cover: the invariant ring `F_q[X]^{F_q}`. -/
noncomputable abbrev asBase : Subalgebra Fq Fq[X] := FixedPoints.subalgebra Fq Fq[X] (Multiplicative Fq)

theorem mem_asBase (p : Fq[X]) : p ∈ asBase Fq ↔ ∀ c : Multiplicative Fq, c • p = p := Iff.rfl

/-- `T = X^q - X` as an element of the base. -/
noncomputable def asPA : asBase Fq := ⟨asP Fq, (mem_asBase Fq _).2 (smul_asP Fq)⟩

theorem eval_eq_of_mem {p : Fq[X]} (hp : p ∈ asBase Fq) (c : Fq) : p.eval c = p.eval 0 := by
  have h := congrArg (eval 0) ((mem_asBase Fq p).1 hp (Multiplicative.ofAdd c))
  rw [smul_def, eval_comp] at h
  simpa using h

theorem asP_dvd {r : Fq[X]} (h : ∀ c : Fq, r.eval c = 0) : asP Fq ∣ r := by
  by_cases hr : r = 0
  · rw [hr]; exact dvd_zero _
  have hroots : (asP Fq).roots ≤ r.roots := by
    rw [asP, FiniteField.roots_X_pow_card_sub_X Fq]
    exact (Multiset.le_iff_subset Finset.univ.nodup).2 fun c _ => (mem_roots hr).2 (h c)
  have hcard : Multiset.card (asP Fq).roots = (asP Fq).natDegree := by
    rw [asP_natDegree, asP, FiniteField.roots_X_pow_card_sub_X Fq]
    rfl
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hr _).2 hroots
  rwa [prod_multiset_X_sub_C_of_monic_of_roots_card_eq (asP_monic Fq) hcard] at hd

/-- Every invariant is a polynomial in `X^q - X`. -/
theorem exists_comp_of_mem : ∀ (n : ℕ) (p : Fq[X]), p.natDegree = n → p ∈ asBase Fq →
    ∃ g : Fq[X], p = g.comp (asP Fq) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp
  obtain ⟨s, hs⟩ := asP_dvd Fq (r := p - C (p.eval 0)) fun c => by
    rw [eval_sub, eval_C, eval_eq_of_mem Fq hp c, sub_self]
  by_cases hs0 : s = 0
  · refine ⟨C (p.eval 0), ?_⟩
    rw [C_comp]
    rw [hs0, mul_zero, sub_eq_zero] at hs
    exact hs
  have hsm : s ∈ asBase Fq := by
    rw [mem_asBase] at hp ⊢
    intro g
    have h1 : g • (p - C (p.eval 0)) = p - C (p.eval 0) := by
      rw [smul_sub, hp g, smul_def, C_comp]
    rw [hs, smul_mul', smul_asP] at h1
    exact mul_left_cancel₀ (asP_ne_zero Fq) h1
  have hlt : s.natDegree < n := by
    have h1 : (p - C (p.eval 0)).natDegree = Fintype.card Fq + s.natDegree := by
      rw [hs, natDegree_mul (asP_ne_zero Fq) hs0, asP_natDegree]
    rw [natDegree_sub_C] at h1
    have := one_lt_card Fq
    omega
  obtain ⟨g, hg⟩ := ih _ hlt s rfl hsm
  refine ⟨C (p.eval 0) + X * g, ?_⟩
  rw [add_comp, mul_comp, C_comp, X_comp, ← hg, ← hs]
  ring

theorem coe_aeval_asPA (g : Fq[X]) : ((aeval (asPA Fq) g : asBase Fq) : Fq[X]) = g.comp (asP Fq) := by
  rw [aeval_subalgebra_coe, comp_eq_aeval]
  rfl

/-- **The base is the affine line**: `F_q[T] ≃ F_q[X]^{F_q}`, `T ↦ X^q - X`. -/
noncomputable def asBaseEquiv : Fq[X] ≃ₐ[Fq] asBase Fq :=
  AlgEquiv.ofBijective (aeval (asPA Fq)) ⟨(injective_iff_map_eq_zero _).2 fun g hg => by
    have h := congrArg Subtype.val hg
    rw [coe_aeval_asPA] at h
    rcases comp_eq_zero_iff.1 h with h0 | ⟨_, hC⟩
    · exact h0
    · have h2 := congrArg natDegree hC
      rw [natDegree_C, asP_natDegree] at h2
      exact absurd h2 (by have := one_lt_card Fq; omega),
    fun p => by
      obtain ⟨g, hg⟩ := exists_comp_of_mem Fq _ p.1 rfl p.2
      exact ⟨g, Subtype.ext (by rw [coe_aeval_asPA, ← hg])⟩⟩

theorem asBaseEquiv_X : ((asBaseEquiv Fq X : asBase Fq) : Fq[X]) = asP Fq := by
  show ((aeval (asPA Fq) X : asBase Fq) : Fq[X]) = asP Fq
  rw [aeval_X]
  rfl

theorem faithful : FaithfulSMul (Multiplicative Fq) Fq[X] :=
  ⟨fun {a b} h => by
    have h1 := h X
    rw [smul_def, smul_def, X_comp, X_comp, add_right_inj, C_inj] at h1
    exact Multiplicative.toAdd.injective h1⟩

theorem galois : IsGaloisGroup (Multiplicative Fq) (asBase Fq) Fq[X] where
  faithful := faithful Fq
  commutes := inferInstance
  isInvariant := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩

theorem finite : Module.Finite (asBase Fq) Fq[X] := by
  have := galois Fq
  have : Algebra.IsIntegral (asBase Fq) Fq[X] :=
    Algebra.IsInvariant.isIntegral (asBase Fq) Fq[X] (Multiplicative Fq)
  have : Algebra.FiniteType (asBase Fq) Fq[X] :=
    Algebra.FiniteType.of_restrictScalars_finiteType Fq (asBase Fq) Fq[X]
  exact Algebra.IsIntegral.finite

/-- Translations are unramified everywhere: `σ • X - X = c` lies in a prime only if `c = 0`. -/
theorem unram (Q : Ideal Fq[X]) (hQ : Q.IsPrime) : Q.inertia (Multiplicative Fq) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have h : σ • (X : Fq[X]) - X ∈ Q := hσ X
  rw [smul_def, X_comp, add_sub_cancel_left] at h
  by_contra hne
  have hc : Multiplicative.toAdd σ ≠ 0 := fun h0 => hne (toAdd_eq_zero.1 h0)
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h (isUnit_C.2 (Ne.isUnit hc)))

/-- **K0d: the Artin-Schreier cover** `A^1 → A^1`, `x ↦ x^q - x`, with group `F_q` acting by translation. -/
noncomputable def asCover : GalCover (asBase Fq) where
  B := Fq[X]
  inj := (faithfulSMul_iff_algebraMap_injective (asBase Fq) Fq[X]).2 Subtype.val_injective
  fin := finite Fq
  G := Multiplicative Fq
  act := transAct Fq
  gal := galois Fq
  unramified := unram Fq

end K0
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- The character `c ↦ ψ(-c)` of the deck group `F_q`. -/
def asChar : Multiplicative Fq →* Λ where
  toFun c := ψ (-Multiplicative.toAdd c)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, neg_add]
    exact AddChar.map_add_eq_mul ψ _ _

/-- The rank-one representation `c ↦ ψ(-c)` of the deck group of `K0.asCover`. -/
def asRep : Representation Λ (asCover Fq).G Λ :=
  (Algebra.lmul Λ Λ).toRingHom.toMonoidHom.comp (asChar Fq Λ ψ)

theorem asRep_apply (c : Multiplicative Fq) (x : Λ) :
    asRep Fq Λ ψ c x = ψ (-Multiplicative.toAdd c) * x := rfl

/-- **The universal Artin-Schreier sheaf** on `Spec (F_q[y]^{F_q}) = A^1_{F_q}`. -/
def Lu : EtSh Λ (SX (asBase Fq)) := FV (asCover Fq) Λ (asRep Fq Λ ψ)

theorem asBaseEquiv_X' : asBaseEquiv Fq X = asPA Fq := Subtype.ext (asBaseEquiv_X Fq)

/-- Ring maps out of `F_q[y]^{F_q}` are determined by `F_q` and the value at `y^q - y`. -/
theorem clsHom_ext {R : Type} [CommRing R] {φ φ' : asBase Fq →+* R}
    (h1 : ∀ a : Fq, φ (algebraMap Fq (asBase Fq) a) = φ' (algebraMap Fq (asBase Fq) a))
    (h2 : φ (asPA Fq) = φ' (asPA Fq)) : φ = φ' := by
  have key : φ.comp (asBaseEquiv Fq).toAlgHom.toRingHom = φ'.comp (asBaseEquiv Fq).toAlgHom.toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have e : (asBaseEquiv Fq) (C a) = algebraMap Fq (asBase Fq) a := by
        rw [← Polynomial.algebraMap_eq]
        exact AlgEquiv.commutes _ a
      simpa [e] using h1 a
    · simpa [asBaseEquiv_X' Fq] using h2
  ext x
  have := congrArg (fun g : Fq[X] →+* R => g ((asBaseEquiv Fq).symm x)) key
  simpa using this

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

/-- The ring map of a point `Spec Ω ⟶ A^1_{F_q}`. -/
def ptHom (t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)) : asBase Fq →+* Ω := (Spec.preimage t).hom

theorem spec_ptHom (t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)) :
    Spec.map (CommRingCat.ofHom (ptHom Fq t)) = t := Spec.map_preimage t

/-- The `F_q`-structure of `Ω` given by a point `t`. -/
def ptι (t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)) : Fq →+* Ω :=
  (ptHom Fq t).comp (algebraMap Fq (asBase Fq))

/-- The ring map `F_q[y] → Ω`, `y ↦ y`, over `t`. -/
def liftHom (t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)) (y : Ω) : (asCover Fq).B →+* Ω :=
  eval₂RingHom (ptι Fq t) y

/-- **The lift of `t` at the root `y`**. -/
def liftAt (t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)) (y : Ω) :
    Spec (CommRingCat.of Ω) ⟶ SY (asCover Fq) :=
  Spec.map (CommRingCat.ofHom (liftHom Fq t y))

theorem liftHom_comp {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} {y : Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq t (asPA Fq)) :
    (liftHom Fq t y).comp (algebraMap (asBase Fq) (asCover Fq).B) = ptHom Fq t := by
  refine clsHom_ext Fq (fun a => ?_) ?_
  · show eval₂ (ptι Fq t) y (C a) = ptHom Fq t (algebraMap Fq (asBase Fq) a)
    rw [eval₂_C]
    rfl
  · show eval₂ (ptι Fq t) y (asP Fq) = ptHom Fq t (asPA Fq)
    rw [← hy, asP, eval₂_sub, eval₂_pow, eval₂_X]

theorem liftAt_pr {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} {y : Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq t (asPA Fq)) :
    liftAt Fq t y ≫ pr (asCover Fq) = t := by
  rw [liftAt, pr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, liftHom_comp Fq hy, spec_ptHom]

/-- The value in `F_q` of a deck transformation of the Artin-Schreier cover. -/
def deckVal (c : (asCover Fq).G) : Fq := Multiplicative.toAdd (show Multiplicative Fq from c)

theorem deckVal_mul (a b : (asCover Fq).G) : deckVal Fq (a * b) = deckVal Fq a + deckVal Fq b := rfl

/-- The ring automorphism of `Ω` underlying `τ`. -/
def autHom (τ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)) : Ω →+* Ω := (Spec.preimage τ).hom

theorem autHom_ptHom {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} {τ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)}
    (hτ : τ ≫ t = t) (a : asBase Fq) : autHom τ (ptHom Fq t a) = ptHom Fq t a := by
  have h1 : Spec.map (CommRingCat.ofHom ((autHom τ).comp (ptHom Fq t))) = Spec.map (CommRingCat.ofHom (ptHom Fq t)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, spec_ptHom, autHom, CommRingCat.ofHom_hom, Spec.map_preimage, hτ]
  exact congrArg (fun g : CommRingCat.of (asBase Fq) ⟶ CommRingCat.of Ω => g.hom a) (Spec.map_injective h1)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_PtAut =====
section

/-!
# S4-EtLpsi, part 2: stalks of a pullback are equivariant

For `f : X ⟶ Y`, a geometric point `s` of `X` and an automorphism `τ` of `Spec Ω` over `X` (hence over `Y` through
`s ≫ f`), the stalk isomorphism `pullStalkIso : (f^*F)_s ≅ F_(s ≫ f)` intertwines the two actions of `τ`
(**`stalkAut_pullStalkIso`**). Proof: on fibres, `fiberMapIso` is the adjunction bijection of
`Over.map f ⊣ Over.pullback f`, natural in the source (`fiberMapIso_hom_autHom`); on germs, `pullStalkIso_germ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

theorem map_aut {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (hτ : τ ≫ s.pt = s.pt) :
    τ ≫ (s.map f).pt = (s.map f).pt := by
  show τ ≫ s.pt ≫ f = s.pt ≫ f
  rw [← Category.assoc, hτ]

theorem fiberMapIso_hom_app' (W : Y.Etale) (b : (s.map f).point.fiber.obj W) :
    (fiberMapIso f s).hom.app W b = (CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _ b ≫ 𝟙 _ := rfl

theorem autHom_app' {Z : Scheme.{u}} (t : GeomPt Z) {τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)}
    (hτ : τ ≫ t.pt = t.pt) (W : Z.Etale) (b : t.point.fiber.obj W) :
    (t.autHom τ hτ).hom.app W b =
      (Over.homMk τ hτ : CategoryTheory.Over.mk t.pt ⟶ CategoryTheory.Over.mk t.pt) ≫ b := rfl

theorem homMk_map {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (hτ : τ ≫ s.pt = s.pt) :
    (Over.homMk τ (map_aut f s hτ) :
      CategoryTheory.Over.mk (s.map f).pt ⟶ CategoryTheory.Over.mk (s.map f).pt) =
      (CategoryTheory.Over.map f).map
        (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) := by
  ext; rfl

/-- `fiberMapIso` commutes with the action of `τ` on fibres. -/
theorem fiberMapIso_hom_autHom {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (W : Y.Etale) (b : (s.map f).point.fiber.obj W) :
    (fiberMapIso f s).hom.app W (((s.map f).autHom τ (map_aut f s hτ)).hom.app W b) =
      (s.autHom τ hτ).hom.app ((etPull f).obj W) ((fiberMapIso f s).hom.app W b) := by
  have h1 : (fiberMapIso f s).hom.app W (((s.map f).autHom τ (map_aut f s hτ)).hom.app W b) =
      (CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _
        ((Over.homMk τ (map_aut f s hτ) :
          CategoryTheory.Over.mk (s.map f).pt ⟶ CategoryTheory.Over.mk (s.map f).pt) ≫ b) ≫ 𝟙 _ := rfl
  have h2 : (s.autHom τ hτ).hom.app ((etPull f).obj W) ((fiberMapIso f s).hom.app W b) =
      (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫
        ((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _ b ≫ 𝟙 _) := rfl
  have mid : (CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _
        ((Over.homMk τ (map_aut f s hτ) :
          CategoryTheory.Over.mk (s.map f).pt ⟶ CategoryTheory.Over.mk (s.map f).pt) ≫ b) ≫ 𝟙 _ =
      (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫
        ((CategoryTheory.Over.mapPullbackAdj f).homEquiv _ _ b ≫ 𝟙 _) := by
    rw [homMk_map f s hτ]
    exact (congrArg (· ≫ 𝟙 _) ((CategoryTheory.Over.mapPullbackAdj f).homEquiv_naturality_left
      (Over.homMk τ hτ : CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) b)).trans
        (Category.assoc _ _ _)
  exact h1.trans (mid.trans h2.symm)

theorem fiberMapIso_inv_autHom {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (W : Y.Etale) (b : (s.map f).point.fiber.obj W) :
    (fiberMapIso f s).inv.app W ((s.autHom τ hτ).hom.app ((etPull f).obj W) ((fiberMapIso f s).hom.app W b)) =
      ((s.map f).autHom τ (map_aut f s hτ)).hom.app W b := by
  rw [← fiberMapIso_hom_autHom f s hτ W b]
  exact Iso.hom_inv_id_app_apply _ _ _

theorem injective_iso_hom {M N : ModuleCat.{u} Λ} (e : M ≅ N) : Function.Injective e.hom.hom :=
  fun _ _ h => e.toLinearEquiv.injective h

/-- **`pullStalkIso` is equivariant**: `τ` acts compatibly on `(f^*F)_s` and on `F_(s ≫ f)` (elements). -/
theorem stalkAut_pullStalkIso_apply {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ Y) (x : (s.stalkF Λ).obj ((pull f Λ).obj F)) :
    ((pullStalkIso f Λ s).hom.app F).hom (((s.stalkAut Λ τ hτ).app ((pull f Λ).obj F)).hom x) =
      (((s.map f).stalkAut Λ τ (map_aut f s hτ)).app F).hom (((pullStalkIso f Λ s).hom.app F).hom x) := by
  obtain ⟨W, b, z, hz⟩ := (s.map f).point.toPresheafFiber_jointly_surjective (P := F.obj)
    (((pullStalkIso f Λ s).hom.app F).hom x)
  have hb : (fiberMapIso f s).inv.app W ((fiberMapIso f s).hom.app W b) = b :=
    Iso.hom_inv_id_app_apply _ _ _
  have h1 := pullStalkIso_germ f s F W ((fiberMapIso f s).hom.app W b) z
  rw [hb] at h1
  have hx : x = (s.point.toPresheafFiber ((etPull f).obj W) ((fiberMapIso f s).hom.app W b)
      ((pull f Λ).obj F).obj).hom ((((pullAdj f Λ).unit.app F).hom.app (op W)).hom z) := by
    apply injective_iso_hom ((pullStalkIso f Λ s).app F)
    exact (h1.trans hz).symm
  rw [hx]
  have e1 := GeomPt.stalkAut_toPresheafFiber s Λ τ hτ ((pull f Λ).obj F) ((etPull f).obj W)
    ((fiberMapIso f s).hom.app W b) ((((pullAdj f Λ).unit.app F).hom.app (op W)).hom z)
  have e2 := pullStalkIso_germ f s F W
    ((s.autHom τ hτ).hom.app ((etPull f).obj W) ((fiberMapIso f s).hom.app W b)) z
  have e3 := GeomPt.stalkAut_toPresheafFiber (s.map f) Λ τ (map_aut f s hτ) F W b z
  have e4 := congrArg (fun d => ((s.map f).point.toPresheafFiber W d F.obj).hom z)
    (fiberMapIso_inv_autHom f s hτ W b)
  refine (congrArg ((pullStalkIso f Λ s).hom.app F).hom e1).trans ((e2.trans e4).trans ?_)
  rw [h1]
  exact e3.symm

end RamanujanPetersson.EtLpsi

end

end


