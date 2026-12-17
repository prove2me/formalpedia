-- Prove2me | Definitions.hex_78.hex_0f.Def_RPLib_FX_MoB_018
-- name    : RPLib_FX_MoB_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:07:53.686916+00:00
-- url     : https://prove2.me/theorems/780f076d-c93d-5b16-826b-af3766f6baad
-- title:
--   Katz's fourth-moment reduction, library file 018
-- statement:
--   File 018 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_MomentB_Slk`: S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_92.hex_0d.Def_RPLib_FX_MoB_001
import Definitions.hex_7d.hex_11.Def_RPLib_FX_MoB_003
import Definitions.hex_47.hex_7d.Def_RPLib_FX_MoB_004
import Definitions.hex_d1.hex_9a.Def_RPLib_FX_MoB_006
import Definitions.hex_f3.hex_eb.Def_RPLib_FX_MoB_011
import Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012

/-!
# Katz's fourth-moment bound, library file 018

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_MomentB_Slk`: S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

variable {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] (F : EtSh Λ X)

variable {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- Restriction `H^n_E(S) → H^n_E(S \ O)`. -/
def resCE (n : ℕ) : HE E F S n →+ HE E F (S \ (O : Set X)) n :=
  ((heEquiv E F (wvSet_Z hS O) n).symm.toAddMonoidHom.comp (Hmap Λ (excE E F S O).g n)).comp
    (heEquiv E F (wvSet_cut hS) n).toAddMonoidHom

/-- **Excision for `HE`, exactness at `H^n_E(S)`.** -/
theorem extOE_resCE_exact (n : ℕ) : Function.Exact (extOE E F hS O n) (resCE E F hS O n) :=
  exact_conj (heEquiv E F (wvSet_U hS O) n) (heEquiv E F (wvSet_cut hS) n)
    (heEquiv E F (wvSet_Z hS O) n) (excE_exact₂ E F S O n)

end ExcE

namespace Cpt

end Cpt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_MomentB_Slk =====
section

/-!
# S4-MomentB, item 7 with slack: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`, `c < n`

The finite-level bound may carry a constant (the torsion length `t` of the `O`-coinvariants, as in
`card_H2cEnd_le`, independent of `n`); one level `n > c` still gives `rank ≤ k`.

* `finrank_le_of_card_le_add`, `M4_le_of_card_coinv_red_add`, `M4_le_of_card_coinvEndEnd_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation IsLocalRing

section Rank

end Rank

variable {d : Type*} [Fintype d] [DecidableEq d]
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

theorem M4_le_of_card_coinv_red_add [Finite (O ⧸ maximalIdeal O)] {Γ : Type*} [Group Γ]
    {MO : Type*} [AddCommGroup MO] [Module O MO] [Module.Finite O MO]
    (ρO : Representation O Γ MO) (G : Subgroup (GL d K))
    (ρK : Representation K Γ (Module.End K (Matrix d d K)))
    (hρ : ∀ γ : Γ, ∃ g ∈ G, ∀ ψ, ρK γ ψ = adL g * ψ * adL g⁻¹)
    (ι : MO →ₗ[O] Module.End K (Matrix d d K)) (hι : ∀ g x, ι (ρO g x) = ρK g (ι x))
    (hspan : Submodule.span K (Set.range ι) = ⊤)
    {W : Type*} [AddCommGroup W] [Module O W] (τ : Representation O Γ W)
    (f : MO →ₗ[O] W) (hf : Function.Surjective f) (hfi : ∀ g, f ∘ₗ ρO g = τ g ∘ₗ f)
    {m k c : ℕ} (hc : c < m) (hI : ∀ a ∈ maximalIdeal O ^ m, ∀ w : W, a • w = 0)
    (hker : LinearMap.ker f ≤ (maximalIdeal O ^ m) • (⊤ : Submodule O MO))
    [Finite (Coinvariants τ)]
    (hcard : Nat.card (Coinvariants τ) ≤ Nat.card (O ⧸ maximalIdeal O) ^ (k * m + c)) :
    Larsen.M4 G ≤ k := by
  let e := coinvRedEquiv ρO τ f hf hfi (maximalIdeal O ^ m) hI hker
  have : Finite (Coinvariants ρO ⧸ (maximalIdeal O ^ m) • (⊤ : Submodule O (Coinvariants ρO))) :=
    Finite.of_equiv _ e.symm.toEquiv
  have h1 : finrank O (Coinvariants ρO) ≤ k := by
    apply finrank_le_of_card_le_add hc
    rw [Nat.card_congr e.toEquiv]
    exact hcard
  have h2 := finrank_coinv_le_of_lattice (K := K) ρO ρK ι hι hspan
  exact (M4_le_finrank_coinv ρK G hρ).trans (h2.trans h1)

/-- **Item 7, algebraic end, with slack**: `M4 ≤ k` from `|(End (End T_Λ))_Γ| ≤ |O/𝔪|^(k n + c)`,
`c < n`. -/
theorem M4_le_of_card_coinvEndEnd_add [Finite (O ⧸ maximalIdeal O)] {Γ : Type*} [Group Γ]
    {Λ : Type*} [CommRing Λ] [Finite Λ] [Algebra O Λ] (hsur : Function.Surjective (algebraMap O Λ))
    {n k c : ℕ} (hc : c < n) (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n) (r : Γ →* GL d O)
    (hcard : Nat.card (Coinvariants (linHom (conjRepS Λ (redGL Λ r)) (conjRepS Λ (redGL Λ r)))) ≤
      Nat.card (O ⧸ maximalIdeal O) ^ (k * n + c)) :
    Larsen.M4 (redGL K r).range ≤ k := by
  let τ := linHom (conjRepS Λ (redGL Λ r)) (conjRepS Λ (redGL Λ r))
  let τO : Representation O Γ (Module.End Λ (Matrix d d Λ)) := resRep O τ
  have : Finite (Module.End Λ (Matrix d d Λ)) := Module.finite_of_finite Λ
  have : Finite (Coinvariants τO) := Finite.of_surjective _ (Coinvariants.mk_surjective τO)
  refine M4_le_of_card_coinv_red_add (linHom (conjRepS O r) (conjRepS O r)) (redGL K r).range
    (linHom (conjRepS K (redGL K r)) (conjRepS K (redGL K r)))
    (fun γ => ⟨redGL K r γ, ⟨γ, rfl⟩, conj_eq_adL (redGL K r) γ⟩)
    (baseEnd K) (baseEnd_conj K r) (span_range_baseEnd K) τO (baseEnd Λ)
    (baseEnd_surjective Λ hsur) (fun g => LinearMap.ext fun ψ => baseEnd_conj Λ r g ψ) hc
    (fun a ha w => by rw [← algebraMap_smul Λ a w, hkill a ha, zero_smul])
    (ker_baseEnd_le Λ _ hker) ?_
  rw [card_coinv_res hsur τ τO fun g w => rfl]
  exact hcard

end RamanujanPetersson.MomentB


end


