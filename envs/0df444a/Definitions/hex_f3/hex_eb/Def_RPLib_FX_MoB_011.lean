-- Prove2me | Definitions.hex_f3.hex_eb.Def_RPLib_FX_MoB_011
-- name    : RPLib_FX_MoB_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:52:23.09479+00:00
-- url     : https://prove2.me/theorems/f3eb74f3-4fd3-5b3e-a45f-067d85d89e77
-- title:
--   Katz's fourth-moment reduction, library file 011
-- statement:
--   File 011 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Sh4a`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`
--   * `S4.Def_RP_MomentB_M4s`: S4-MomentB, item 7 sheaf link (part 3): `M4 ≤ k` from the coinvariants of `End (End T_Λ)`
--   * `S4.Def_RP_MomentB_Qd4`: S4-MomentB, item 6a algebra: `(V ⊗ V ⊗ V' ⊗ V')_Γ ↠ (End (End V))_Γ`
--   * `S4.Def_RP_MomentB_Qd5`: S4-MomentB, item 6a algebra (part 2): `Φ` is an onto intertwiner; the coinvariant bound
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b8.hex_18.Def_RPLib_FX_FourC_005
import Definitions.hex_4b.hex_24.Def_RPLib_FX_MoA_002

/-!
# Katz's fourth-moment bound, library file 011

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Sh4a`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`
* `S4.Def_RP_MomentB_M4s`: S4-MomentB, item 7 sheaf link (part 3): `M4 ≤ k` from the coinvariants of `End (End T_Λ)`
* `S4.Def_RP_MomentB_Qd4`: S4-MomentB, item 6a algebra: `(V ⊗ V ⊗ V' ⊗ V')_Γ ↠ (End (End V))_Γ`
* `S4.Def_RP_MomentB_Qd5`: S4-MomentB, item 6a algebra (part 2): `Φ` is an onto intertwiner; the coinvariant bound
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Sh4a =====
section

/-!
# S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`

For a composite `σ = σa ≫ σb` of sections of the coordinate projections `A⁴ ⟶ A³ ⟶ A²`:
compact-support Leray along `A^(n+1) ⟶ A^n` (S4-EtLeray, `anLerayEquiv`) with the section
computation `R^0 pr_!(σ_* G) ≅ G`, `R^(q+1) pr_!(σ_* G) = 0` (S4-FourierB, `Sect`), twice.

* `loft_an`, `isClosedImmersion_sect`;
* `hcSectStep : H^k_c(A^(n+1), σ_* G) ≃+ H^k_c(A^n, G)`;
(part 1; `hcSig`, `hcPlane` in `Def_RP_MomentB_Sh4b`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D

variable (K : Type) [Field K] [IsAlgClosed K]

instance loft_an (n : ℕ) : LocallyOfFiniteType (An.toSpecK K n) := by
  have h := (EtLeray.anZ_noeth_loft K n).2
  rw [← (An.cpt K n).comm]
  infer_instance

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p]
  [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- One step: `H^k_c(A^(n+1), σ_* G) ≃+ H^k_c(A^n, G)` for a section `σ` of `A^(n+1) ⟶ A^n`. -/
def hcSectStep (n : ℕ) (σ : An K n ⟶ An K (n + 1)) (hσ : σ ≫ An.proj K n = 𝟙 _)
    (G : EtSh Λ (An K n)) (k : ℕ) :
    (An.cpt K (n + 1)).Hc Λ Set.univ ((push σ Λ).obj G) k ≃+ (An.cpt K n).Hc Λ Set.univ G k :=
  (anLerayEquiv K Λ p l hl m hΛ n ((push σ Λ).obj G) 0 (fun q hq => by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact isZero_rshriek_sect (An.projCpt K n)
        ((An.projCpt K n).i ≫ (An.projCpt K n).fbar ≫ An.toSpecK K n) σ hσ q' G) k).symm.trans
    (hcIsoL Λ (An.cpt K n) (rshriekSectIsoZero (An.projCpt K n)
      ((An.projCpt K n).i ≫ (An.projCpt K n).fbar ≫ An.toSpecK K n) σ hσ G) k).toAddEquiv

end RamanujanPetersson.MomentB

end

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

/-- Restriction of scalars of a representation along `R → S`. -/
noncomputable def resRep (R : Type*) {S Γ W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Monoid Γ] [AddCommGroup W] [Module S W] [Module R W] [IsScalarTower R S W]
    (τ : Representation S Γ W) : Representation R Γ W where
  toFun g := (τ g).restrictScalars R
  map_one' := LinearMap.ext fun w => by simp
  map_mul' g h := LinearMap.ext fun w => by simp

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Qd4 =====
section

/-!
# S4-MomentB, item 6a algebra: `(V ⊗ V ⊗ V' ⊗ V')_Γ ↠ (End (End V))_Γ`

`V` free with basis `b`, `σ` a representation on `V`, `σ'` one on `V'` with an equivariant onto map
`π : V' → V^*` (`V^*` with the dual representation; in the application `V' = Ḡ_η̄` and `π` comes
from the duality pairing `G ⊗ Ḡ → Λ(-1)`). Then
`Φ (v₁ ⊗ v₂ ⊗ f₁ ⊗ f₂) = (X ↦ (π f₂)(X v₂) • (π f₁ ⊗ v₁))` is an onto intertwiner
`((V ⊗ V) ⊗ V') ⊗ V' → End (End V)` (`linHom` of `linHom σ σ`), so
`|(End (End V))_Γ| ≤ |((V ⊗ V) ⊗ V' ⊗ V')_Γ|` (`card_coinvEndEnd_le`), in the matrix form of
`M4_le_of_card_coinvEndEnd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.MomentB

open Module Representation TensorProduct

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The building block `X ↦ g₂ (X v₂) • (g₁ ⊗ v₁)`. -/
noncomputable def phi4 (v₁ v₂ : V) (g₁ g₂ : Dual R V) : Module.End R (Module.End R V) :=
  LinearMap.smulRight (g₂ ∘ₗ LinearMap.applyₗ v₂) (LinearMap.smulRight g₁ v₁)

theorem phi4_apply (v₁ v₂ : V) (g₁ g₂ : Dual R V) (X : Module.End R V) (w : V) :
    phi4 v₁ v₂ g₁ g₂ X w = g₂ (X v₂) • g₁ w • v₁ := rfl

variable {V' : Type*} [AddCommGroup V'] [Module R V']

/-- `v ⊗ f ↦ π f ⊗ v ∈ End V`. -/
noncomputable def aMap (π : V' →ₗ[R] Dual R V) : V ⊗[R] V' →ₗ[R] Module.End R V :=
  lift ((LinearMap.smulRightₗ (R := R) (M₂ := V) (M := V)).flip.compl₂ π)

/-- `v ⊗ f ↦ (X ↦ π f (X v))`. -/
noncomputable def bMap (π : V' →ₗ[R] Dual R V) : V ⊗[R] V' →ₗ[R] Module.Dual R (Module.End R V) :=
  lift (((LinearMap.llcomp R (Module.End R V) V R).flip ∘ₗ
    (LinearMap.applyₗ (R := R) (M := V) (M₂ := V))).compl₂ π)

/-- `Φ : ((V ⊗ V) ⊗ V') ⊗ V' → End (End V)` through `π : V' → V^*`. -/
noncomputable def phiEE (π : V' →ₗ[R] Dual R V) :
    ((V ⊗[R] V) ⊗[R] V') ⊗[R] V' →ₗ[R] Module.End R (Module.End R V) :=
  lift ((LinearMap.smulRightₗ (R := R) (M₂ := Module.End R V) (M := Module.End R V)).flip.compl₁₂
      (aMap π) (bMap π)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R V V V' V').toLinearMap ∘ₗ
    (TensorProduct.assoc R (V ⊗[R] V) V' V').toLinearMap

theorem phiEE_tmul (π : V' →ₗ[R] Dual R V) (v₁ v₂ : V) (f₁ f₂ : V') :
    phiEE π (((v₁ ⊗ₜ v₂) ⊗ₜ f₁) ⊗ₜ f₂) = phi4 v₁ v₂ (π f₁) (π f₂) := by
  simp only [phiEE, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, lift.tmul, LinearMap.compl₁₂_apply, aMap, bMap,
    LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.smulRightₗ_apply]
  rfl

end RamanujanPetersson.MomentB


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

theorem phiEE_equivariant (σ : Representation R Γ V) (σ' : Representation R Γ V')
    (π : V' →ₗ[R] Dual R V) (hπ : ∀ γ f, π (σ' γ f) = σ.dual γ (π f)) (γ : Γ) :
    phiEE π ∘ₗ ((σ.tprod σ).tprod σ').tprod σ' γ =
      linHom (linHom σ σ) (linHom σ σ) γ ∘ₗ phiEE π := by
  ext v₁ v₂ f₁ f₂ X w
  simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.coe_restrictScalars, Representation.tprod_apply,
    map_tmul, phiEE_tmul, hπ, linHom_apply, phi4_apply, dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, map_smul, inv_inv]

/-- `Φ` is onto when `π` is (`V` free and finite). -/
theorem phiEE_surjective {d : Type*} [Fintype d] [DecidableEq d] (b : Basis d R V)
    (π : V' →ₗ[R] Dual R V) (hπ : Function.Surjective π) : Function.Surjective (phiEE π) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b.end.end.span_eq, Submodule.span_le]
  rintro _ ⟨⟨⟨i, k⟩, ⟨l, j⟩⟩, rfl⟩
  obtain ⟨f₁, hf₁⟩ := hπ (b.coord k)
  obtain ⟨f₂, hf₂⟩ := hπ (b.coord l)
  refine ⟨(((b i ⊗ₜ b j) ⊗ₜ f₁) ⊗ₜ f₂), ?_⟩
  rw [phiEE_tmul, hf₁, hf₂]
  refine b.end.ext fun q => ?_
  rcases q with ⟨a, c⟩
  rw [Basis.end_apply_apply]
  refine b.ext fun t => ?_
  rw [phi4_apply, Basis.end_apply_apply]
  by_cases hc : j = c <;> by_cases ha : l = a <;> by_cases hk : k = t <;>
    simp [hc, ha, hk, Basis.end_apply_apply, Prod.ext_iff, eq_comm]

end RamanujanPetersson.MomentB


end


