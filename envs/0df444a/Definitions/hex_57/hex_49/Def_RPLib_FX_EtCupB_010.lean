-- Prove2me | Definitions.hex_57.hex_49.Def_RPLib_FX_EtCupB_010
-- name    : RPLib_FX_EtCupB_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:21:56.822028+00:00
-- url     : https://prove2.me/theorems/5749cce0-7028-5e4f-be5e-0fb6132adda4
-- title:
--   Duality for the cup pairing on the affine line, library file 010
-- statement:
--   File 010 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
--   * `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
--   * `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
--   * `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
--   * `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
--   * `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d3.hex_08.Def_RPLib_FX_AuxSheaf_014

/-!
# Duality for the cup pairing on the affine line, library file 010

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
* `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
* `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
* `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
* `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
* `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2W_IPl =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form

For `A → B` injective with `g := Spec.map (A → B)` étale, `g (genPt B) = genPt A` (`gM_genPt`). The composite
`EE : Ω_A ≃+* Ω_B` of the identifications behind `conj` (`GenPt.sepE`), `GalTrE.sepE` and the point transport
`sepCongr` is `A`-linear (`EE_algebraMap`, from the `Over`-isomorphisms of geometric points and faithfulness of
`Spec`). `phi := galCongr ∘ galTrE g (genPt B) : Gal(genPt B) →* Gal(genPt A)` satisfies
`conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE` (`conj_phi`); it is injective (`phi_injective`), and every `ρ` whose
`EE`-conjugate fixes `B` is in its range (`exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac

section Congr

universe u

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem phi_injective : Function.Injective (phi A B hAB) := by
  intro σ σ' h
  apply conj_injective B
  intro x
  have := congrArg (fun τ => GenPt.conj A τ ((EE A B hAB).symm x)) h
  simp only [conj_phi, RingEquiv.apply_symm_apply] at this
  exact (EE A B hAB).symm.injective this

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2C_TrQ =====
section

/-!
# S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate

`A` a domain, `Ω = Ω_A`, `B = integralClosure A Ω`.
* `stabQ A Q ≤ Gal(η̄)`: the stabiliser of a prime `Q` of `B` (`mem_stabQ`; `II_eq_stabQ`: `II A t = stabQ A (PP A t)`);
* `isClosed_stabQ`;
* `isInvariant_Ω`: `B^{Gal(Ω/κ₀)} = A` for `A` integrally closed;
* **`exists_conj`**: two primes of `B` over the same prime of `A` are conjugate (profinite transitivity);
* `conjE`: `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`, with continuous inverse.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift

variable (A : Type) [CommRing A] [IsDomain A]

/-- The stabiliser of a prime `Q` of `integralClosure A Ω` in `Gal(η̄)`. -/
def stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) : Subgroup (Gal (GenBr.genPt A)) :=
  (MulAction.stabilizer ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) Q).comap
    (AbsWild.conjK A).toMonoidHom

theorem mem_stabQ_smul (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) (π : Gal (GenBr.genPt A)) :
    π ∈ stabQ A Q ↔ AbsWild.conjK A π • Q = Q := Iff.rfl

theorem mem_stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) (π : Gal (GenBr.genPt A)) :
    π ∈ stabQ A Q ↔ ∀ y, galB (GenPt.conj A π) y ∈ Q ↔ y ∈ Q := by
  simp only [AbsWild.galB_conj_eq_smul]
  rw [mem_stabQ_smul]
  constructor
  · intro h y
    conv_lhs => rw [← h]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  · intro h
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]

theorem II_eq_stabQ (t : Spec (CommRingCat.of A)) : GenPt.II A t = stabQ A (GenPt.PP A t) := by
  ext σ
  rw [GenPt.mem_II, mem_stabQ]

/-- **`stabQ A Q` is closed.** -/
theorem isClosed_stabQ (Q : Ideal (integralClosure A (GenPt.genS A).Ω)) :
    IsClosed (stabQ A Q : Set (Gal (GenBr.genPt A))) := by
  have hII : (stabQ A Q : Set (Gal (GenBr.genPt A))) =
      ⋂ b, {σ | galB (GenPt.conj A σ) b ∈ Q ↔ b ∈ Q} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact mem_stabQ A Q σ
  rw [hII]
  refine isClosed_iInter fun b => ?_
  let z := (GenPt.sepE A).symm (b : (GenPt.genS A).Ω)
  let H := (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))).fixingSubgroup
  have : FiniteDimensional (GenBr.genField A)
      (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hO : IsOpen (H : Set (Gal (GenBr.genPt A))) := IntermediateField.fixingSubgroup_isOpen _
  have hfix : ∀ σ τ : Gal (GenBr.genPt A), τ ∈ H → galB (GenPt.conj A (σ * τ)) b = galB (GenPt.conj A σ) b := by
    intro σ τ hτ
    apply Subtype.ext
    rw [galB_coe, galB_coe, GenPt.conj_apply, GenPt.conj_apply, AlgEquiv.mul_apply]
    have hz : τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z
      (IntermediateField.mem_adjoin_simple_self _ z)
    exact congrArg (fun w => GenPt.sepE A (σ w)) hz
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (H : Set (Gal (GenBr.genPt A))), ?_, hO.smul σ, ⟨1, H.one_mem, by show σ * 1 = σ; exact mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  intro h
  apply hσ
  have h' : galB (GenPt.conj A (σ * τ)) b ∈ Q ↔ b ∈ Q := h
  rwa [hfix σ τ hτ] at h'

variable {A}

/-- `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`. -/
def conjE {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) : stabQ A Q ≃* stabQ A P where
  toFun π := ⟨g * π * g⁻¹, by
    rw [mem_stabQ_smul, map_mul, map_mul, mul_smul, mul_smul, map_inv, ← hg, inv_smul_smul,
      (mem_stabQ_smul A Q π).1 π.2]⟩
  invFun τ := ⟨g⁻¹ * τ * g, by
    rw [mem_stabQ_smul, map_mul, map_mul, mul_smul, mul_smul, map_inv, hg, (mem_stabQ_smul A P τ).1 τ.2, ← hg,
      inv_smul_smul]⟩
  left_inv π := Subtype.ext (by simp [mul_assoc])
  right_inv τ := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem conjE_apply {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) (π : stabQ A Q) : (conjE g hg π : Gal (GenBr.genPt A)) = g * π * g⁻¹ :=
  rfl

theorem continuous_conjE_symm {P Q : Ideal (integralClosure A (GenPt.genS A).Ω)} (g : Gal (GenBr.genPt A))
    (hg : AbsWild.conjK A g • Q = P) : Continuous (conjE g hg).symm :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrB =====
section

/-!
# S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base

`B` etale over `A` (domains, `A → B` injective), `v` a point of `Spec B` with trivial residue extension.
* `continuous_phi`: `phi : Gal(η̄_B) →* Gal(η̄_A)` is continuous;
* `GamB := (stabQ A QA).comap phi ⊇ II B v` (`II_le_GamB`), `phiE : GamB ≃* stabQ A QA`, continuous inverse;
* **`exists_inj_chart`**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stabQ A QA, (j* G')_η̄)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `phi⁻¹(stab QA)`. -/
abbrev GamB (v : Spec (CommRingCat.of B)) : Subgroup (Gal (GenBr.genPt B)) :=
  (stabQ A (IStab.QA A B hAB v)).comap (phi A B hAB)

theorem II_le_GamB (v : Spec (CommRingCat.of B)) : GenPt.II B v ≤ GamB A B hAB v := fun σ hσ =>
  (mem_stabQ A _ _).2 (IStab.phi_mem_stab A B hAB v σ hσ)

/-- `phi : GamB ≃* stab QA`. -/
def phiE [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) :
    GamB A B hAB v ≃* stabQ A (IStab.QA A B hAB v) :=
  MulEquiv.ofBijective (((phi A B hAB).comp (GamB A B hAB v).subtype).codRestrict _ fun σ => σ.2)
    ⟨fun a b h => Subtype.ext (phi_injective A B hAB (congrArg Subtype.val h)), fun τ => by
      obtain ⟨σ, hσ⟩ := IStab.exists_phi_of_stab A B hAB v hPP hresB τ ((mem_stabQ A _ _).1 τ.2)
      have hm : σ ∈ GamB A B hAB v := by
        show phi A B hAB σ ∈ stabQ A (IStab.QA A B hAB v)
        rw [hσ]
        exact τ.2
      exact ⟨⟨σ, hm⟩, Subtype.ext hσ⟩⟩

theorem phiE_apply [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) (σ : GamB A B hAB v) :
    (phiE A B hAB v hPP hresB σ : Gal (GenBr.genPt A)) = phi A B hAB σ := rfl

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ExtC =====
section

/-!
# S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`,
`0 → j_* G → j_* I → J → 0` (`presA`, `J = im(j_* I → j_* Q)`).
* `flatU j a : Λ_U ⟶ F` for `a : Λ_X ⟶ j_* F` (restriction, `Λ_U ≅ j^* Λ_X`, counit);
* **`resPush_deltaA`**: `resPush (δ_A y) = δ_U (flatU (y ≫ ι_J))` for `y : Λ_X ⟶ J`
  (`Ext.mapExactFunctor_extClass`, `extClass_naturality` along the counit map `j^*(presA) ⟶ injPres G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `a : Λ_X ⟶ j_* F` seen on `U`: `Λ_U ≅ j^* Λ_X ⟶ j^* j_* F ⟶ F`. -/
abbrev flatU {F : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) : unitSh Λ U ⟶ F :=
  (resUnitIsoOf (Λ := Λ) j).inv ≫ (res j Λ).map a ≫ (resAdj j Λ).counit.app F

theorem flatU_comp {F F' : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) (φ : F ⟶ F') :
    flatU j (a ≫ (push j Λ).map φ) = flatU j a ≫ φ := by
  have h := (resAdj j Λ).counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at h
  simp only [flatU, Functor.map_comp, Category.assoc]
  rw [h]

theorem flatU_add {F : EtSh Λ U} (a b : unitSh Λ X ⟶ (push j Λ).obj F) :
    flatU j (a + b) = flatU j a + flatU j b := by
  simp only [flatU, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImA =====
section

/-!
# S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`.
* `card_range_eq_quot`: a generic counting lemma for abelian groups (all the quotient algebra happens here, so the
  kernel never unfolds the `Ext` group structure);
* `flatU` is a bijection `Γ(X, j_* F) ≃ Γ(U, F)`;
* `dUf G a := δ_U (flatU a) ∈ Ext¹(Λ_U, G)`, additive (`dUf_add`). `EtH2C_ImB`: onto, kernel; `EtH2C_ImC`:
  `card_im_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem flatU_eq {F : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) :
    flatU j a = (resUnitIsoOf (Λ := Λ) j).inv ≫ ((resAdj j Λ).homEquiv _ _).symm a := by
  simp only [flatU, Adjunction.homEquiv_counit]

theorem flatU_surjective (F : EtSh Λ U) : Function.Surjective (flatU j (F := F)) := by
  intro b
  refine ⟨(resAdj j Λ).homEquiv _ _ ((resUnitIsoOf (Λ := Λ) j).hom ≫ b), ?_⟩
  rw [flatU_eq, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]

theorem flatU_injective (F : EtSh Λ U) : Function.Injective (flatU j (F := F)) := by
  intro a b h
  rw [flatU_eq, flatU_eq] at h
  exact ((resAdj j Λ).homEquiv _ _).symm.injective ((cancel_epi _).1 h)

/-- `dUf G a := δ_U (flatU a) = flatU a ∘ extClass(injPres G)`: `Γ(X, j_* Q) → Ext¹(Λ_U, G)`. -/
def dUf (G : EtSh Λ U) (a : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) : Ext (unitSh Λ U) G 1 :=
  (Ext.mk₀ (flatU j a)).comp (injPres_shortExact G).extClass (zero_add 1)

theorem dUf_add (G : EtSh Λ U) (a b : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) :
    dUf j G (a + b) = dUf j G a + dUf j G b := by
  unfold dUf
  rw [flatU_add, Ext.mk₀_add, Ext.add_comp]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImB =====
section

/-!
# S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`

* `dUf_surj`: every class is `δ_U` of a section of `Q` (`I` injective), lifted along `flatU`;
* `dUf_eq_zero`: `dUf a = 0` implies `a` factors through `image(j_* I → j_* Q)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_surj (G : EtSh Λ U) (e : Ext (unitSh Λ U) G 1) : ∃ a, dUf j G a = e := by
  obtain ⟨x₃, hx⟩ := Ext.covariant_sequence_exact₁ (hS := injPres_shortExact G) (x₁ := e)
    (hx₁ := Ext.eq_zero_of_injective _) (hn₀ := zero_add 1)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₃
  obtain ⟨a, rfl⟩ := flatU_surjective j _ s
  exact ⟨a, hx⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImC =====
section

/-!
# S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`

* `rP` = `resPush` on `Ext`; `dUf ∘ ι = rP ∘ δ_X` (`dUf_iota`, from `resPush_deltaA`); `δ_X` is onto (`deltaX_surj`);
* **`card_im_eq`**: `|range(Γ(X, j_* Q) → Γ(X, R¹))| = |Ext¹(Λ_U, G) / range rP|` (generic `card_range_eq_quot`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem rightComp_eq_zero_iff (G : EtSh Λ U) (s : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) :
    Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push j Λ) G)) s = 0 ↔
      ∃ y, Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) y = s := by
  have hS := LerayG.presB_shortExact (push j Λ) G
  have := hS.mono_f
  constructor
  · intro h
    exact ⟨hS.exact.lift s h, hS.exact.lift_f s h⟩
  · rintro ⟨y, rfl⟩
    show (y ≫ Abelian.image.ι _) ≫ cokernel.π _ = 0
    rw [Category.assoc, show Abelian.image.ι (LerayG.pushπ (push j Λ) G) ≫
      cokernel.π (LerayG.pushπ (push j Λ) G) = 0 from (LerayG.presB (push j Λ) G).zero, comp_zero]

end RamanujanPetersson.EtH2C

end

end


