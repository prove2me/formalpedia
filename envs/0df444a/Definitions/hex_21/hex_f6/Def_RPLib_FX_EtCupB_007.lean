-- Prove2me | Definitions.hex_21.hex_f6.Def_RPLib_FX_EtCupB_007
-- name    : RPLib_FX_EtCupB_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:09:44.092875+00:00
-- url     : https://prove2.me/theorems/21f6a7e0-bf5d-5664-abfb-da01c47b8490
-- title:
--   Duality for the cup pairing on the affine line, library file 007
-- statement:
--   File 007 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
--   * `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
--   * `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
--   * `S4.Def_RP_EtCupB_Adj`: S4-EtCup-B, file 9: `c.ext ⊣ (c.j ≫ c.i)^*` for a compactification with `c.i` an isomorphism (`A1.cpt`)
--   * `S4.Def_RP_EtCupB_RowQ`: S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004

/-!
# Duality for the cup pairing on the affine line, library file 007

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
* `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
* `S4.Def_RP_EtCupB_Phi`: S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row
* `S4.Def_RP_EtCupB_Adj`: S4-EtCup-B, file 9: `c.ext ⊣ (c.j ≫ c.i)^*` for a compactification with `c.i` an isomorphism (`A1.cpt`)
* `S4.Def_RP_EtCupB_RowQ`: S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row
-/

set_option autoImplicit false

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

variable {A}

variable (A) [IsIntegrallyClosed A]

/-- `(integralClosure A Ω)^{Gal(Ω/κ₀)} = A`. -/
theorem isInvariant_Ω : Algebra.IsInvariant A (integralClosure A (GenPt.genS A).Ω)
    ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ σ : (GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω,
      σ (b : (GenPt.genS A).Ω) = b := fun σ => congrArg Subtype.val (hb σ)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := GenFrac.κ0 A) (K := (GenPt.genS A).Ω)
    (b : (GenPt.genS A).Ω)).2 hfix
  have hint : IsIntegral A c := by
    have hb' : IsIntegral A (b : (GenPt.genS A).Ω) := b.2
    rw [← hc] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (GenFrac.κ0 A) (GenPt.genS A).Ω)
      (algebraMap (GenFrac.κ0 A) (GenPt.genS A).Ω).injective).1 hb'
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨a, Subtype.ext ?_⟩
  show algebraMap A (GenPt.genS A).Ω a = b
  rw [IsScalarTower.algebraMap_apply A (GenFrac.κ0 A) (GenPt.genS A).Ω, ha]
  exact hc

/-- **Conjugacy of primes over a prime of `A`** (profinite transitivity). -/
theorem exists_conj (P Q : Ideal (integralClosure A (GenPt.genS A).Ω)) [P.IsPrime] [Q.IsPrime]
    (h : Q.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) =
      P.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω))) :
    ∃ g : Gal (GenBr.genPt A), AbsWild.conjK A g • Q = P := by
  let _ : TopologicalSpace (integralClosure A (GenPt.genS A).Ω) := ⊥
  have : DiscreteTopology (integralClosure A (GenPt.genS A).Ω) := ⟨rfl⟩
  have : ContinuousSMul ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω)
      (integralClosure A (GenPt.genS A).Ω) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have hx : IsIntegral (GenFrac.κ0 A) (x : (GenPt.genS A).Ω) := Algebra.IsIntegral.isIntegral _
    have := IntermediateField.adjoin.finiteDimensional hx
    refine Subgroup.isOpen_mono
      (H₁ := (IntermediateField.adjoin (GenFrac.κ0 A) {(x : (GenPt.genS A).Ω)}).fixingSubgroup) ?_
      (IntermediateField.fixingSubgroup_isOpen _)
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact Subtype.ext (hσ _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  have := isInvariant_Ω A
  obtain ⟨g', hg'⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := (GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) Q P h
  refine ⟨(AbsWild.conjK A).symm g', ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact hg'.symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfS =====
section

/-!
# S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient

* **`z1_eq_zero_of_tame`**: `G` profinite, `c ∈ Z1 ρ I` (locally constant cocycle on the subgroup `I`), `ρ` with open
  kernel, `P ≤ I` pro-(unit in `Λ`). If `ρ n = 1` and every open normal `V` contains `n ^ u · π⁻¹` for a unit `u` and
  `π ∈ P`, then `c n = 0`.
* **`exists_desc`**: `I ≤ G` closed (`G` compact), `ψ : G →* H` continuous (`H` T2), `c : I → M` locally constant and
  constant on the fibres of `ψ`: it descends to a locally constant `c̄` on `I.map ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Van

end Van

section Desc

variable {G H M : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H]
  [T2Space H]

/-- **Descent of locally constant functions** along a continuous homomorphism, from a closed subgroup. -/
theorem exists_desc (I : Subgroup G) (hI : IsClosed (I : Set G)) (ψ : G →* H) (hψ : Continuous ψ)
    {c : I → M} (hcl : IsLocallyConstant c) (hfib : ∀ σ τ : I, ψ σ = ψ τ → c σ = c τ) :
    ∃ cb : I.map ψ → M, IsLocallyConstant cb ∧ ∀ σ : I, cb ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩ = c σ := by
  have hpre : ∀ τ : I.map ψ, ∃ σ : I, ψ σ = τ := fun τ => by
    obtain ⟨σ, hσ, he⟩ := Subgroup.mem_map.1 τ.2
    exact ⟨⟨σ, hσ⟩, he⟩
  let cb : I.map ψ → M := fun τ => c (hpre τ).choose
  have hcb : ∀ σ : I, cb ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩ = c σ := fun σ =>
    hfib _ _ (hpre ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩).choose_spec
  refine ⟨cb, ?_, hcb⟩
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI.isCompact
  let f : I → I.map ψ := fun σ => ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩
  have hf : Continuous f := (hψ.comp continuous_subtype_val).subtype_mk _
  have hfs : Function.Surjective f := fun τ => ⟨(hpre τ).choose, Subtype.ext (hpre τ).choose_spec⟩
  have hfib' : ∀ m : M, cb ⁻¹' {m} = f '' (c ⁻¹' {m}) := by
    intro m
    ext τ
    obtain ⟨σ, rfl⟩ := hfs τ
    constructor
    · intro h
      refine ⟨σ, ?_, rfl⟩
      have h' : cb (f σ) = m := h
      rw [show cb (f σ) = c σ from hcb σ] at h'
      exact h'
    · rintro ⟨σ', h', he⟩
      show cb (f σ) = m
      rw [← he, show cb (f σ') = c σ' from hcb σ']
      exact h'
  have hcl' : ∀ m : M, IsClosed (cb ⁻¹' {m}) := fun m => by
    rw [hfib' m]
    exact ((hcl.isClosed_fiber m).isCompact.image hf).isClosed
  have hfin : (Set.range cb).Finite := by
    have h1 : Set.range cb ⊆ Set.range c := by
      rintro _ ⟨τ, rfl⟩
      exact ⟨_, rfl⟩
    exact (hcl.range_finite).subset h1
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro m
  have hcomp : (cb ⁻¹' {m})ᶜ = ⋃ m' ∈ (Set.range cb) \ {m}, cb ⁻¹' {m'} := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_sdiff,
      Set.mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨cb τ, ⟨⟨τ, rfl⟩, h⟩, rfl⟩
    · rintro ⟨m', ⟨-, hm'⟩, h⟩
      rw [h]
      exact hm'
  rw [← isClosed_compl_iff, hcomp]
  exact (hfin.sdiff).isClosed_biUnion fun m' _ => hcl' m'

end Desc

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Phi =====
section

/-!
# S4-EtCup-B, file 11 (step A): a class with zero cup products, as a map into the Leray row

For `v : L ⟶ R¹f_!F` (`L` on the base with free closed stalks):
* `phiV v : G ⊗ f^*L ⟶ R¹pr2_!(F ⊠ G)`, `:= (G ◁ f^*v) ≫ swap ≫ kunRelIso⁻¹`;
* `diagD e : (c.prod c).ext (F ⊠ G) ⟶ dP_* (c.ext Λ)`, the restriction to the diagonal followed by `e : F ⊗ G ⟶ Λ`;
* **`cupGen_zero_row`**: if `(v ▷ _) ≫ cupGen … e = 0` (`tr` mono) then
  `R¹fbar_*(c.ext (phiV v) ≫ keyIso⁻¹) ≫ relRowIso⁻¹ ≫ R²(π_* fbar_*)(diagD e) = 0`
  (the hypothesis of step C, `row_strong`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

section Alg

variable {A : Type*} [Category A]

/-- Algebra of `row_zero`. -/
theorem rowZ_alg [Preadditive A] {X0 RK RR R2' R2 T T' : A} (a : X0 ⟶ RK) (ki : RR ≅ RK) (ro : R2' ≅ RR)
    (rp : R2 ≅ R2') (rp' : T ≅ T') (le : R2 ≅ RK) (hl : le = rp ≪≫ ro ≪≫ ki) (d : R2 ⟶ T) (d' : R2' ⟶ T')
    (hd : d ≫ rp'.hom = rp.hom ≫ d') (h : a ≫ le.inv ≫ d = 0) : (a ≫ ki.inv) ≫ ro.inv ≫ d' = 0 := by
  have h1 := congrArg (fun u => u ≫ rp'.hom) h
  simp only [Category.assoc, zero_comp, hd, hl, Iso.trans_inv, Iso.inv_hom_id_assoc] at h1
  rw [Category.assoc]
  exact h1

end Alg

section Diag

end Diag

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Adj =====
section

/-!
# S4-EtCup-B, file 9: `c.ext ⊣ (c.j ≫ c.i)^*` for a compactification with `c.i` an isomorphism (`A1.cpt`)

* `pushPullAdj i` (`i` an isomorphism): `i_* ⊣ i^*`, the inverse adjunction of `pullAdj i`;
* **`extAdj c e he : c.ext Λ ⊣ pull e Λ`** (`e = c.j ≫ c.i`), with **`extAdj_unit_tauE`**: its unit followed by `tauE` is the
  unit of `j_! ⊣ j^*`; `isIso_extAdj_unit`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ] {K : Type} [Field K]

theorem isIso_pullAdj_unit_of_isIso {X Z : Scheme.{0}} (gX : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gX] (i : Z ⟶ X) [IsIso i] (G : EtSh Λ X) : IsIso ((pullAdj i Λ).unit.app G) :=
  FourierA.isIso_unit_of_closed gX i G fun x _ hx => absurd (i.homeomorph.surjective x) hx

/-- `i_* ⊣ i^*` for an isomorphism `i`. -/
def pushPullAdj {X Z : Scheme.{0}} (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX] (i : Z ⟶ X)
    [IsIso i] : push i Λ ⊣ pull i Λ :=
  haveI : ∀ G, IsIso ((pullAdj i Λ).unit.app G) := isIso_pullAdj_unit_of_isIso gX i
  haveI : ∀ G, IsIso ((pullAdj i Λ).counit.app G) := fun _ => inferInstance
  (pullAdj i Λ).toEquivalence.symm.toAdjunction

theorem pushPullAdj_unit {X Z : Scheme.{0}} (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]
    (i : Z ⟶ X) [IsIso i] (G : EtSh Λ Z) :
    (pushPullAdj gX i).unit.app G ≫ (pullAdj i Λ).counit.app G = 𝟙 G := by
  have : ∀ G, IsIso ((pullAdj i Λ).unit.app G) := isIso_pullAdj_unit_of_isIso gX i
  have : ∀ G, IsIso ((pullAdj i Λ).counit.app G) := fun _ => inferInstance
  have h : (pushPullAdj (Λ := Λ) gX i).unit.app G = inv ((pullAdj i Λ).counit.app G) := by
    simp [pushPullAdj]
  rw [h]
  exact IsIso.inv_hom_id _

section Cpt

variable {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (gP : c.P ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gP] [IsIso c.i] (e : X ⟶ c.P) (he : e = c.j ≫ c.i)

/-- **The adjunction `c.ext ⊣ e^*`**, `e = c.j ≫ c.i` with `c.i` an isomorphism. -/
def extAdj : c.ext Λ ⊣ pull e Λ :=
  ((lshPullAdj c.j Λ).comp (pushPullAdj gP c.i)).ofNatIsoRight (pullCompIso' Λ c.j c.i e he).symm

theorem extAdj_unit_tauE (G : EtSh Λ X) :
    (extAdj c gP e he).unit.app G ≫ tauE c.j c.i e he G = (lshPullAdj c.j Λ).unit.app G := by
  have h1 : (extAdj (Λ := Λ) c gP e he).unit.app G = ((lshPullAdj c.j Λ).unit.app G ≫
      (pull c.j Λ).map ((pushPullAdj gP c.i).unit.app ((lsh c.j Λ).obj G))) ≫
        (pullCompIso' Λ c.j c.i e he).inv.app ((push c.i Λ).obj ((lsh c.j Λ).obj G)) := by
    simp [extAdj, Adjunction.ofNatIsoRight]
  rw [h1, tauE_def, Category.assoc, Category.assoc]
  have h2 : (pullCompIso' Λ c.j c.i e he).inv.app ((push c.i Λ).obj ((lsh c.j Λ).obj G)) ≫
      (pullCompIso' Λ c.j c.i e he).hom.app ((push c.i Λ).obj ((lsh c.j Λ).obj G)) = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  rw [reassoc_of% h2]
  refine (congrArg (fun t => (lshPullAdj c.j Λ).unit.app G ≫ t) ?_).trans (Category.comp_id _)
  exact ((pull c.j Λ).map_comp _ _).symm.trans
    ((congrArg (pull c.j Λ).map (pushPullAdj_unit gP c.i ((lsh c.j Λ).obj G))).trans ((pull c.j Λ).map_id _))

theorem isIso_tauE (G : EtSh Λ X) : IsIso (tauE c.j c.i e he G) := by
  rw [tauE_def]
  infer_instance

theorem isIso_extAdj_unit (G : EtSh Λ X) : IsIso ((extAdj (Λ := Λ) c gP e he).unit.app G) := by
  have := isIso_tauE (Λ := Λ) c e he G
  have : IsIso ((lshPullAdj c.j Λ).unit.app G) := EtArithP.isIso_lshPullAdj_unit c.j G
  have : IsIso ((extAdj c gP e he).unit.app G ≫ tauE c.j c.i e he G) := by
    rw [extAdj_unit_tauE]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (tauE c.j c.i e he G)

end Cpt

instance isIso_A1_i (k : Type) [Field k] : IsIso (A1.cpt k).i := inferInstanceAs (IsIso (𝟙 _))

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_RowQ =====
section

/-!
# S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row

`π := prodPr c c` (second projection of `c.P ×_S c.P`), `Δ := dP c`.
* `diagPrIso Y : Y ≅ π_* Δ_* Y` and `diag_acyc`: `Δ_* Y` is `π_*`-acyclic;
* `row_zero`: the conclusion of `cupGen_zero` in terms of the Leray row.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtPBC.EtMV

section Geo

end Geo

section Row

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (E : EtSh Λ (pullback f0 g)) (hE : ∀ q : ℕ, q ≠ 1 → IsZero (((c0.baseChange g).Rshriek Λ q).obj E))

/-- **A class dying in `R²(π fbar)_*` dies in the Leray row.** -/
theorem row_zero [PreservesFiniteLimits (push (prodPr c0 d) Λ)] [PreservesFiniteLimits (push d.fbar Λ)]
    [(push (prodPr c0 d) Λ).PreservesInjectiveObjects] {N₁ : EtSh Λ Y}
    (a : N₁ ⟶ ((c0.baseChange g).Rshriek Λ 1).obj E) {A' : EtSh Λ (c0.prod d).P}
    (D : ((c0.prod d).ext Λ).obj E ⟶ A')
    (h : (d.Rshriek Λ 1).map a ≫ (relLerayIso c0 d gZ hP E 1 hE 1).inv ≫
      ((push (c0.prod d).fbar Λ).rightDerived (1 + 1)).map D = 0) :
    ((push d.fbar Λ).rightDerived 1).map ((d.ext Λ).map a ≫ (keyIso c0 d gZ hP 1 E).inv) ≫
      (relRowIso (push (prodPr c0 d) Λ) (push d.fbar Λ) 1 (((c0.prod d).ext Λ).obj E)
        (isZero_rderPr c0 d gZ hP E 1 hE) 1).inv ≫
        ((push (prodPr c0 d) Λ ⋙ push d.fbar Λ).rightDerived (1 + 1)).map D = 0 := by
  rw [Functor.map_comp]
  exact rowZ_alg _ (((push d.fbar Λ).rightDerived 1).mapIso (keyIso c0 d gZ hP 1 E)) _
    ((rderPrIso c0 d (1 + 1)).app (((c0.prod d).ext Λ).obj E)) ((rderPrIso c0 d (1 + 1)).app A')
    (relLerayIso c0 d gZ hP E 1 hE 1) rfl _ _ ((rderPrIso c0 d (1 + 1)).hom.naturality D) h

end Row

end RamanujanPetersson.EtCupB

end

end


