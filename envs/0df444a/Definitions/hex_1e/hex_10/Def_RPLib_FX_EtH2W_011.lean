-- Prove2me | Definitions.hex_1e.hex_10.Def_RPLib_FX_EtH2W_011
-- name    : RPLib_FX_EtH2W_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:23:44.511253+00:00
-- url     : https://prove2.me/theorems/1e10e3eb-dbec-5ddc-97eb-df53710efaf5
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 011
-- statement:
--   File 011 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_1a.hex_f7.Def_RPLib_FX_EtH2W_028

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 011

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_DecInst`: S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Spread =====
section

/-!
# S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse

* `constantSheaf_additive'`, `IsLisse.biprod'`: lisse ⊞ lisse is lisse;
* `exists_local_lift`: near every point, `1 ∈ Λ_X` lifts along an epimorphism `g : P ⟶ Λ_X`;
* `exists_section`: such a local lift gives a section `Λ_V → P|_V` of `g|_V`;
* **`isLisse_of_ext`**: in a short exact `0 → G → P → Λ_X → 0` with `G` lisse, `P` is lisse
  (locally `P|_V ≅ G|_V ⊞ Λ_V ≅ (M ⊞ Λ)_V`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- **An extension of `Λ_X` by a lisse sheaf is lisse.** -/
theorem isLisse_of_ext {G P : EtSh Λ X} (hG : IsLisse Λ G) {f : G ⟶ P} {g : P ⟶ unitSh Λ X}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) : IsLisse Λ P := by
  intro x
  have hepi : Epi g := hS.epi_g
  obtain ⟨W, w, hw, s, hs⟩ := exists_local_lift g x
  obtain ⟨U, u, hu, M, hM, ⟨e⟩⟩ := hG x
  obtain ⟨V, v, hv, a, b, ha, hb⟩ := exists_common_refinement W U w u (hu.trans hw.symm)
  let aX : V ⟶ W := MorphismProperty.Over.homMk a ha.symm trivial
  obtain ⟨β, hβ⟩ := exists_section g V _ (lift_restrict g aX hs)
  have : PreservesFiniteColimits (pull V.hom Λ) := Functor.preservesFiniteColimits_of_preservesHomology _
  have hS' := hS.map_of_exact (pull V.hom Λ)
  let sp := ShortComplex.Splitting.ofExactOfSection _ hS'.exact β hβ hS'.mono_f
  have : Module.Finite Λ M := hM
  refine ⟨V, v, hv.trans hw, M ⊞ ModuleCat.of Λ Λ, ?_, ⟨sp.isoBinaryBiproduct ≪≫ biprod.mapIso
    ((pullCongr Λ hb).app G ≪≫ restrictLocalIso U M e b) (pullConst Λ V.hom (ModuleCat.of Λ Λ)) ≪≫
      ((constantSheaf V.left.smallEtaleTopology (ModuleCat.{u} Λ)).mapBiprod M (ModuleCat.of Λ Λ)).symm⟩⟩
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd M (ModuleCat.of Λ Λ)).toLinearEquiv.symm

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_DecInst =====
section

/-!
# S4-EtCompact (b2) C4b: a separating element for `PP A t` and an `II`-fixed generic germ

`Gal(η)` acts on `integralClosure A Ω_genS` through `conjHom` (`actB`); the action is continuous for the discrete
topology. For `m` in the generic stalk fixed by `II A t`, its stabilizer `H` is open and contains `II A t`, so
`DecSep.exists_sep` gives `x ∈ PP A t`, fixed by `H`, with `galB (conj σ) x ∉ PP A t` for `σ ∉ H`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Act

end Act

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **C4b**: a separating element of `PP A t` for the stabilizer of an `II`-fixed generic germ. -/
theorem exists_sep_PP {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ x : integralClosure A (genS A).Ω, x ∈ PP A t ∧
      (∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m = m → galB (conj A σ) x = x) ∧
      ∀ σ : Gal (GenBr.genPt A), galRep Λ F (GenBr.genPt A) σ m ≠ m → galB (conj A σ) x ∉ PP A t := by
  let _ : MulSemiringAction (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := actB A
  let _ : TopologicalSpace (integralClosure A (genS A).Ω) := ⊥
  have : DiscreteTopology (integralClosure A (genS A).Ω) := ⟨rfl⟩
  have e : ∀ (σ : Gal (GenBr.genPt A)) (b : integralClosure A (genS A).Ω), galB (conj A σ) b = σ • b :=
    fun σ b => Subtype.ext rfl
  have : SMulCommClass (Gal (GenBr.genPt A)) A (integralClosure A (genS A).Ω) :=
    ⟨fun σ a b => Subtype.ext (by
      change conj A σ (a • (b : (genS A).Ω)) = a • conj A σ (b : (genS A).Ω)
      exact map_smul _ _ _)⟩
  have : ContinuousSMul (Gal (GenBr.genPt A)) (integralClosure A (genS A).Ω) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun b => ?_
    let y := (sepE A).symm (b : (genS A).Ω)
    have hy : IsIntegral ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) y :=
      Algebra.IsIntegral.isIntegral y
    have : FiniteDimensional ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
        (IntermediateField.adjoin ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}) :=
      IntermediateField.adjoin.finiteDimensional hy
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin
      ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) {y}).fixingSubgroup) (fun σ hσ => ?_)
      (IntermediateField.fixingSubgroup_isOpen _)
    have h1 : σ y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
      (IntermediateField.mem_adjoin_simple_self _ y)
    refine MulAction.mem_stabilizer_iff.2 (Subtype.ext ?_)
    change sepE A (σ ((sepE A).symm (b : (genS A).Ω))) = (b : (genS A).Ω)
    rw [h1]
    exact (sepE A).apply_symm_apply _
  -- the stabilizer of `m`
  let H : Subgroup (Gal (GenBr.genPt A)) :=
    { carrier := {σ | galRep Λ F (GenBr.genPt A) σ m = m}
      mul_mem' := fun {σ ρ} hσ hρ => by
        change galRep Λ F (GenBr.genPt A) (σ * ρ) m = m
        rw [map_mul, Module.End.mul_apply]
        rw [show galRep Λ F (GenBr.genPt A) ρ m = m from hρ]
        exact hσ
      one_mem' := by
        change galRep Λ F (GenBr.genPt A) 1 m = m
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {σ} hσ => by
        change galRep Λ F (GenBr.genPt A) σ⁻¹ m = m
        have h2 : galRep Λ F (GenBr.genPt A) σ m = m := hσ
        conv_lhs => rw [← h2]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  obtain ⟨H0, hH0o, hH0⟩ := exists_open_fix Λ F (GenBr.genPt A) m
  have hHo : IsOpen (H : Set (Gal (GenBr.genPt A))) := Subgroup.isOpen_mono (fun σ hσ => hH0 σ hσ) hH0o
  have : (PP A t).IsPrime := (exists_PP A t).choose_spec.1
  have : (PP A t).IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) (PP A t) ?_
    rw [← PP_ker A t]
    exact RingHom.ker_isMaximal_of_surjective _ (chi_surjective k A t ht)
  have hD : ∀ g : Gal (GenBr.genPt A), g • PP A t = PP A t → g ∈ H := by
    intro g hg
    refine hm g ((mem_II A t g).2 fun b => ?_)
    rw [e]
    conv_lhs => rw [← hg]
    exact Ideal.smul_mem_pointwise_smul_iff
  obtain ⟨x, hxP, hxH, hxout⟩ := DecSep.exists_sep (A := A) (PP A t) H hHo hD
  refine ⟨x, hxP, fun σ hσ => (e σ x).trans (hxH ⟨σ, hσ⟩), fun σ hσ h => hxout σ (fun h' => hσ h') ?_⟩
  rw [← e]
  exact h

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **Galois equivariance of `chainIso`** for `σ`, `σ'` with the same transport to `Gal η`. -/
theorem chainIso_stalkAut (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ') :
    ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (chainIso j' i Λ G η).hom =
      (chainIso j' i Λ G η).hom ≫
        ((geomPtAt (i η)).stalkAut Λ (galSpec (i η) σ') (galSpec_comp (i η) σ')).app G := by
  have e1 := stalkAut_resTr j' η Λ ((push j' Λ).obj ((res i Λ).obj G)) σ
  have e2 := stalkAut_resTr i η Λ G σ'
  rw [h] at e1
  have e1' : ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).app
          ((res j' Λ).obj ((push j' Λ).obj ((res i Λ).obj G))) := by
    erw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  have hN := ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).naturality
    ((resAdj j' Λ).counit.app ((res i Λ).obj G))
  rw [chainIso_hom, reassoc_of% e1']
  erw [← reassoc_of% hN, e2]
  rfl

theorem chainIso_galRep (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ')
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η)) :
    (chainIso j' i Λ G η).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) σ m) =
      galRep Λ G (i η) σ' ((chainIso j' i Λ G η).hom.hom m) :=
  congrArg (fun f => ModuleCat.Hom.hom f m) (chainIso_stalkAut j' i Λ G η σ σ' h)

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Fixed lift.** An extension `0 → M → E → Λ → 0` of representations (open kernel on `E`) has an `I`-fixed lift
of `1` when `P ⊴ I` is pro-(unit in `Λ`) and `M^P = 0`. -/
theorem exists_fixed_lift_of_wild {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
    {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ} (h : IsRepExt ρ ρE i p) (hρE : IsOpen (ρE.ker : Set G)) (w : E)
    (hw : p w = 1) (I P : Subgroup G) (hPn : ∀ g ∈ I, ∀ π ∈ P, g⁻¹ * π * g ∈ P) (hP : ProUnit Λ P)
    (hM : ∀ m : M, (∀ π ∈ P, ρ π m = m) → m = 0) : ∃ w' : E, p w' = 1 ∧ ∀ g ∈ I, ρE g w' = w' := by
  have hcl : IsLocallyConstant (extCocycle h w) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (ρE.ker : Set G), hρE.preimage (continuous_const.mul continuous_id),
      by simp, fun y hy => h.inj ?_⟩
    have hy' : ρE (x⁻¹ * y) = 1 := hy
    have hxy : ρE y = ρE x := by
      rw [show y = x * (x⁻¹ * y) by group, map_mul, hy', mul_one]
    rw [i_extCocycle, i_extCocycle, hxy]
  obtain ⟨m, hm⟩ := cobdry_of_wild (isCocycle_extCocycle h w) hcl I P hPn hP hM
  have hpi : p (i m) = 0 := by
    have : i m ∈ LinearMap.ker p := h.exact ▸ LinearMap.mem_range_self i m
    exact this
  refine ⟨w - i m, by rw [map_sub, hw, hpi, sub_zero], fun g hg => ?_⟩
  have hi : ρE g (i m) = i (ρ g m) := (LinearMap.congr_fun (h.equiv_i g) m).symm
  have hw' : ρE g w = w + i (extCocycle h w g) := by rw [i_extCocycle]; abel
  rw [map_sub, hi, hw', hm g hg, map_sub]
  abel

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Leray =====
section

/-!
# S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), a variant of `LerayG.H_push_two_eq_zero'` that needs
`Ext²(B, N) = 0` for the one object `N` only (not for all objects):
* **`LerayG.H_push_two_eq_zero_of`**: `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and every `A`-section of `R¹R N`
  lifts to `R (I/N)`;
* `LerayG.H_push_two_eq_zero_of_epi`: the same when `R I ⟶ R (I/N)` is an epimorphism (`R¹R N = 0`).
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`):
* **`H_push_two_eq_zero_of_epi`**: `H²(X, g_* N) = 0` when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is epi.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **`Ext²(A, R N) = 0`** when `Ext²(B, N) = 0` and every `A`-section of `R¹R N` lifts to `R (I/N)`. -/
theorem H_push_two_eq_zero_of (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0)
    (hs : ∀ b : A ⟶ R1 R N, ∃ a : A ⟶ R.obj (Qt N), a ≫ cokernel.π (pushπ R N) = b)
    (e : Ext.{w} A (R.obj N) 2) : e = 0 := by
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_one_eq_zero adj eAB (Qt N) (H_Qt_one_eq_zero_of N h2) _) (show 0 + 1 = 1 from rfl)
  obtain ⟨a, ha⟩ := hs (Ext.homEquiv₀ y)
  have hy : y = (Ext.mk₀ a).comp (Ext.mk₀ (cokernel.π (pushπ R N))) (zero_add 0) := by
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
  have hc : (Ext.mk₀ (cokernel.π (pushπ R N))).comp (presB_shortExact R N).extClass (zero_add 1) = 0 :=
    (presB_shortExact R N).comp_extClass
  rw [hy, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero, Ext.zero_comp]

include adj eAB in
/-- `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and `R I ⟶ R (I/N)` is an epimorphism. -/
theorem H_push_two_eq_zero_of_epi (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) (hepi : Epi (pushπ R N))
    (e : Ext.{w} A (R.obj N) 2) : e = 0 :=
  H_push_two_eq_zero_of adj eAB N h2
    (fun _ => ⟨0, (isZero_cokernel_of_epi (pushπ R N)).eq_of_tgt _ _⟩) e

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtPBC_A_O2N1a =====
section

/-!
# S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`

For an etale `g : U ⟶ X` and `y : U` (generalizing `GalTr`, which treats open immersions):
* `eE g y`: the geometric points `ȳ ≫ g` and `(g y)‾` are isomorphic (`κ(y)/κ(g y)` is finite separable, so
  `κ(y)^sep` is a separable closure of `κ(g y)`); `sepE g y : κ(g y)^sep ≃ κ(y)^sep`;
* `galTrE g y : Gal y →* Gal (g y)` (conjugation by `sepE`, `galTrE_left`);
* `resTrIsoE g y Λ F : (g^* F)_ȳ ≅ F_(g y)‾`, natural (`resTrIsoE_natural`) and **Galois equivariant**
  (`galRep_resTrE`: `galRep (g^* F) y σ` corresponds to `galRep F (g y) (galTrE σ)`);
* `unitRes g Λ : Λ_U ⟶ g^* Λ_X` (the section `1` goes to the restriction of `1`), `resTrIsoE_unitRes`
  (`1 ↦ 1` on stalks), **`isIso_unitRes`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) (y : U)

variable [Etale g]

theorem galTrER_fix (σ : Gal y) (r : X.residueField (g y)) :
    galTrER g y σ (algebraMap _ (SeparableClosure (X.residueField (g y))) r) =
      algebraMap _ (SeparableClosure (X.residueField (g y))) r := by
  rw [galTrER_apply, sepE_algebraMap, AlgEquiv.commutes, ← sepE_algebraMap, RingEquiv.symm_apply_apply]

/-- **The Galois transport** `Gal(y) → Gal(g y)` along the etale map `g`. -/
def galTrE (σ : Gal y) : Gal (g y) :=
  AlgEquiv.ofRingEquiv (f := galTrER g y σ) (fun r => galTrER_fix g y σ r)

theorem galTrE_apply (σ : Gal y) (x : SeparableClosure (X.residueField (g y))) :
    galTrE g y σ x = (sepE g y).symm (σ (sepE g y x)) := rfl

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable {k} {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j]

/-- **`H^n_c(U, G) ≃ H^n(P¹, j_! G)`** for the compactification `P1.cptOf j`. -/
def P1.hcLshEquiv (G : EtSh Λ U) (n : ℕ) :
    (P1.cptOf j).Hc Λ Set.univ G n ≃+ H Λ ((lsh j Λ).obj G) n :=
  (closedH Λ (𝟙 (P1 k)) _ n).trans (Hiso Λ ((lsh j Λ).mapIso (cutUnivIso G)) n)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtH2W_Tr =====
section

/-!
# S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs

For an etale `V ⟶ X`, a point `v` of `V` with `Gal (V.hom v)` trivial and a lift `b` of the geometric point at
`V.hom v` sitting over `v`:
* **`germ_eq_resTrIsoE`**: the germ at `b` of `z ∈ F(V)` is `resTrIsoE` of the global germ of `resSec F V z` at `v`;
* **`germ_mem_range`**: hence the germ lies in the image of `φ_{V.hom v}` once the global germ lies in the image of
  `(V.hom^* φ)_v` (`resTrIsoE_natural_apply`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Germs over an etale chart**: the germ of `z ∈ F'(V)` at `b` lies in the image of `φ` once the global germ of
`resSec F' V z` at `v` lies in the image of `V.hom^* φ`. -/
theorem germ_mem_range {F F' : EtSh Λ X} (φ : F ⟶ F') (V : X.Etale) [Etale V.hom] (v : V.left)
    [Subsingleton (Gal (V.hom v))] (b : (geomPtAt (V.hom v)).point.fiber.obj V)
    (hb : Cech.fpt (V.hom v) b = v) (z : F'.obj.obj (op V))
    (h : ∃ y, (((geomPtAt v).stalkF Λ).map ((res V.hom Λ).map φ)).hom y =
      GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F') (EtFinite.resSec F' V z)) :
    ∃ y, (((geomPtAt (V.hom v)).stalkF Λ).map φ).hom y =
      ((geomPtAt (V.hom v)).point.toPresheafFiber V b F'.obj).hom z := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(GalTrE.resTrIsoE V.hom v Λ F).hom.hom y, ?_⟩
  rw [germ_eq_resTrIsoE F' V v b hb z, ← hy, GalTrE.resTrIsoE_natural_apply]

end RamanujanPetersson.EtH2W

end

end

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

/-- The four `Over`-squares compose: `Spec(EE) ≫ pt_A = pt_B ≫ g`. -/
theorem specMap_EE : Spec.map (CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω)) ≫
    (GenPt.genS A).pt = (GenPt.genS B).pt ≫ gM A B := by
  have h1 : Spec.map (CommRingCat.ofHom ((GenPt.sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) ≫
      (GenPt.genS A).pt = (geomPtAt (GenBr.genPt A)).pt := by
    rw [← GenPt.eS_inv_left]
    exact Over.w (GenPt.eS A).inv
  have h2 := specMap_sepCongr (gM_genPt hAB)
  have h3 : Spec.map (CommRingCat.ofHom (GalTrE.sepE (gM A B) (GenBr.genPt B) :
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (gM A B (GenBr.genPt B))) →+*
        SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) ≫
      (geomPtAt (gM A B (GenBr.genPt B))).pt = (geomPtAt (GenBr.genPt B)).pt ≫ gM A B := by
    rw [← GalTrE.eE_hom_left]
    exact Over.w (GalTrE.eE (gM A B) (GenBr.genPt B)).hom
  have hw : Spec.map (CommRingCat.ofHom ((GenPt.sepE B).symm : SeparableClosure (κ0 B) →+*
      SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) ≫
      (GenPt.genS B).pt = (geomPtAt (GenBr.genPt B)).pt := by
    rw [← GenPt.eS_inv_left]
    exact Over.w (GenPt.eS B).inv
  have hid : CommRingCat.ofHom ((GenPt.sepE B).symm : SeparableClosure (κ0 B) →+*
      SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) ≫
      CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B)) = 𝟙 _ := by
    ext x
    simp
  have h4 := inv_sq _ _ hid _ _ hw
  have h4' : Spec.map (CommRingCat.ofHom (GenPt.sepE B : SeparableClosure ((Spec (CommRingCat.of B)).residueField
        (GenBr.genPt B)) →+* SeparableClosure (κ0 B))) ≫ ((geomPtAt (GenBr.genPt B)).pt ≫ gM A B) =
      (GenPt.genS B).pt ≫ gM A B :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ gM A B) h4)
  rw [ofHom_EE]
  exact four _ _ _ _ _ _ _ _ _ h1 h2 h3 h4'

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_IFix =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood

`T` an integrally closed domain over `A`, `R'` standard étale over `A`, `O` a local domain with `A`-algebra maps
`α : T → O` (injective) and `β : R' → O`. If `τ : T ≃ₐ[A] T` moves every element into `α⁻¹(𝔪_O)` (an inertia
element at that prime), then `τ ⊗ 1` preserves the kernel of `α ⊗ β : T ⊗[A] R' → O` (unibranch property:
both kernels are primes over `(0)` below `α⁻¹ ⊗ β⁻¹ (𝔪_O)`). Consequence `fix_of_eq`: if `α x = β r` then
`τ x = x`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtH2W.IFix

open RamanujanPetersson.EtSheaves

variable {A T R' O : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra A T]
  [CommRing R'] [Algebra A R'] [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra A O]

/-- If `α x = β r` for an inertia automorphism `τ`, then `τ x = x`. -/
theorem fix_of_eq (P0 : StandardEtalePresentation A R') (α : T →ₐ[A] O) (hα : Function.Injective α)
    (β : R' →ₐ[A] O) (τ : T ≃ₐ[A] T) (hτ : ∀ x, α (τ x - x) ∈ IsLocalRing.maximalIdeal O)
    (x : T) (r : R') (hxr : α x = β r) : τ x = x := by
  have hs : mu α β (x ⊗ₜ[A] (1 : R') - (1 : T) ⊗ₜ[A] r) = 0 := by
    simp [mu, hxr]
  have h := mu_tauT_eq_zero P0 α hα β τ hτ _ hs
  rw [map_sub, InertiaFix.tauT_tmul, InertiaFix.tauT_tmul, map_one] at h
  apply hα
  have h' : α (τ x) - β r = 0 := by simpa [mu] using h
  rw [sub_eq_zero] at h'
  rw [h', hxr]

end RamanujanPetersson.EtH2W.IFix

end

end

-- ===== S4.Def_RP_EtH2W_IFld =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)

`B` an `A`-algebra with `A → B → Ω` (`Ω` a field algebraic over `A`), `PB` a prime of `integralClosure B Ω` and
`Q := PB ∩ integralClosure A Ω`. Assume `B_f` is standard étale over `A` for some `f ∉ PB` and that every element of
`integralClosure A Ω` is congruent modulo `PB` to an element of `A` (residue field of the base point algebraically
closed). Then every `A`-automorphism `ρ` of `Ω` stabilizing `Q` fixes `B` pointwise (`fix_of_stab`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2W.IFld

open RamanujanPetersson.EtCompact.SpecLift

variable {A B Ω : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [Field Ω] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]

/-- HEADLINE: an `A`-automorphism of `Ω` stabilizing `Q = PB ∩ integralClosure A Ω` fixes `B` pointwise. -/
theorem fix_of_stab [Algebra.IsAlgebraic A Ω] (hA : ∀ a : A, algebraMap A Ω a = 0 → a = 0)
    (PB : Ideal (integralClosure B Ω)) [PB.IsPrime]
    (hstd : ∃ f : B, algebraMap B (integralClosure B Ω) f ∉ PB ∧
      Algebra.IsStandardEtale A (Localization.Away f))
    (hres : ∀ x : integralClosure A Ω, ∃ a : A, eT x - algebraMap A (integralClosure B Ω) a ∈ PB)
    (ρ : Ω ≃ₐ[A] Ω) (hρ : ∀ x : integralClosure A Ω, eT (galB ρ x) ∈ PB ↔ eT x ∈ PB) (b : B) :
    ρ (algebraMap B Ω b) = algebraMap B Ω b := by
  obtain ⟨f, hf, hstd⟩ := hstd
  let P0 : StandardEtalePresentation A (Localization.Away f) := hstd.nonempty_standardEtalePresentation.some
  have : IsFractionRing (integralClosure A Ω) Ω := integralClosure.isFractionRing_of_algebraic hA
  have : IsIntegrallyClosed (integralClosure A Ω) :=
    (IsIntegrallyClosed.integralClosure_eq_bot_iff Ω).mp integralClosure_idem
  let O := Localization.AtPrime PB
  have hloc : IsLocalRing O := inferInstance
  let ι : integralClosure B Ω →ₐ[A] O := IsScalarTower.toAlgHom A (integralClosure B Ω) O
  have hι : Function.Injective ι :=
    IsLocalization.injective (M := PB.primeCompl) O (Ideal.primeCompl_le_nonZeroDivisors PB)
  let α : integralClosure A Ω →ₐ[A] O := ι.comp eT
  have heT : Function.Injective (eT (A := A) (B := B) (Ω := Ω)) := fun x y h => by
    apply Subtype.ext
    have h' := congrArg (fun z : integralClosure B Ω => (z : Ω)) h
    simpa only [eT_coe] using h'
  have hα : Function.Injective α := hι.comp heT
  have hfu : IsUnit (algebraMap B O f) := by
    rw [IsScalarTower.algebraMap_apply B (integralClosure B Ω) O]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff O PB _).mpr hf
  let β0 : Localization.Away f →+* O := IsLocalization.Away.lift f hfu
  let β : Localization.Away f →ₐ[A] O :=
    { β0 with
      commutes' := fun a => by
        show β0 (algebraMap A (Localization.Away f) a) = algebraMap A O a
        rw [IsScalarTower.algebraMap_apply A B (Localization.Away f), IsLocalization.Away.lift_eq,
          ← IsScalarTower.algebraMap_apply] }
  have hβ : ∀ c : B, β (algebraMap B (Localization.Away f) c) = ι (algebraMap B (integralClosure B Ω) c) := by
    intro c
    show β0 _ = _
    rw [IsLocalization.Away.lift_eq]
    exact IsScalarTower.algebraMap_apply B (integralClosure B Ω) O c
  have hτ : ∀ x, α (galE ρ x - x) ∈ IsLocalRing.maximalIdeal O := by
    intro x
    show ι (eT (galE ρ x - x)) ∈ IsLocalRing.maximalIdeal O
    rw [show ι (eT (galE ρ x - x)) = algebraMap (integralClosure B Ω) O (eT (galE ρ x - x)) from rfl,
      IsLocalization.AtPrime.to_map_mem_maximal_iff O PB]
    obtain ⟨a, ha⟩ := hres x
    have h1 : eT (galB ρ (x - algebraMap A (integralClosure A Ω) a)) ∈ PB := by
      rw [hρ, map_sub, AlgHom.commutes]
      exact ha
    rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes] at h1
    have h2 : eT (galE ρ x - x) = (eT (galB ρ x) - algebraMap A (integralClosure B Ω) a) -
        (eT x - algebraMap A (integralClosure B Ω) a) := by
      rw [map_sub, show eT (galE ρ x) = eT (galB ρ x) from rfl]
      abel
    rw [h2]
    exact PB.sub_mem h1 ha
  obtain ⟨y, hy0, hyi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) (algebraMap B Ω b)).exists_integral_multiple
  let x : integralClosure A Ω := ⟨y • algebraMap B Ω b, hyi⟩
  have hxr : α x = β (algebraMap B (Localization.Away f) (algebraMap A B y * b)) := by
    rw [hβ]
    show ι (eT x) = _
    congr 1
    apply Subtype.ext
    show y • algebraMap B Ω b = ((algebraMap B (integralClosure B Ω) (algebraMap A B y * b) : _) : Ω)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A B Ω, ← map_mul]
    rfl
  have hfix := IFix.fix_of_eq P0 α hα β (galE ρ) hτ x _ hxr
  have h3 : ρ (y • algebraMap B Ω b) = y • algebraMap B Ω b := congrArg Subtype.val hfix
  rw [map_smul, Algebra.smul_def, Algebra.smul_def] at h3
  have hy : algebraMap A Ω y ≠ 0 := fun h => hy0 (hA y h)
  exact mul_left_cancel₀ hy h3

end RamanujanPetersson.EtH2W.IFld

end

end


