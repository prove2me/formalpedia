-- Prove2me | Definitions.hex_26.hex_aa.Def_RPLib_FX_EtH2W_003
-- name    : RPLib_FX_EtH2W_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:32:12.648884+00:00
-- url     : https://prove2.me/theorems/26aac664-80eb-546d-8e25-a33e53597a3e
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 003
-- statement:
--   File 003 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
--   * `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
--   * `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtPBC_A_T3dB`: S4-EtPBC-A, R4-T3d (part B): closed points, sections by values, and the restriction mono `m`
--   * `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_EtPBC_A_O2Km3`: S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains
--   * `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_f8.hex_07.Def_RPLib_FX_EtArtinVan_013
import Definitions.hex_c5.hex_39.Def_RPLib_FX_EtArtinVan_015

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 003

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_EtCompact_SpInj`: S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective
* `S4.Def_RP_EtCompact_DecSep`: S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_GGerm`: S4-EtCompact, (c) T1 SpOne part 1: germs of global sections
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtCompact_PushStk`: S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
* `S4.Def_RP_EtCompact_ParPush`: S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtPBC_A_T3dB`: S4-EtPBC-A, R4-T3d (part B): closed points, sections by values, and the restriction mono `m`
* `S4.Def_RP_EtPBC_A_O2E1`: S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain
* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_EtPBC_A_O2Km3`: S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains
* `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_IFld`: S4-EtH2-W (b) INERT-ET, part 2: the decomposition group of `Q` fixes an étale chart (field level)
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

variable (x0 G)

theorem galRep_mul_apply (σ τ : Gal x0) (v : stalk Λ G x0) :
    galRep Λ G x0 (σ * τ) v = galRep Λ G x0 σ (galRep Λ G x0 τ v) := by
  rw [map_mul]
  rfl

open Classical in
/-- The equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero off the orbit). -/
def orbFun (b : (geomPtAt x0).point.fiber.obj V) (m : stalk Λ G x0) :
    (geomPtAt x0).point.fiber.obj V → stalk Λ G x0 := fun a =>
  if h : ∃ σ : Gal x0, (galAct x0 σ).app V b = a then galRep Λ G x0 (Classical.choose h) m else 0

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_ResPt =====
section

/-!
# S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`

`X = Spec R`, `t : X`, `Ω_t = κ(t)^sep` (the field of `geomPtAt t`).
* `chi t : R ⟶ Ω_t`, the ring map of `geomPtAt t`; `chi_eq`: it is `R → κ(t) → Ω_t`.
* For `A` of finite type over `k = k̄` and `t` closed: `base_bijective` (`k → κ(t)` is bijective),
  `isAlgClosed_residue`, **`isAlgClosed_Om`** (`Ω_t` is algebraically closed) and **`chi_surjective`**.
* Fibre points of `geomPtAt t` over an etale `V` with `e : V ⟶ Spec B`: `psi t e a : B ⟶ Ω_t`,
  `psi_comp` (on the structure map it is `chi t`), `psiAlg` (an `R`-algebra map for the structure `chi t`),
  `fiber_ext_psi` (`e` mono: fibre points are determined by `psi`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

/-- `F → F^sep` is onto for an algebraically closed `F`. -/
theorem sepClosure_surjective (F : Type u) [Field F] [IsAlgClosed F] :
    Function.Surjective (algebraMap F (SeparableClosure F)) :=
  IsSepClosed.algebraMap_surjective (k := F) (K := SeparableClosure F)

section Gen

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- The field `Ω_t = κ(t)^sep` of `geomPtAt t`. -/
abbrev Om : Type u := SeparableClosure ((Spec (CommRingCat.of R)).residueField t)

/-- The residue map `R → κ(t)`. -/
def rho : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).residueField t :=
  Spec.preimage ((Spec (CommRingCat.of R)).fromSpecResidueField t)

/-- The ring map `R → Ω_t` of the geometric point `geomPtAt t`. -/
def chi : CommRingCat.of R ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (geomPtAt t).pt

theorem pt_eq : (geomPtAt t).pt = Spec.map (CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ (Spec (CommRingCat.of R)).fromSpecResidueField t :=
  rfl

variable {V : (Spec (CommRingCat.of R)).Etale} {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- The ring map `B → Ω_t` of `Spec Ω_t → V → Spec B` at a fibre point `a`. -/
def psi (a : (geomPtAt t).point.fiber.obj V) : B ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (((geomPtAt t).liftOf a).left ≫ e)

end Gen

section Closed

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

omit [IsAlgClosed k] in
theorem lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)

include k ht in
/-- `k → κ(t)` is bijective at a closed point. -/
theorem base_bijective : Function.Bijective (CommRingCat.ofHom (algebraMap k A) ≫ rho t).hom := by
  have := lft k A
  have h : CommRingCat.ofHom (algebraMap k A) ≫ rho t =
      (residueFieldIsoBase (Spec.map (CommRingCat.ofHom (algebraMap k A))) t ht).inv := by
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp]
    simp only [rho, Spec.map_preimage]
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

end Closed

end RamanujanPetersson.EtCompact.ResPt

end

end

-- ===== S4.Def_RP_EtCompact_StdNbd =====
section

/-!
# S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points

`X = Spec R`, `t : X`. Every point `a` of the fibre of `geomPtAt t` over an etale `W → X` comes from a standard etale
neighbourhood (`exists_std`): there are `P : StandardEtalePair R`, `g : Spec P.Ring ⟶ W` over `X` and a fibre point
`a'` over `Spec P.Ring` with `g a' = a`.

Proof (as in `EtSheaves.ChartSch.hChart`): an affine open `Spec S ⊆ W` around the image of `a` (`S` etale over `R`),
`Algebra.IsEtaleAt.exists_isStandardEtale` at that prime gives `f₀` with `S_{f₀}` standard etale, and `a` lifts
through the open immersions `Spec S_{f₀} ⊆ Spec S ⊆ W`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.StdNbd

open RamanujanPetersson.EtSheaves

variable (R : Type u) [CommRing R]

/-- `Spec B → Spec R` as an object of the small etale site of `Spec R`. -/
def specE (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] : (Spec (CommRingCat.of R)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance))

variable {R}

/-- **Standard etale neighbourhoods**: every fibre point of `geomPtAt t` over an etale `W` comes from the spectrum
of a standard etale `R`-algebra mapping to `W`. -/
theorem exists_std (t : Spec (CommRingCat.of R)) (W : (Spec (CommRingCat.of R)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (P : StandardEtalePair R) (g : specE R P.Ring ⟶ W) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)),
      (geomPtAt t).point.fiber.map g a' = a := by
  have : Etale W.hom := W.prop
  obtain ⟨p0⟩ : Nonempty (Spec (CommRingCat.of (geomPtAt t).Ω)) := ⟨default⟩
  have hsub : ∀ p : Spec (CommRingCat.of (geomPtAt t).Ω), p = p0 := fun p =>
    Subsingleton.elim (α := PrimeSpectrum (geomPtAt t).Ω) _ _
  obtain ⟨S, j, _, ⟨y, hy⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := W.left)
    (x := ((geomPtAt t).liftOf a).left p0) (U := ⊤) (by simp)
  have hR : Set.range ((geomPtAt t).liftOf a).left ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y, by rw [hsub p]; exact hy⟩
  have hlf := IsOpenImmersion.lift_fac j ((geomPtAt t).liftOf a).left hR
  have hl : IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR p0 = y := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hlf]
    exact hy.symm
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ W.hom)
  let _ : Algebra R S := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale R S :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hyP : y.asIdeal.IsPrime := y.isPrime
  have : Algebra.IsEtaleAt R y.asIdeal := Algebra.FormallyEtale.comp R S (Localization.AtPrime y.asIdeal)
  obtain ⟨f₀, hf₀, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) y.asIdeal
  let Pr := hstd.nonempty_standardEtalePresentation.some
  let e : Localization.Away f₀ ≃ₐ[R] Pr.Ring := Pr.equivRing
  have hdisj : Disjoint (Submonoid.powers f₀ : Set S) y.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf₀
  have hprime : (y.asIdeal.map (algebraMap S (Localization.Away f₀))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) _ y.asIdeal hyP hdisj
  have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) (Localization.Away f₀) hyP hdisj
  rw [Ideal.under] at h1
  have hR2 : Set.range (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀)))) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨y.asIdeal.map (algebraMap S (Localization.Away f₀)), hprime⟩, ?_⟩
    rw [hsub p, hl]
    exact PrimeSpectrum.ext h1
  have hlf2 := IsOpenImmersion.lift_fac (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
    (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2
  have hring : CommRingCat.ofHom (algebraMap R Pr.Ring) = ψ ≫
      CommRingCat.ofHom (algebraMap S (Localization.Away f₀)) ≫ CommRingCat.ofHom e.toAlgHom.toRingHom := by
    ext r
    show algebraMap R Pr.Ring r = e (algebraMap S (Localization.Away f₀) (ψ r))
    rw [← e.commutes r, IsScalarTower.algebraMap_apply R S (Localization.Away f₀)]
    rfl
  have hcancel : Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp]
    have h2 : CommRingCat.ofHom e.toAlgHom.toRingHom ≫ CommRingCat.ofHom e.symm.toAlgHom.toRingHom = 𝟙 _ := by
      ext x
      exact e.symm_apply_apply x
    rw [h2, Spec.map_id]
  have hh : (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) := by
    rw [hring, Spec.map_comp, Spec.map_comp, hψ]
    simp only [Category.assoc]
  have hfin : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) =
      ((geomPtAt t).liftOf a).left := by
    rw [Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _), hcancel, Category.id_comp,
      ← Category.assoc, hlf2, hlf]
  have hw : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) = (geomPtAt t).pt := by
    rw [← hh, ← Category.assoc, hfin]
    exact Over.w ((geomPtAt t).liftOf a)
  refine ⟨Pr.P, MorphismProperty.Over.homMk _ hh trivial,
    (Over.homMk _ hw : CategoryTheory.Over.mk (geomPtAt t).pt ⟶
      (Scheme.Etale.forget _).obj (specE R Pr.Ring)), ?_⟩
  exact fiber_ext _ hfin

end RamanujanPetersson.EtCompact.StdNbd

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- Roots congruent modulo a prime, with derivative outside the prime, coincide. -/
theorem root_eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] (𝔓 : Ideal R) [𝔓.IsPrime]
    (f : R[X]) {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0) (hab : b - a ∈ 𝔓)
    (hd : f.derivative.eval a ∉ 𝔓) : a = b := by
  obtain ⟨k, hk⟩ := binomExpansion f a (b - a)
  have e : a + (b - a) = b := by ring
  rw [e] at hk
  have h : (b - a) * (f.derivative.eval a + k * (b - a)) = 0 := by
    linear_combination -hk + hb - ha
  rcases mul_eq_zero.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exfalso
    apply hd
    have h2 : f.derivative.eval a = -(k * (b - a)) := eq_neg_of_add_eq_zero_left h
    rw [h2]
    exact 𝔓.neg_mem_iff.mpr (𝔓.mul_mem_left k hab)

/-- A simple root over a separably closed field lies in that field. -/
theorem mem_range_of_simple_root {F E : Type*} [Field F] [IsSepClosed F] [Field E] [Algebra F E]
    {g : F[X]} {r : E} (hr : aeval r g = 0) (hr' : aeval r (derivative g) ≠ 0) :
    r ∈ (algebraMap F E).range := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hr' (by simp)
  have hint : IsIntegral F r := (IsAlgebraic.isIntegral ⟨g, hg0, hr⟩)
  have hirr := minpoly.irreducible hint
  have hdvd : minpoly F r ∣ g := minpoly.dvd F r hr
  have hsep : (minpoly F r).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hirr]
    intro h0
    obtain ⟨h, hh⟩ := hdvd
    apply hr'
    rw [hh, derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  exact minpoly.mem_range_of_degree_eq_one F r
    (IsSepClosed.degree_eq_one_of_irreducible F hirr hsep)

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- A root of a monic polynomial is integral. -/
theorem isIntegral_of_root {S : Type*} [CommRing S] [Algebra A S] {f : A[X]} (hf : f.Monic) {x : S}
    (hx : aeval x f = 0) : IsIntegral A x :=
  ⟨f, hf, by rw [← aeval_def]; exact hx⟩

theorem mem_ic {S : Type*} [CommRing S] [Algebra A S] {x : S} (h : IsIntegral A x) :
    x ∈ integralClosure A S := h

theorem ic_isIntegral {S : Type*} [CommRing S] [Algebra A S] (b : integralClosure A S) :
    IsIntegral A (b : S) := b.2

theorem coe_aeval {S : Type*} [CommRing S] [Algebra A S] (B : Subalgebra A S) (y : B) (q : A[X]) :
    ((aeval y q : B) : S) = aeval (y : S) q :=
  (aeval_algHom_apply B.val y q).symm

theorem nontriv {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] : Nontrivial (R ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)

/-- The action of an `A`-automorphism of `Ω` on the integral closure. -/
def galB (σ : Ω ≃ₐ[A] Ω) : integralClosure A Ω →ₐ[A] integralClosure A Ω :=
  ((σ : Ω →ₐ[A] Ω).comp (integralClosure A Ω).val).codRestrict (integralClosure A Ω)
    (fun b => mem_ic ((ic_isIntegral b).map (σ : Ω →ₐ[A] Ω)))

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- A unit modulo `𝔓` is nonzero in `Ω`. -/
theorem ne_zero_of_isUnit_mk {x : integralClosure A Ω} (hx : IsUnit (Ideal.Quotient.mk 𝔓 x)) :
    (x : Ω) ≠ 0 := by
  haveI := nontriv 𝔓
  intro h
  have hx0 : x = 0 := Subtype.ext h
  rw [hx0, map_zero] at hx
  exact not_isUnit_zero hx

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `B ⧸ 𝔓` is integral over `A`. -/
theorem quot_isIntegral (x : integralClosure A Ω ⧸ 𝔓) : IsIntegral A x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := (integralClosure.isIntegral b).map (Ideal.Quotient.mkₐ A 𝔓)
  rwa [Ideal.Quotient.mkₐ_eq_mk] at h

omit [𝔓.IsPrime] in
/-- The kernel of `A → B ⧸ 𝔓` is `𝔓 ∩ A`. -/
theorem ker_quot : RingHom.ker (algebraMap A (integralClosure A Ω ⧸ 𝔓)) =
    𝔓.comap (algebraMap A (integralClosure A Ω)) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable {κ : Type u} [Field κ] [Algebra A κ]

omit [𝔓.IsPrime] in
/-- Every element of `B` is congruent modulo `𝔓` to an element of `A`. -/
theorem exists_sub_mem (hs : Function.Surjective (algebraMap A (integralClosure A Ω ⧸ 𝔓)))
    (b : integralClosure A Ω) : ∃ a : A, b - algebraMap A (integralClosure A Ω) a ∈ 𝔓 := by
  obtain ⟨a, ha⟩ := hs (Ideal.Quotient.mk 𝔓 b)
  have h2 : Ideal.Quotient.mk 𝔓 b = Ideal.Quotient.mk 𝔓 (algebraMap A (integralClosure A Ω) a) :=
    ha.symm
  exact ⟨a, Ideal.Quotient.eq.mp h2⟩

variable (P : StandardEtalePair A)

/-- Lying over for `A ⊆ Ω`. -/
theorem exists_prime_over (hinj : Function.Injective (algebraMap A Ω)) (m : Ideal A) [m.IsPrime] :
    ∃ 𝔔 : Ideal (integralClosure A Ω), 𝔔.IsPrime ∧
      𝔔.comap (algebraMap A (integralClosure A Ω)) = m := by
  haveI : Algebra.IsIntegral A (integralClosure A Ω) := ⟨fun x => integralClosure.isIntegral x⟩
  refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m ?_
  intro a ha
  have h0 : algebraMap A Ω a = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
  rw [hinj (h0.trans (map_zero _).symm)]
  exact m.zero_mem

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- A standard etale algebra is presented by its own pair. -/
def selfPres {A : Type u} [CommRing A] (P : StandardEtalePair A) :
    StandardEtalePresentation A P.Ring :=
  ⟨P, P.X, P.hasMap_X, by
    rw [StandardEtalePair.lift_X_left]
    exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- The ring map of a morphism of standard charts is an `R`-algebra map. -/
theorem chart_comm {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    CommRingCat.ofHom (algebraMap R P.Ring) ≫
      Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)) =
      CommRingCat.ofHom (algebraMap R P₄.Ring) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap R P.Ring))) (Spec.map_preimage _)).trans ?_
  exact MorphismProperty.Over.w k

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
variable (s : GeomPt (Spec (CommRingCat.of R))) [Algebra R s.Ω] (𝔓 : Ideal (integralClosure R s.Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R s.Ω)))
  (hs : s.pt = Spec.map (CommRingCat.ofHom (algebraMap R s.Ω)))

include hs in
/-- `Spec σ` lies over `Spec R`. -/
theorem tau_w (σ : s.Ω ≃ₐ[R] s.Ω) : Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ s.pt = s.pt := by
  refine (congrArg (Spec.map (CommRingCat.ofHom (σ : s.Ω →+* s.Ω)) ≫ ·) hs).trans ?_
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ hs.symm)
  refine congrArg Spec.map ?_
  ext r
  exact σ.commutes r

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- The generic geometric point `x̄0 ≫ gen A` of `Spec A`. -/
abbrev genS : GeomPt (Spec (CommRingCat.of A)) := (geomPtAt (x0 A)).map (gen A)

instance algS : Algebra A (genS A).Ω := (GenFrac.algΩ A : Algebra A (SeparableClosure (κ0 A)))

/-- The identification `η̄ ≅ genS A` of `GPtIso` (inverse direction). -/
def etaS : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point :=
  (ptIso (overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A))).inv

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- The isomorphism of geometric points behind `etaS`. -/
abbrev eS : CategoryTheory.Over.mk (genS A).pt ≅ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A)

/-- `σ` as an endomorphism of `Over.mk η̄.pt`. -/
abbrev galH (σ : Gal (GenBr.genPt A)) :
    CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt ⟶ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  Over.homMk (galSpec (GenBr.genPt A) σ) (galSpec_comp (GenBr.genPt A) σ)

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInj =====
section

/-!
# S4-EtCompact (b2) C3: the specialization map `(j_* G)_t̄ → (j_* G)_η̄` is injective

`j : U ⟶ Spec A` an open immersion (`U` nonempty), `G` a locally constant sheaf on `U`.

* `openPtIso j u0 : (geomPtAt (j u0)).point ≅ comapPt j (geomPtAt u0)` (residue fields agree along `j`).
* **`push_eq_zero`**: a section of `j_* G` over `W` whose germs at all lifts of `geomPtAt (j u0)` vanish is zero
  (`u0` generic in `U`): through `pushFib` these are germs of `G` at lifts of `geomPtAt u0`, then
  `GenUniq.eq_zero_of_germ`.
* `exists_gen_open`: the generic point of `Spec A` is `j u0` for a generic point `u0` of `U`.
* `exists_chart_lift` (chart with one generic prime + lifted fibre point), `spEta_nat` (naturality of `spEta` on
  fibre points), `germ_spEta_restr`, `restr_zero_of_uniq`, `exists_restr_zero`.
* **`spEta_injective`**: a germ `y` at `(W, a)` with zero specialized germ: shrink `W` to a chart with one generic
  point (`Chart.exists_chart`); all lifts of `η̄` through it are one `Gal(η)`-orbit (`exists_galAct_eq_of_pt`), so all
  generic germs vanish (`Trans.galRep_germ`), so `y = 0` there (`push_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GPtIso

section Push

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U)

omit [IsOpenImmersion j] in

theorem pt_map_open : ((geomPtAt u0).map j).pt =
    Spec.map (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
      X.fromSpecResidueField (j u0) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))) ≫
    U.fromSpecResidueField u0) ≫ j = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u0)
        (SeparableClosure (U.residueField u0)))) ≫ ·)
      (j.SpecMap_residueFieldMap_fromSpecResidueField u0).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ X.fromSpecResidueField (j u0)) (Spec.map_comp _ _).symm)))

theorem sep_open : @Algebra.IsSeparable (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) _ _
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (j u0)) (SeparableClosure (U.residueField u0)) :=
    (j.residueFieldMap u0 ≫
      CommRingCat.ofHom (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := U.residueField u0) (B₁ := SeparableClosure (U.residueField u0))
    (asIso (j.residueFieldMap u0)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (j.residueFieldMap u0).hom ((asIso (j.residueFieldMap u0)).inv.hom r) = r :=
    congrArg (fun f => f.hom r) (asIso (j.residueFieldMap u0)).inv_hom_id
  exact congrArg (algebraMap (U.residueField u0) (SeparableClosure (U.residueField u0))) e

end Push

section Orbit

variable (A : Type) [CommRing A] [IsDomain A]

/-- On a chart with one generic prime, one vanishing generic germ forces all generic germs to vanish
(the lifts of `η̄` form one `Gal(η)`-orbit). -/
theorem germs_zero_of_uniq {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A))) {B : Type} [CommRing B]
    [Algebra A B] [Algebra.Etale A B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
      P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂)
    (b₀ : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) (z : F.obj.obj (op (LT.specEt A B)))
    (hz : ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b₀ F.obj).hom z = 0)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj (LT.specEt A B)) :
    ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber _ b F.obj).hom z = 0 := by
  have e2 := Cech.fib_over (GenBr.genPt A) b
  have e3 := Cech.fib_over (GenBr.genPt A) b₀
  have hpt : Cech.fpt (GenBr.genPt A) b₀ = Cech.fpt (GenBr.genPt A) b :=
    huniq _ _ (congrArg PrimeSpectrum.asIdeal e3) (congrArg PrimeSpectrum.asIdeal e2)
  obtain ⟨τ, hτ⟩ := Cech.exists_galAct_eq_of_pt (GenBr.genPt A) _ _ hpt
  subst hτ
  exact (Trans.galRep_germ (GenBr.genPt A) Λ F τ _ _ _).symm.trans
    ((congrArg (galRep Λ F (GenBr.genPt A) τ) hz).trans (galRep Λ F (GenBr.genPt A) τ).map_zero)

end Orbit

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- The generic point of `Spec A` is `j u0` for a generic point `u0` of `U`. -/
theorem exists_gen_open [Nonempty U] :
    ∃ u0 : U, j u0 = GenBr.genPt A ∧ ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O := by
  obtain ⟨u0, hu0⟩ := EssSurj.genPt_mem A (Set.range j) j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ⟨u0, hu0, fun O hO hne => ?_⟩
  obtain ⟨v, hv, hjv⟩ := EssSurj.genPt_mem A (j '' O) (j.isOpenEmbedding.isOpenMap O hO) (hne.image _)
  exact (j.isOpenEmbedding.injective (hjv.trans hu0.symm)) ▸ hv

/-- Shrink an etale neighbourhood of `t̄` to a chart with one generic prime, lifting the fibre point. -/
theorem exists_chart_lift (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (Fm : LT.specEt A B ⟶ W)
      (a' : (geomPtAt t).point.fiber.obj (LT.specEt A B)), (geomPtAt t).point.fiber.map Fm a' = a ∧
      ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap A B) = ⊥ →
        P₂.asIdeal.comap (algebraMap A B) = ⊥ → P₁ = P₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt t a)
  obtain ⟨a', ha', -⟩ := Cech.exists_lift_fib Fm t a P₀ hP₀
  exact ⟨B, inferInstance, inferInstance, inferInstance, Fm, a', ha', huniq⟩

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_DecSep =====
section

/-!
# S4-EtCompact (b2) C4a: a separating element for an open subgroup containing a decomposition group

`G` profinite acting continuously on a discrete `A`-algebra `B`, `P` a maximal ideal of `B`, `H ≤ G` open and
containing the stabilizer of `P`. Then some `x ∈ P` is fixed by `H` with `g • x ∉ P` for every `g ∉ H`
(prime avoidance in `B^H` against the finitely many primes `(g⁻¹ • P) ∩ B^H`, `g ∉ H`; they differ from
`P ∩ B^H` by transitivity of `H` on the primes over `P ∩ B^H`).
-/

set_option autoImplicit false

open Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.DecSep

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {G : Type*} [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]

omit [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] in
theorem fix_mem (H : Subgroup G) [SMulCommClass H A B] (x : FixedPoints.subalgebra A B H) (h : H) :
    (h : G) • (x : B) = x :=
  x.2 h

omit [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B] in
theorem under_smul_mul (P : Ideal B) (H : Subgroup G) [SMulCommClass H A B] (g : G) (h : H) :
    ((g * h)⁻¹ • P).under (FixedPoints.subalgebra A B H) = (g⁻¹ • P).under (FixedPoints.subalgebra A B H) := by
  ext x
  change (x : B) ∈ (g * h)⁻¹ • P ↔ (x : B) ∈ g⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, inv_inv,
    mul_smul, fix_mem H x h]

end RamanujanPetersson.EtCompact.DecSep

end


end

-- ===== S4.Def_RP_EtCompact_SepNbd =====
section

/-!
# S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element

`A` an integrally closed domain, `K` its fraction field, `Ω ⊇ K` separably closed and separable over `K`,
`B = integralClosure A Ω`, `P` a prime of `B`, `x ∈ P` such that every conjugate `y ≠ x` of `x` lies outside `P`.

* `SepNbd.deriv_notMem`: `f'(x) ∉ P` for `f = minpoly A x` (`f' (x) = ∏ (x - y)` over the other roots).
* `SepNbd.sepPair x`: the standard etale pair `(f, f')`.
* `GenPt.sepPt`: the fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`; `gl_sepPt_X`: its
  generic lift sends `X ↦ x`; `fix_of_genL`: an automorphism fixing the generic lift fixes `x`.
* `GenPt.conj_surj`: every `κ0 A`-automorphism of `Ω_genS` is a `conj σ`.
* **`GenPt.exists_sepNbd`** (C4c): for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
  `(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point `b` has `Stab(b) ⊆ Stab(m)`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SepNbd

open RamanujanPetersson.EtCompact.SpecLift

section Alg

variable {A K Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- A product of elements of `B` outside a prime `P` is outside `P`. -/
theorem exists_prod_notMem (P : Ideal (integralClosure A Ω)) [P.IsPrime] (s : Multiset Ω)
    (hs : ∀ y ∈ s, ∃ b : integralClosure A Ω, (b : Ω) = y ∧ b ∉ P) :
    ∃ b : integralClosure A Ω, (b : Ω) = s.prod ∧ b ∉ P := by
  revert hs
  refine Multiset.induction_on s (fun _ => ⟨1, by simp, fun h => ?_⟩) (fun a s ih hs => ?_)
  · exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).2 h)
  · obtain ⟨b₁, hb₁, hb₁P⟩ := hs a (Multiset.mem_cons.2 (Or.inl rfl))
    obtain ⟨b₂, hb₂, hb₂P⟩ := ih fun y hy => hs y (Multiset.mem_cons.2 (Or.inr hy))
    refine ⟨b₁ * b₂, ?_, fun h => ?_⟩
    · rw [Multiset.prod_cons, ← hb₁, ← hb₂]
      rfl
    · rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h with h | h
      exacts [hb₁P h, hb₂P h]

/-- The standard etale pair `(f, f')`, `f` the minimal polynomial of `x` over `A`. -/
def sepPair (x : integralClosure A Ω) : StandardEtalePair A where
  f := minpoly A (x : Ω)
  monic_f := minpoly.monic (ic_isIntegral x)
  g := derivative (minpoly A (x : Ω))
  cond := ⟨1, 0, 1, by ring⟩

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

end Conj

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_PushSec =====
section

/-!
# S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)

`j : U ⟶ X` an open immersion, `u0` generic in `U`, `G` locally constant on `U` with charts at `u0`.

* `pushTr`: the transport `(j_* G)_{x̄} → G_{ū₀}` (`x = j u0`) through `openPtIso j u0`; `pushTr_germ`.
* **`exists_push_sec`**: if every lift of `x̄` shrinks to an etale `W₂` with at most one point over `x`, then for a lift
  `b` of `x̄` to `W` and `m ∈ (j_* G)_{x̄}` fixed by the stabilizer of `b` there is a section of `j_* G` over `W` with
  germ `m` at `b`. No comparison of `Gal(u0)` with `Gal(x)` is needed: a `Gal(u0)`-element fixing the transported `b`
  is matched by a `Gal(x)`-element through the one-point chart, and the final germ identity is checked on `U`.
* `hChart_open`: lisse sheaves on an open of `Spec A` have charts at the generic point (`ChartSch.hChart` with `j`).
* **`fixed_mem_range`** (C4): for `G` lisse on `U ⊆ Spec A`, every `m ∈ (j_* G)_η̄` fixed by `II A t` is the
  specialization of a germ at `t̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Cech

universe u

section Push

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (u0 : U) (G : EtSh Λ U)

/-- One point over `x` upstairs gives one point over `u0` on the pullback to `U`. -/
theorem uniq_pull (W2 : X.Etale) (huniq : ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (w₁ w₂ : ((etPull j).obj W2).left) (h₁ : ((etPull j).obj W2).hom w₁ = u0)
    (h₂ : ((etPull j).obj W2).hom w₂ = u0) : w₁ = w₂ := by
  have key : ∀ w : ((etPull j).obj W2).left, ((etPull j).obj W2).hom w = u0 →
      W2.hom (pullback.fst W2.hom j w) = j u0 := by
    intro w hw
    let w' : (pullback W2.hom j : Scheme.{u}) := w
    have e : W2.hom (pullback.fst W2.hom j w') = j (pullback.snd W2.hom j w') :=
      (Scheme.Hom.comp_apply (pullback.fst W2.hom j) W2.hom w').symm.trans
        ((congrArg (fun φ : pullback W2.hom j ⟶ X => φ w') pullback.condition).trans
          (Scheme.Hom.comp_apply (pullback.snd W2.hom j) j w'))
    exact e.trans (congrArg j hw)
  exact (pullback.fst W2.hom j).isOpenEmbedding.injective (huniq _ _ (key w₁ h₁) (key w₂ h₂))

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on an open of `Spec A` have charts at the generic point.** -/
theorem hChart_open {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] (u0 : U)
    (hu0 : j u0 = GenBr.genPt A) (G : EtSh Λ U) (hG : IsLisse Λ G) : FullAbs.HChart u0 G := by
  intro V v
  have : Etale V.hom := V.prop
  obtain ⟨U₁, v₁, hv₁, M, -, ⟨e⟩⟩ := hG (V.hom v)
  have : Etale U₁.hom := U₁.prop
  obtain ⟨p, hp₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := U₁.hom) v v₁ hv₁.symm
  let 𝒱 := (pullback V.hom U₁.hom).affineOpenCover
  obtain ⟨q, hq⟩ := 𝒱.covers p
  let b1 := 𝒱.f (𝒱.idx p)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (b1 ≫ pullback.snd V.hom U₁.hom ≫ U₁.hom ≫ j)
  let _ : Algebra A (𝒱.X (𝒱.idx p)) := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale A (𝒱.X (𝒱.idx p)) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hqP : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨f₀, f₁, P₀, hP₀, huniq⟩ := ChartAlg.exists_chartAlg (A := A) (R := 𝒱.X (𝒱.idx p)) q.asIdeal
  have hin : Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀) = q :=
    PrimeSpectrum.ext hP₀
  have key : ∀ w : Spec (CommRingCat.of (Localization.Away f₁)),
      j (U₁.hom (pullback.snd V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w))))) =
      Spec.map ψ (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) w)) := by
    intro w
    rw [hψ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  refine ChartSch.chart_of u0 v
    (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀))) ≫ b1) M e P₀ ?_ ?_
  · have h1 : pullback.fst V.hom U₁.hom (b1
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X (𝒱.idx p)) (Localization.Away f₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) (Localization.Away f₁))) P₀))) = v :=
      ((congrArg (pullback.fst V.hom U₁.hom) (congrArg b1 hin)).trans
        (congrArg (pullback.fst V.hom U₁.hom) hq)).trans hp₁
    exact h1
  · intro w₁ w₂ h₁ h₂
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
    have e₁ := congrArg PrimeSpectrum.asIdeal ((key w₁).symm.trans ((congrArg j h₁).trans hu0))
    have e₂ := congrArg PrimeSpectrum.asIdeal ((key w₂).symm.trans ((congrArg j h₂).trans hu0))
    exact huniq w₁ w₂ e₁ e₂

/-- Every lift of `η̄` shrinks to a chart with one point over the generic point. -/
theorem hone_spec (W : (Spec (CommRingCat.of A)).Etale) (d : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) :
    ∃ (W2 : (Spec (CommRingCat.of A)).Etale) (g : W2 ⟶ W) (d' : (geomPtAt (GenBr.genPt A)).point.fiber.obj W2),
      (geomPtAt (GenBr.genPt A)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = GenBr.genPt A → W2.hom w₂ = GenBr.genPt A → w₁ = w₂ := by
  obtain ⟨B, _, _, _, Fm, P₀, hP₀, huniq⟩ := Chart.exists_chart A W (Cech.fpt (GenBr.genPt A) d)
  obtain ⟨d', hd', -⟩ := Cech.exists_lift_fib Fm (GenBr.genPt A) d P₀ hP₀
  exact ⟨_, Fm, d', hd', fun w₁ w₂ h₁ h₂ =>
    huniq w₁ w₂ (congrArg PrimeSpectrum.asIdeal h₁) (congrArg PrimeSpectrum.asIdeal h₂)⟩

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

variable {V X U : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

instance etale_snd : Etale (pullback.snd c j) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (IsPullback.of_hasPullback c j) ‹Etale c›

omit [Etale c] in
theorem bc_nat {W W' : V.Etale} (φ : W ⟶ W')
    (h1 : (pullback.fst (W.hom ≫ c) j ≫ φ.left) ≫ W'.hom ≫ c = pullback.snd (W.hom ≫ c) j ≫ j)
    (h2 : (pullback.fst W.hom (pullback.fst c j) ≫ φ.left) ≫ W'.hom =
      pullback.snd W.hom (pullback.fst c j) ≫ pullback.fst c j) :
    pullback.lift (pullback.fst (W.hom ≫ c) j ≫ φ.left) (pullback.snd (W.hom ≫ c) j) h1 ≫
        (pullbackRightPullbackFstIso c j W'.hom).inv =
      (pullbackRightPullbackFstIso c j W.hom).inv ≫
        pullback.lift (pullback.fst W.hom (pullback.fst c j) ≫ φ.left)
          (pullback.snd W.hom (pullback.fst c j)) h2 := by
  have hw : φ.left ≫ W'.hom = W.hom := MorphismProperty.Over.w φ
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [pullbackRightPullbackFstIso_inv_fst, pullback.lift_fst, pullback.lift_fst,
      pullbackRightPullbackFstIso_inv_fst_assoc]
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_fst, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullbackRightPullbackFstIso_inv_snd_fst, Category.assoc, hw]
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_snd, pullback.lift_snd, pullback.lift_snd_assoc,
        pullbackRightPullbackFstIso_inv_snd_snd]

/-- **Base change of etale `V`-schemes**: `(W → V → X) ×_X U ≅ W ×_V (V ×_X U)` over `U`. -/
def etBC : etComp c ⋙ etPull j ≅ etPull (pullback.fst c j) ⋙ etComp (pullback.snd c j) :=
  NatIso.ofComponents (fun W => MorphismProperty.Over.isoMk (pullbackRightPullbackFstIso c j W.hom).symm
      (pullbackRightPullbackFstIso_inv_snd_snd c j W.hom)) (by
    intro W W' φ
    refine MorphismProperty.Over.Hom.ext ?_
    exact bc_nat c j φ _ _)

variable (Λ : Type u) [CommRing Λ]

/-- **`j_* ⋙ c^* ≅ i^* ⋙ j'_*`** for an etale `c` (with `i = snd`, `j' = fst`). -/
def pushResBC : push j Λ ⋙ res c Λ ≅ res (pullback.snd c j) Λ ⋙ push (pullback.fst c j) Λ :=
  have : (etPull (pullback.fst c j) ⋙ etComp (pullback.snd c j)).IsContinuous V.smallEtaleTopology
      U.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ (pullback c j).smallEtaleTopology _
  Functor.sheafPushforwardContinuousComp' (etBC c j) (A := ModuleCat.{u} Λ) (J := V.smallEtaleTopology)
      (K := X.smallEtaleTopology) (L := U.smallEtaleTopology) ≪≫
    (Functor.sheafPushforwardContinuousComp' (F := etPull (pullback.fst c j)) (G := etComp (pullback.snd c j))
      (Iso.refl _) (A := ModuleCat.{u} Λ) (J := V.smallEtaleTopology) (K := (pullback c j).smallEtaleTopology)
      (L := U.smallEtaleTopology)).symm

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

end P1

end RamanujanPetersson.EtCompact.PushBC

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

/-- The generic point lies in every nonempty open subset of `Spec B` (any domain `B`). -/
theorem genPt_mem (O : Set (Spec (CommRingCat.of B))) (hO : IsOpen O) (hne : O.Nonempty) : GenBr.genPt B ∈ O := by
  rw [GenBr.genPt_eq]
  exact ((genericPoint_spec (Spec (CommRingCat.of B))).mem_open_set_iff hO).2 (by simpa using hne)

instance irr_spec : IrreducibleSpace (Spec (CommRingCat.of B)) := by
  have : IsDomain (CommRingCat.of B) := ‹IsDomain B›
  infer_instance

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

theorem fix_R0 (σ : Ω ≃ₐ[κ] Ω) (r : R0) : σ (algebraMap R0 Ω r) = algebraMap R0 Ω r := by
  rw [IsScalarTower.algebraMap_apply R0 κ Ω, AlgEquiv.commutes]

section Lift

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_EtCompact_GGerm =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 1: germs of global sections

For a geometric point `t` of `Y` and a global section `z` of `F` (a section over `etId Y`),
**`gg t F z`** is its germ at `t` (over `etId Y` at the unique fibre element `t.top`).
* `toEtId_ext` (maps to `etId Y` are unique), `germ_restrict` (the germ of a restriction of `z` is `gg z`);
* `map_gg` (sheaf maps), `sheafFiber_gg` (morphisms of points), `resFib_gg` (stalks of a restriction),
  `resTrIso_gg`, `resTrIso_inv_gg`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.GGerm

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {Y : Scheme.{u}}

/-- The germ at `t` of a global section `z` of `F`. -/
def gg (t : GeomPt Y) (F : EtSh Λ Y) (z : F.obj.obj (op (etId Y))) : (t.stalkF Λ).obj F :=
  (t.point.toPresheafFiber (etId Y) t.top F.obj).hom z

/-- Stalk maps of sheaf maps on global germs. -/
theorem map_gg (t : GeomPt Y) {F F' : EtSh Λ Y} (ψ : F ⟶ F') (z : F.obj.obj (op (etId Y))) :
    ((t.stalkF Λ).map ψ).hom (gg t F z) = gg t F' ((ψ.hom.app (op (etId Y))).hom z) := by
  have h := GrothendieckTopology.Point.toPresheafFiber_naturality (A := ModuleCat.{u} Λ) t.point ψ.hom
    (etId Y) t.top
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) h

/-- Morphisms of points on global germs. -/
theorem sheafFiber_gg {t₁ t₂ : GeomPt Y} (f : t₁.point ⟶ t₂.point) (F : EtSh Λ Y)
    (z : F.obj.obj (op (etId Y))) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom (gg t₂ F z) =
      gg t₁ F z := by
  have e1 : t₂.point.toPresheafFiber (etId Y) t₂.top F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) f).app F.obj =
      t₁.point.toPresheafFiber (etId Y) (f.hom.app (etId Y) t₂.top) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rw [t₁.eq_top (f.hom.app (etId Y) t₂.top)] at e1
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) e1

end Gen

section Res

end Res

section Tr

end Tr

end RamanujanPetersson.EtCompact.GGerm

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm

section Restr

end Restr

section Sec

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

theorem unit_sec (F : EtSh Λ X) (W : X.Etale) (x : F.obj.obj (op W)) :
    (((resAdj g Λ).unit.app F).hom.app (op W)).hom x = (F.obj.map ((etCompAdj g).counit.app W).op).hom x := rfl

theorem counit_sec (H : EtSh Λ U) (W : U.Etale) (x : ((res g Λ).obj ((push g Λ).obj H)).obj.obj (op W)) :
    (((resAdj g Λ).counit.app H).hom.app (op W)).hom x = (H.obj.map ((etCompAdj g).unit.app W).op).hom x := rfl

variable {V : Scheme.{u}} (c : V ⟶ X) [Etale c] (j : U ⟶ X)

theorem pushResBC_sec (G : EtSh Λ U) (W : V.Etale) (x : ((res c Λ).obj ((push j Λ).obj G)).obj.obj (op W)) :
    (((pushResBC c j Λ).hom.app G).hom.app (op W)).hom x =
      (G.obj.map (𝟙 ((etComp (pullback.snd c j)).obj ((etPull (pullback.fst c j)).obj W))).op).hom
        ((G.obj.map ((etBC c j).inv.app W).op).hom x) := rfl

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]

/-- `1 ∈ (Λ_X)_x̄` is the germ of the global section `1`. -/
theorem oneStalk_gg {X : Scheme.{0}} (x : X) :
    oneStalk Λ x = gg (geomPtAt x) (unitSh Λ X) ((constUnit (ModuleCat.of Λ Λ) (etId X)).hom 1) :=
  (congrArg (fun φ => ModuleCat.Hom.hom φ (1 : Λ))
    (constUnit_germ (geomPtAt x) (ModuleCat.of Λ Λ) (etId X) (geomPtAt x).top)).symm

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtCompact_PushStk =====
section

/-!
# S4-EtCompact, (c) T3: stalks of `j_*` at points of `U`, and boundary points of `P¹`

* **`pushStkIso j u F : (j_* F)_{j u} ≅ F_u`** for an open immersion `j` (`resTrIso⁻¹` and the counit iso),
  `pushStkIso_hom`, **`pushStkIso_natural`**;
* `isClosed_of_not_mem_range`: for a nonempty open `j : Spec A ⟶ P¹`, every point off the image is closed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.PushStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

/-- Pasting two commutative squares. -/
theorem paste2 {C : Type*} [Category C] {x0 x1 x2 y0 y1 y2 : C} {e : x0 ⟶ x1} {b : x1 ⟶ x2} {e' : y0 ⟶ y1}
    {b' : y1 ⟶ y2} {m0 : x0 ⟶ y0} {m1 : x1 ⟶ y1} {m2 : x2 ⟶ y2} (h1 : m0 ≫ e' = e ≫ m1)
    (h2 : m1 ≫ b' = b ≫ m2) : m0 ≫ e' ≫ b' = (e ≫ b) ≫ m2 := by
  rw [reassoc_of% h1, h2, Category.assoc]

section Gen

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.PushStk

end

end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The identity `Y → Y` is terminal among étale `Y`-schemes. -/
def etId_isTerminal (Y : Scheme.{u}) : IsTerminal (etId Y) :=
  IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    (fun V m => MorphismProperty.Over.Hom.ext ((Category.comp_id m.left).symm.trans (MorphismProperty.Over.w m)))

/-- `c(1)` over the terminal object is the adjunct of `c`. -/
theorem sc_homEquiv {F : EtSh Λ Y} (c : unitSh Λ Y ⟶ F) :
    sc c (etId Y) =
      (((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ) (etId_isTerminal Y)).homEquiv _ _ c).hom 1 :) :=
  rfl

/-- The map `Λ_Y ⟶ F` attached to a global section `q`. -/
def ofSec {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) : unitSh Λ Y ⟶ F :=
  ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ) (etId_isTerminal Y)).homEquiv _ _).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ q))

theorem sc_ofSec {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) : sc (ofSec q) (etId Y) = q := by
  rw [sc_homEquiv, ofSec, Equiv.apply_symm_apply]
  exact one_smul Λ q

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Fl =====
section

/-!
# S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero

For an etale `e : U ⟶ X` and `V : U.Etale`:
* `res e` is additive and exact (left and right adjoint);
* **`lshFreeIso`**: `Λ[e ∘ V] ≅ e_! Λ[V]`.
For `W : P.Etale`:
* **`freeLshIso`**: `Λ[W] ≅ e_! Λ_W` (`e = W.hom`);
* **`extFree`**: `Ext_P(Λ[W], F) ≃ H(W, F|_W)`, with `extFree_comp_mk₀` (natural in `F`) and `ext_free_eq_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {Λ : Type u} [CommRing Λ]

section Free

end Free

section GenFl

universe w₁ v₁ u₁ v₂ u₂

end GenFl

section Obj

variable {P : Scheme.{u}}

/-- `e ∘ (terminal object) ≅ W` for `e = W.hom`. -/
def etCompTop (W : P.Etale) : (etComp W.hom).obj (etId W.left) ≅ W :=
  MorphismProperty.Over.isoMk (Iso.refl _) rfl

end Obj

end RamanujanPetersson.EtPBC.EtMV

end

end

-- ===== S4.Def_RP_EtCompact_ParPush =====
section

/-!
# S4-EtCompact, (c) T5/T8 part 1: pushing extensions of `Λ_U` forward along `j`

* `adj_tri`, `map_zero_of` (generic), `unitPush j : Λ_X ⟶ j_* Λ_U`, `cu j F : j^* j_* F ⟶ F`, `push_shortExact`;
* **`resPush_unitPush`**: `resPush` of `[Λ_X → j_* Λ_U] ∘ [j_* S]` is `[S]`.

(Split from `ParExt` on 2026-11-20: the kernel check of the combined file was over the per-file budget.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

/-- The triangle `ι⁻¹ ≫ L (η_A ≫ R ι) ≫ ε_B = 𝟙` for `ι : L A ≅ B`. -/
theorem adj_tri {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {A : C}
    {B : D} (ι : L.obj A ≅ B) : ι.inv ≫ L.map (adj.unit.app A ≫ R.map ι.hom) ≫ adj.counit.app B = 𝟙 B := by
  simp

section Gen

end Gen

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtH2W_Gen =====
section

/-!
# S4-EtH2-W (c): stalks of `j_*` at points of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`.
* **`pushGenIso j u0 F : (j_* F)_{j u0} ≅ F_{u0}`** (`resTrIso`, counit of `res j ⊣ j_*`), natural in `F`
  (`pushGenIso_natural`) and Galois equivariant along `galTr` (`pushGenIso_galRep`);
* `isIso_stalk_unitPush`: `Λ_X → j_* Λ_Y` is an isomorphism on the stalk at `j u0`;
* `isOpen_ker_galRep_of_finite`: a finite stalk has an open Galois kernel.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- A finite stalk has an open Galois kernel. -/
theorem isOpen_ker_galRep_of_finite {Z : Scheme.{u}} (F : EtSh Λ Z) (x : Z)
    (hfin : Module.Finite Λ (stalk Λ F x)) : IsOpen ((galRep Λ F x).ker : Set (Gal x)) := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose H hHo hH using fun v : stalk Λ F x => exists_open_fix Λ F x v
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hmem : (⋂ v ∈ s, (H v : Set (Gal x))) ∈ nhds (1 : Gal x) :=
    (Filter.biInter_finset_mem s).mpr fun v _ => (hHo v).mem_nhds (H v).one_mem
  refine Filter.mem_of_superset hmem fun σ hσ => ?_
  rw [Set.mem_iInter₂] at hσ
  show σ ∈ (galRep Λ F x).ker
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext_on hs fun v hv => hH v σ (hσ v hv)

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

/-- `Ext¹(B, I/N) = 0` when `Ext²(B, N) = 0`. -/
theorem H_Qt_one_eq_zero_of (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) (e : Ext.{w} B (Qt N) 1) :
    e = 0 := by
  obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ _ (injPres_shortExact N) e (show 1 + 1 = 2 from rfl)
    (h2 _)
  rw [Ext.eq_zero_of_injective x₂, Ext.zero_comp]

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ChLift =====
section

/-!
# S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
* `pb_shortExact`: pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact;
* `spInv_natural`, `spInv_oneStalk`: the specialisation `F_t̄ → F_η̄` is natural and keeps `1`;
* `FixLift`: `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`;
* `exists_lift_of_inv`: `(j_* g)_t̄` hits `x` once an `II`-fixed generic vector maps to `sp x` (`RelFull.stalkEquiv`);
* **`exists_lift_of_fix`** (LOC-CRIT): for `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`, if every
  lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`;
  `exists_lift_of_fix'`: the same for any `c : Λ_{Spec A} ⟶ j_* Q`; `gg_eq_ofSec`: global germs are images of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull

section PB

variable {C : Type*} [Category C] [Abelian C]

/-- Pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact. -/
theorem pb_shortExact {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (s : Y ⟶ S.X₃) :
    (ShortComplex.mk (pullback.lift S.f 0 (by rw [S.zero, zero_comp]) : S.X₁ ⟶ pullback S.g s)
      (pullback.snd S.g s) (pullback.lift_snd _ _ _)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hm : Mono (pullback.lift S.f 0 (by rw [S.zero, zero_comp]) : S.X₁ ⟶ pullback S.g s) :=
    mono_of_mono_fac (pullback.lift_fst _ _ _)
  have he : Epi (pullback.snd S.g s) := inferInstance
  refine ShortComplex.ShortExact.mk' ?_ hm he
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {W} k hk => hS.exact.lift (k ≫ pullback.fst _ _) ?_) (fun {W} k hk => ?_) (fun {W} k hk m hm' => ?_))
  · show (k ≫ pullback.fst _ _) ≫ S.g = 0
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have : k ≫ pullback.snd _ _ = 0 := hk
    rw [this, zero_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact hS.exact.lift_f _ _
    · simp only [Category.assoc, pullback.lift_snd, comp_zero]
      exact hk.symm
  · rw [← cancel_mono S.f, hS.exact.lift_f, ← hm']
    simp only [Category.assoc, pullback.lift_fst]

end PB

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtPBC_A_T3dB =====
section

/-!
# S4-EtPBC-A, R4-T3d (part B): closed points, sections by values, and the restriction mono `m`

* `isClosedImmersion_of_isIso_comp`: a point `σ : Spec Ω ⟶ V` with `σ ≫ gV` an isomorphism is a closed immersion;
* `sec_ext_cval`: sections of a constant sheaf are determined by their values;
* `rUq`, `cval_rUq`: restriction along a commutative triangle; `cval_pushCompIso_inv`;
* `resAdj_symm_app`, `mR_app`, `cval_mR`: the transpose `mR` on sections and values (kernel-cheap: generic lemmas);
* `mS : π_* M_Y ⟶ f_* Φ_* M_U` (restriction along `h : U ⟶ Y`, `h ≫ π = Φ ≫ f`), `mP := (f^* ⊣ f_*)`-adjoint;
* **`mono_mP`**: for `f` etale and `U ⟶ P' ×_P Y` surjective, `mP : f^* π_* M_Y ⟶ Φ_* M_U` is a monomorphism.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.T3d

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC

universe u

section Geo0

@[reassoc]
theorem etPullCompIso_inv_left {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) (V : Y.Etale) :
    ((etPullCompIso g f).inv.app V).left =
      (pullbackLeftPullbackSndIso V.hom f g).hom ≫ (pullback.congrHom rfl rfl).inv := rfl

instance subsingleton_spec_field {Ω : Type u} [Field Ω] : Subsingleton (Spec (CommRingCat.of Ω)) := by
  change Subsingleton (PrimeSpectrum Ω)
  infer_instance

end Geo0

variable {Λ : Type u} [CommRing Λ] {M : ModuleCat.{u} Λ}

section RUq

end RUq

section M

variable {P P' Y U : Scheme.{u}} (π : Y ⟶ P) (f : P' ⟶ P) (Φ : U ⟶ P') (h : U ⟶ Y) (hh : h ≫ π = Φ ≫ f)

variable [Etale f]

omit [Etale f] in
/-- Sections of `Φ_* G` restrict through `etPull Φ` (generic `G`, so the kernel never unfolds `G`). -/
theorem push_obj_map_hom {X Z : Scheme.{u}} (Ψ : X ⟶ Z) (G : EtSh Λ X) {V W : Z.Etale} (g : V ⟶ W) :
    ((push Ψ Λ).obj G).obj.map g.op = G.obj.map ((etPull Ψ).map g).op := rfl

omit [Etale f] in
theorem mc_apply {A B : ModuleCat.{u} Λ} (g : A ⟶ B) (x : A) : g x = g.hom x := rfl

end M

end RamanujanPetersson.EtPBC.T3d

end

end

-- ===== S4.Def_RP_EtPBC_A_O2E1 =====
section

/-!
# S4-EtPBC-A, O2 C-plan S4a: rings of finite type and unramified over a Dedekind domain

`A` Dedekind, `B` of finite type and formally unramified over `A` (e.g. etale).
* **`maximalIdeal_eq_map`**: at a prime `q` over a maximal `p`, `𝔪(B_q) = p B_q` (Mathlib's proof for finite `B`,
  with the Artinian fibre from `FormallyUnramified.finite_of_free`);
* **`isDedekindDomain_of_unramified`**: a domain `B` (with `A ↪ B`) is a Dedekind domain (incomparability from
  `Algebra.QuasiFinite.eq_of_le_of_under_eq` instead of integrality);
* **`isDomain_atPrime`**: if `B` is flat and `q` lies over `(π) ≠ 0`, then `B_q` is a domain (`𝔪 = (π)`, `π` regular,
  Krull intersection);
* **`exists_away_isDomain`**: if `B` is noetherian and `B_q` is a domain, some `B_g` (`g ∉ q`) is a domain;
* **`span_eq_of_unique`**: if `q` is the only maximal ideal containing `π`, then `π B = q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtPBC.EtDed

open IsLocalRing

section Max

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.EssFiniteType A B]
  [Algebra.FormallyUnramified A B]

/-- **`𝔪(B_q) = p B_q`** for a prime `q` over a maximal ideal `p`. -/
theorem maximalIdeal_eq_map (q : Ideal B) [q.IsPrime] (hp : (q.under A).IsMaximal) :
    maximalIdeal (Localization.AtPrime q) =
      ((q.under A).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime q)) := by
  let p := q.under A
  have : p.IsMaximal := hp
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  have : Module.Free (A ⧸ p) (B ⧸ p.map (algebraMap A B)) := Module.Free.of_divisionRing _ _
  have : Module.Finite (A ⧸ p) (B ⧸ p.map (algebraMap A B)) := Algebra.FormallyUnramified.finite_of_free _ _
  have := IsArtinianRing.of_finite (A ⧸ p) (B ⧸ p.map (algebraMap A B))
  rw [← (Algebra.FormallyUnramified.isRadical_map_isMaximal A B p).radical,
    IsLocalization.map_radical q.primeCompl,
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime q) q,
    Localization.AtPrime.map_eq_maximalIdeal]
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨q.map (Ideal.Quotient.mk (p.map (algebraMap A B))),
    IsArtinianRing.mem_minimalPrimes bot_le, Ideal.comap_map_mk Ideal.map_comap_le⟩

end Max

section Ded

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsDedekindDomain A] [IsDomain B]
  [Algebra.FiniteType A B] [Algebra.FormallyUnramified A B]

/-- Nonzero primes of `B` lie over nonzero primes of `A` (incomparability of quasi-finite algebras). -/
theorem under_ne_bot (hinj : Function.Injective (algebraMap A B)) (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) :
    q.under A ≠ ⊥ := by
  intro h
  apply hq
  have h0 : (⊥ : Ideal B).under A = q.under A := by
    rw [h]
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun ha => hinj (ha.trans (map_zero _).symm), fun ha => by rw [ha, map_zero]⟩
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq ⊥ q bot_le h0).symm

end Ded

section Dom

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- In a noetherian local ring with `𝔪 = (t)`, every nonzero element is `t^n * unit`. -/
theorem exists_pow_mul_unit (t : R) (ht : maximalIdeal R = Ideal.span {t}) (x : R) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), IsUnit u ∧ x = t ^ n * u := by
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n : ℕ, x ∉ maximalIdeal R ^ n := by
    by_contra hall
    push Not at hall
    apply hx
    have : x ∈ ⨅ n : ℕ, maximalIdeal R ^ n := (Submodule.mem_iInf (fun n : ℕ => maximalIdeal R ^ n)).2 hall
    rw [hK] at this
    exact this
  classical
  let N := Nat.find hex
  have hN : x ∉ maximalIdeal R ^ N := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0
    apply hN
    rw [h0, pow_zero, Ideal.one_eq_top]
    trivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hxn : x ∈ maximalIdeal R ^ n := by
    by_contra h
    exact Nat.find_min hex (show n < N by omega) h
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hxn
  obtain ⟨u, hu⟩ := hxn
  refine ⟨n, u, ?_, by rw [← hu, mul_comm]⟩
  by_contra hu'
  apply hN
  have hum : u ∈ maximalIdeal R := (mem_maximalIdeal u).2 hu'
  rw [ht, Ideal.mem_span_singleton'] at hum
  obtain ⟨c, hc⟩ := hum
  rw [hn, ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨c, by rw [← hu, ← hc, pow_succ]; ring⟩

end Dom

section Loc

end Loc

section Away

end Away

section Span

end Span

end RamanujanPetersson.EtPBC.EtDed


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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.GenAlg

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) (y : U)

theorem pt_mapE : ((geomPtAt y).map g).pt =
    Spec.map (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))) ≫ X.fromSpecResidueField (g y) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField y) (SeparableClosure (U.residueField y)))) ≫
    U.fromSpecResidueField y) ≫ g = _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
  exact congrArg (· ≫ X.fromSpecResidueField (g y)) (Spec.map_comp _ _).symm

variable [Etale g]

theorem sep_mapE : @Algebra.IsSeparable (X.residueField (g y)) (SeparableClosure (U.residueField y)) _ _
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra := by
  let : Algebra (X.residueField (g y)) (U.residueField y) := (g.residueFieldMap y).hom.toAlgebra
  let : Algebra (X.residueField (g y)) (SeparableClosure (U.residueField y)) :=
    (g.residueFieldMap y ≫ CommRingCat.ofHom (algebraMap (U.residueField y)
      (SeparableClosure (U.residueField y)))).hom.toAlgebra
  have : IsScalarTower (X.residueField (g y)) (U.residueField y) (SeparableClosure (U.residueField y)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable (X.residueField (g y)) (U.residueField y) := inferInstance
  exact Algebra.IsSeparable.trans (X.residueField (g y)) (U.residueField y) _

/-- The isomorphism of geometric points `ȳ ≫ g ≅ (g y)‾`. -/
abbrev eE : CategoryTheory.Over.mk ((geomPtAt y).map g).pt ≅ CategoryTheory.Over.mk (geomPtAt (g y)).pt :=
  GPtIso.overIsoGeomPtAt (g y) ((geomPtAt y).map g) _ (pt_mapE g y) (sep_mapE g y)

variable (Λ : Type u) [CommRing Λ]

/-- **`(g^* F)_ȳ ≅ F_(g y)‾`** from germs (`resFibIso`) and `eE`. -/
def resTrIsoE (F : EtSh Λ X) : stalk Λ ((res g Λ).obj F) y ≅ stalk Λ F (g y) :=
  resFibIso g (geomPtAt y) Λ F ≪≫ ((ptIsoSheafFiber Λ (GPtIso.ptIso (eE g y))).app F).symm

theorem resTrIsoE_hom (F : EtSh Λ X) : (resTrIsoE g y Λ F).hom =
    resFib g (geomPtAt y) Λ F ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eE g y))).inv.app F := rfl

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Km3 =====
section

/-!
# S4-EtPBC-A, O2 M6 (O2Km3): an etale algebra over a PID splits into Dedekind domains

`C` a commutative ring whose localizations at maximal ideals are domains.
* `isReduced_of_loc`, `eq_of_le_max`: two minimal primes inside one maximal ideal agree;
* `isCoprime_minimalPrimes`, `iInf_minimalPrimes`;
* **`piEquiv h : C ≃+* Π p : minimalPrimes C, C ⧸ p`** (`piEquiv_apply` is `rfl`);
* **`isDomain_loc_of_etale`**: for `C` etale over a Jacobson PID `A` (not a field) every `C_m` is a domain;
* **`isDedekindDomain_quot`**: for a minimal prime `p` of such `C`, `C ⧸ p` is a Dedekind domain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtPBC.EtKum

open RamanujanPetersson.EtPBC.EtDed

section Dec

variable {C : Type*} [CommRing C] (h : ∀ (m : Ideal C) [m.IsMaximal], IsDomain (Localization.AtPrime m))

include h in
theorem isReduced_of_loc : IsReduced C :=
  isReduced_ofLocalizationMaximal C fun m hm => by
    have := hm
    have := h m
    show IsReduced (Localization.AtPrime m)
    infer_instance

instance [IsNoetherianRing C] : Finite (minimalPrimes C) :=
  (minimalPrimes.finite_of_isNoetherianRing C).to_subtype

end Dec

section Et

end Et

end RamanujanPetersson.EtPBC.EtKum

end

end

-- ===== S4.Def_RP_EtFinite_LGerm =====
section

/-!
# S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))

For an etale `V → Y` and a section `w ∈ G(V)`, `resSec G V w` is the corresponding global section of
`res V.hom G` on `V.left`. Over an algebraically closed field `K` (`Y` locally of finite type):
* `germ_ptHom`: morphisms of points act on germs;
* `ratIso`, `ratStalkIso`: two `K`-rational geometric points with the same centre are isomorphic, so are their stalks;
* `resStalkIsoClosed`: at a closed point `v` of `V.left`, the stalk of `res V.hom G` is the stalk of `G` at `V.hom v`;
* `mem_supp_map`: supports pull back along maps of etale `Y`-schemes;
* **`ggerm_resSec_ne_zero`**: at a closed `v ∈ supp G w`, the germ of `resSec G V w` at `geomPtAt v` is nonzero.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Pt

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- Morphisms of points act on germs. -/
theorem germ_ptHom {t₁ t₂ : GeomPt Y} (f : t₁.point ⟶ t₂.point) (F : EtSh Λ Y) (W : Y.Etale)
    (b : t₂.point.fiber.obj W) (z : F.obj.obj (op W)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom
      ((t₂.point.toPresheafFiber W b F.obj).hom z) =
      (t₁.point.toPresheafFiber W (f.hom.app W b) F.obj).hom z := by
  have e1 : t₂.point.toPresheafFiber W b F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) f).app F.obj =
      t₁.point.toPresheafFiber W (f.hom.app W b) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) e1

end Pt

section Rat

end Rat

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtH2W_Chart =====
section

/-!
# S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains

`B` etale over `k[X]` (`k` a field):
* `algebraMap_mem_nonZeroDivisors`, `algebraMap_injective`: `B` is flat, so nonzero polynomials stay regular;
* `comap_eq_bot_of_minimal`: minimal primes of `B` lie over `0`;
* **`isDomain_of_uniq`**: if only one prime of `B` lies over `0` (`GenPt.exists_chart_lift`), `B` is a domain
  (`B` is reduced, `EtKum.isReduced_of_loc`);
* **`isDedekindDomain_of_uniq`**: then `B` is a Dedekind domain (`EtDed.isDedekindDomain_of_unramified`).
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

variable (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]

/-- A nonzero polynomial is a nonzerodivisor of the flat algebra `B`. -/
theorem algebraMap_mem_nonZeroDivisors {a : k[X]} (ha : a ≠ 0) : algebraMap k[X] B a ∈ nonZeroDivisors B := by
  have hreg : IsSMulRegular B a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  have h1 : ∀ x : B, algebraMap k[X] B a * x = 0 → x = 0 := fun x hx =>
    hreg (by show a • x = a • (0 : B); rw [Algebra.smul_def, hx, smul_zero])
  exact (mem_nonZeroDivisors_iff).2 ⟨h1, fun x hx => h1 x (by rw [mul_comm]; exact hx)⟩

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

/-- Preimages under `Φ (F₁ f)` from preimages under `Φ (F₂ f)`, along `α : F₁ ≅ F₂`. -/
theorem exists_pre_of_natIso {D C : Type*} [Category D] [Category C] {Λ : Type} [CommRing Λ]
    (Φ : C ⥤ ModuleCat.{0} Λ) {F₁ F₂ : D ⥤ C} (α : F₁ ≅ F₂) {X Y : D} (f : X ⟶ Y) (z : Φ.obj (F₁.obj Y))
    (h : ∃ y, (Φ.map (F₂.map f)).hom y = (Φ.map (α.hom.app Y)).hom z) :
    ∃ y, (Φ.map (F₁.map f)).hom y = z := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(Φ.map (α.inv.app X)).hom y, ?_⟩
  have e : α.inv.app X ≫ F₁.map f = F₂.map f ≫ α.inv.app Y := (α.inv.naturality f).symm
  have e2 := congrArg (fun φ => (Φ.map φ).hom y) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e2
  rw [e2, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Φ.map_comp, Iso.hom_inv_id_app, Φ.map_id,
    ModuleCat.hom_id, LinearMap.id_apply]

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

variable {X : Scheme.{u}}

/-- Transport of separable closures of residue fields along an equality of points. -/
def sepCongr {y y' : X} (h : y = y') :
    SeparableClosure (X.residueField y) ≃+* SeparableClosure (X.residueField y') := by
  subst h
  exact RingEquiv.refl _

/-- Transport of Galois groups along an equality of points. -/
def galCongr {y y' : X} (h : y = y') : Gal y ≃* Gal y' := by
  subst h
  exact MulEquiv.refl _

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- The chart map `Spec B → Spec A`. -/
abbrev gM : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {A B} in
theorem gM_genPt (hAB : Function.Injective (algebraMap A B)) : gM A B (GenBr.genPt B) = GenBr.genPt A :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hAB)

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem four {R1 R2 R3 R4 R5 : CommRingCat.{0}} (f1 : R1 ⟶ R2) (f2 : R2 ⟶ R3) (f3 : R3 ⟶ R4) (f4 : R4 ⟶ R5)
    {X : Scheme.{0}} (p1 : Spec R1 ⟶ X) (p2 : Spec R2 ⟶ X) (p3 : Spec R3 ⟶ X) (p4 : Spec R4 ⟶ X) (p5 : Spec R5 ⟶ X)
    (h1 : Spec.map f1 ≫ p1 = p2) (h2 : Spec.map f2 ≫ p2 = p3) (h3 : Spec.map f3 ≫ p3 = p4)
    (h4 : Spec.map f4 ≫ p4 = p5) : Spec.map (f1 ≫ f2 ≫ f3 ≫ f4) ≫ p1 = p5 := by
  simp only [Spec.map_comp, Category.assoc, h1, h2, h3, h4]

theorem inv_sq {R1 R2 : CommRingCat.{0}} (f : R2 ⟶ R1) (g : R1 ⟶ R2) (hfg : g ≫ f = 𝟙 _) {X : Scheme.{0}}
    (p : Spec R1 ⟶ X) (q : Spec R2 ⟶ X) (h : Spec.map g ≫ p = q) : Spec.map f ≫ q = p := by
  rw [← h, ← Category.assoc, ← Spec.map_comp, hfg, Spec.map_id, Category.id_comp]

/-- A ring endomorphism of `Ω_B` fixing `B` fixes `κ0 B`. -/
theorem fix_κ0 (f : SeparableClosure (κ0 B) →+* SeparableClosure (κ0 B))
    (hf : ∀ b : B, f (algebraMap B (SeparableClosure (κ0 B)) b) = algebraMap B (SeparableClosure (κ0 B)) b)
    (c : κ0 B) : f (algebraMap (κ0 B) (SeparableClosure (κ0 B)) c) = algebraMap (κ0 B) (SeparableClosure (κ0 B)) c := by
  obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := B) c
  rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hf, hf]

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

/-- The map `α ⊗ β : T ⊗[A] R' → O`. -/
abbrev mu (α : T →ₐ[A] O) (β : R' →ₐ[A] O) : T ⊗[A] R' →ₐ[A] O :=
  Algebra.TensorProduct.lift α β (fun _ _ => Commute.all _ _)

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

/-- The inclusion `integralClosure A Ω → integralClosure B Ω`. -/
def eT : integralClosure A Ω →ₐ[A] integralClosure B Ω where
  toFun x := ⟨(x : Ω), IsIntegral.tower_top (R := A) (A := B) x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := Subtype.ext (by
    show algebraMap A Ω a = ((algebraMap A (integralClosure B Ω) a : integralClosure B Ω) : Ω)
    rw [IsScalarTower.algebraMap_apply A B (integralClosure B Ω)]
    exact IsScalarTower.algebraMap_apply A B Ω a)

end RamanujanPetersson.EtH2W.IFld

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

variable (A : Type) [CommRing A] [IsDomain A]

/-- `Ω_A` as a `κ0`-algebra. -/
instance algKS : Algebra (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω :=
  (inferInstance : Algebra (EtCompact.GenFrac.κ0 A) (SeparableClosure (EtCompact.GenFrac.κ0 A)))

end Cnj

section Pw

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

end


