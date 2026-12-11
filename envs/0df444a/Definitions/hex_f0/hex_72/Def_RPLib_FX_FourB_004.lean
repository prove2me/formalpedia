-- Prove2me | Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004
-- name    : RPLib_FX_FourB_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:53:21.189469+00:00
-- url     : https://prove2.me/theorems/f072ad6d-e4d2-5d99-b445-0338451e41b9
-- title:
--   Fourier inversion on the affine line, library file 004
-- statement:
--   File 004 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_FourierA_P8Push`: S4-FourierA, part 2: sheaves supported on a closed subscheme
--   * `S4.Def_RP_FourierA_P8Map`: S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`
--   * `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
--   * `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
--   * `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_74.hex_19.Def_RPLib_FX_FourA_001

/-!
# Fourier inversion on the affine line, library file 004

Declarations of the formalization of the involutivity of the naive Fourier transform
NFT_q(G) = R^q pr_2! (pr_1^* G tensor L_psi(x y)) on the affine line over the algebraic closure of a
finite field: NFTbar_1(NFT_1(G)) is isomorphic to G for lisse G with free stalks whose breaks at infinity
are all > 1 (nftInvIsoGeom, Laumon 1.2.2.1), with the orthogonality isomorphism R^2 pr_! L_psi(t h) =
i_* Lambda behind it (P8) and the two orders of the total integral over A^1 x A^1 x A^1,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*,
RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_FourierA_P8Push`: S4-FourierA, part 2: sheaves supported on a closed subscheme
* `S4.Def_RP_FourierA_P8Map`: S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`
* `S4.Def_RP_FourierA_NftStk`: S4-FourierA, part N2: stalks and base change of the naive Fourier transform
* `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
* `S4.Def_RP_FourierB_YTot`: S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- A map surjective on stalks induces isomorphisms of residue fields. -/
theorem isIso_residueFieldMap [SurjectiveOnStalks i] (z : Z) : IsIso (i.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(i.residueFieldMap z).hom.injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective z a
  exact ⟨X.residue (i z) b, congrArg (fun φ : X.presheaf.stalk (i z) ⟶ Z.residueField z => φ.hom b)
    (Scheme.residue_residueFieldMap (f := i) z)⟩

theorem pt_map' (t : Z) : ((geomPtAt t).map i).pt =
    Spec.map (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))) ≫ X.fromSpecResidueField (i t) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t)))) ≫
    Z.fromSpecResidueField t) ≫ i = _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
  exact congrArg (· ≫ X.fromSpecResidueField (i t)) (Spec.map_comp _ _).symm

theorem sep_map' (t : Z) [IsIso (i.residueFieldMap t)] :
    @Algebra.IsSeparable (X.residueField (i t)) (SeparableClosure (Z.residueField t)) _ _
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (i t)) (SeparableClosure (Z.residueField t)) :=
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := Z.residueField t) (B₁ := SeparableClosure (Z.residueField t))
    (asIso (i.residueFieldMap t)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (i.residueFieldMap t).hom ((inv (i.residueFieldMap t)).hom r) = r :=
    congrArg (fun f => f.hom r) (IsIso.inv_hom_id (i.residueFieldMap t))
  exact congrArg (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t))) e

/-- `geomPtAt t ≫ i ≅ geomPtAt (i t)` when `i` induces an isomorphism of residue fields at `t`. -/
def mapPtIso' (t : Z) [IsIso (i.residueFieldMap t)] : ((geomPtAt t).map i).point ≅ (geomPtAt (i t)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (i t) ((geomPtAt t).map i) _ (pt_map' i t) (sep_map' i t))

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_FourierA_P8Push =====
section

/-!
# S4-FourierA, part 2: sheaves supported on a closed subscheme

For a closed immersion `i : Z ⟶ X` (`X` locally of finite type over a field) and a sheaf `G` on `X` whose stalks
vanish at the closed points off the image of `i`:
* **`isIso_unit_of_closed`**: the unit `G ⟶ i_* i^* G` is an isomorphism;
* `unitIsoOfClosed`: the resulting isomorphism `G ≅ i_* i^* G`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ] {K : Type} [Field K] {X Z : Scheme.{0}}
  (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX] (i : Z ⟶ X) [IsClosedImmersion i]

/-- The unit is an isomorphism on stalks at the points of `Z`. -/
theorem isIso_stalk_unit_range (G : EtSh Λ X) (z : Z) :
    IsIso (((geomPtAt (i z)).stalkF Λ).map ((pullAdj i Λ).unit.app G)) := by
  have := StkTr.isIso_residueFieldMap i z
  let e := ptIsoSheafFiber Λ (StkTr.mapPtIso' i z)
  have h1 := isIso_closed_stalk_unit Λ i (geomPtAt z) G
  have hn := e.hom.naturality ((pullAdj i Λ).unit.app G)
  have h3 : IsIso ((geomPtAt (i z)).point.sheafFiber.map ((pullAdj i Λ).unit.app G) ≫ e.hom.app _) := by
    rw [hn]
    have : IsIso (((geomPtAt z).map i).point.sheafFiber.map ((pullAdj i Λ).unit.app G)) := h1
    infer_instance
  show IsIso ((geomPtAt (i z)).point.sheafFiber.map ((pullAdj i Λ).unit.app G))
  exact IsIso.of_isIso_comp_right _ (e.hom.app _)

include gX in
/-- **The unit `G ⟶ i_* i^* G` is an isomorphism** when the closed stalks of `G` vanish off the image of `i`. -/
theorem isIso_unit_of_closed (G : EtSh Λ X)
    (hG : ∀ x : X, IsClosed ({x} : Set X) → x ∉ Set.range i → IsZero (((geomPtAt x).stalkF Λ).obj G)) :
    IsIso ((pullAdj i Λ).unit.app G) := by
  refine isIso_of_closed gX _ fun x hx => ?_
  by_cases hr : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hr
    have := isIso_stalk_unit_range i G z
    exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  · have h0 := hG x hx hr
    have h1 := push_stalk_isZero_of_not_mem Λ i (geomPtAt x) (by rwa [center_geomPtAt])
      ((pull i Λ).obj G)
    have : IsIso (((geomPtAt x).stalkF Λ).map ((pullAdj i Λ).unit.app G)) :=
      ⟨⟨0, h0.eq_of_src _ _, h1.eq_of_src _ _⟩⟩
    exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- **`G ≅ i_* i^* G`** when the closed stalks of `G` vanish off the image of `i`. -/
def unitIsoOfClosed (G : EtSh Λ X)
    (hG : ∀ x : X, IsClosed ({x} : Set X) → x ∉ Set.range i → IsZero (((geomPtAt x).stalkF Λ).obj G)) :
    G ≅ (push i Λ).obj ((pull i Λ).obj G) :=
  haveI := isIso_unit_of_closed gX i G hG
  asIso ((pullAdj i Λ).unit.app G)

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Map =====
section

/-!
# S4-FourierA, part 3a: the map `1 × g : A^1_{S'} ⟶ A^1_S`

* `bcMap K gS g`, `bcMap_fst`, `bcMap_snd`, `bcMap_eq` (against S4-EtOrth `bcbcIso`);
* `bcMap_linP`, `bcMap_ιP`: `1 × g` pulls `g + t·h` back to `g^*g + t·g^*h`; `linP_zero_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Map

variable (K : Type) [Field K] {S S' : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (g : S' ⟶ S)

theorem linP_zero_zero : linP K gS 0 0 = 0 := by
  simp [linP, liftP]

end Map

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_NftStk =====
section

/-!
# S4-FourierA, part N2: stalks and base change of the naive Fourier transform

* `exists_coordA1`: a `K`-rational geometric point `s` of `A^1` has a coordinate `a ∈ K`;
* **`nftStalkL`** (NFT-STALK): `(NFT_q G)_s ≃ₗ[Λ] H^q_c(A^1_K, G ⊗ L_psi(a·x))` at a `K`-rational geometric point
  `s` of coordinate `a` (canonical: S4-Lisse2D `rshriekStalkA1L` and `nftFibIso`); `nftbarStalkL` for `NFTbar`;
* **`nftBC`** (NFT-BC): `g^* NFT_q G ≅ R^q pr_! ((1 × g)^* (pr_1^* G ⊗ L_psi(x·y)))` for `g : S' ⟶ A^1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **NFT-STALK**: `(NFT_q G)_s ≃ₗ[Λ] H^q_c(A^1_K, G ⊗ L_psi(a·x))` at a `K`-rational geometric point of
coordinate `a`. -/
def nftStalkL (s : GeomPt (A1 K)) [IsIso (s.pt ≫ A1.toSpecK K)] (G : EtSh Λ (A1 K)) (q : ℕ) (a : K)
    (ha : (fibSec K (A1.toSpecK K) s).appTop.hom (liftP K (A1.toSpecK K) (γA K[X] X)) = γA K[X] (C a)) :
    ToType ((s.stalkF Λ).obj (NFT Fq K Λ ψ q G)) ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ (G ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X))) q :=
  (Lisse2D.rshriekStalkA1L K Λ p l hl m hΛ (A1.toSpecK K) s _ q).trans
    (Lisse2D.hcIsoL Λ (A1.cpt K) (nftFibIso K s Fq Λ ψ G a ha) q)

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierB_Sect =====
section

/-!
# S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)

For a compactification `c : Cpt f` of `f : X ⟶ S` and a section `σ : S ⟶ X` (`σ ≫ f = 𝟙 S`), with `c.Z` locally
of finite type over a field:
* **`extSectIso`**: `c.ext (σ_* H) ≅ (σ ≫ j ≫ i)_* H`;
* **`rshriekSectIso`**: `R^n c_!(σ_* H) ≅ R^n(𝟭) H`;
* **`rshriekSectIsoZero`**: `R^0 c_!(σ_* H) ≅ H`;
* **`isZero_rshriek_sect`**: `R^(n+1) c_!(σ_* H) = 0`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

variable {K : Type} [Field K] {Λ : Type} [CommRing Λ] {X S : Scheme.{0}} {f : X ⟶ S} (c : Cpt f)
  (gZ : c.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ] (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

include hσ in
theorem sect_comp_eq : ((σ ≫ c.j) ≫ c.i) ≫ c.fbar = 𝟙 S := by
  simp only [Category.assoc, c.comm, hσ]

include hσ in
theorem isClosedImmersion_sectJ : IsClosedImmersion (σ ≫ c.j) := by
  have : IsClosedImmersion ((σ ≫ c.j) ≫ c.i ≫ c.fbar) := by
    rw [show (σ ≫ c.j) ≫ c.i ≫ c.fbar = 𝟙 S by simp only [Category.assoc, c.comm, hσ]]
    infer_instance
  exact IsClosedImmersion.of_comp (σ ≫ c.j) (c.i ≫ c.fbar)

include hσ in
theorem isClosedImmersion_sectP : IsClosedImmersion ((σ ≫ c.j) ≫ c.i) :=
  haveI := isClosedImmersion_sectJ c σ hσ
  inferInstance

include gZ hσ in
/-- `j_!(σ_* H) ≅ (σ ≫ j)_* H`. -/
def lshPushSect (H : EtSh Λ S) : (lsh c.j Λ).obj ((push σ Λ).obj H) ≅ (push (σ ≫ c.j) Λ).obj H :=
  haveI := isClosedImmersion_sectJ c σ hσ
  haveI : IsIso ((lshAdj c.j Λ).counit.app ((push (σ ≫ c.j) Λ).obj H)) :=
    isIso_counit_of_closed gZ c.j _ (fun x _ hxj =>
      push_stalk_isZero_of_not_mem (Λ := Λ) (i := σ ≫ c.j) (geomPtAt x) (by
        rw [center_geomPtAt]
        rintro ⟨s, rfl⟩
        exact hxj ⟨σ s, rfl⟩) H)
  (lsh c.j Λ).mapIso ((pullPushSq (IsPullback.of_horiz_isIso_mono (CommSq.mk (by simp)) :
      IsPullback (𝟙 S) σ (σ ≫ c.j) c.j) H ≪≫ (push σ Λ).mapIso ((pullIdIso Λ S).app H)).symm) ≪≫
    (lsh c.j Λ).mapIso ((pullIsoRes c.j Λ).app _) ≪≫ asIso ((lshAdj c.j Λ).counit.app _)

include gZ hσ in
/-- **`c.ext (σ_* H) ≅ (σ ≫ j ≫ i)_* H`**. -/
def extSectIso (H : EtSh Λ S) : (c.ext Λ).obj ((push σ Λ).obj H) ≅ (push ((σ ≫ c.j) ≫ c.i) Λ).obj H :=
  (push c.i Λ).mapIso (lshPushSect c gZ σ hσ H) ≪≫ (pushCompIso Λ (σ ≫ c.j) c.i).app H

include gZ hσ in
/-- **`R^n c_!(σ_* H) ≅ R^n(𝟭) H`**. -/
def rshriekSectIso (n : ℕ) (H : EtSh Λ S) :
    (c.Rshriek Λ n).obj ((push σ Λ).obj H) ≅ ((𝟭 (EtSh Λ S)).rightDerived n).obj H :=
  haveI := isClosedImmersion_sectP c σ hσ
  ((push c.fbar Λ).rightDerived n).mapIso (extSectIso c gZ σ hσ H) ≪≫
    rightDerivedPushIso ((σ ≫ c.j) ≫ c.i) c.fbar (𝟙 S) (sect_comp_eq c σ hσ) n H ≪≫
    (rderIso (EtPBC.EtMV.pushId Λ S) n).app H

include gZ hσ in
/-- **`R^0 c_!(σ_* H) ≅ H`**. -/
def rshriekSectIsoZero (H : EtSh Λ S) : (c.Rshriek Λ 0).obj ((push σ Λ).obj H) ≅ H :=
  rshriekSectIso c gZ σ hσ 0 H ≪≫ (Functor.rightDerivedZeroIsoSelf (𝟭 (EtSh Λ S))).app H

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_FourierB_YTot =====
section

/-!
# S4-FourierB, part 4: Route Y of Laumon 1.2.2.1 (the total integral over `A^3 ⟶ A^1_z`)

`E := (A^1 ×_K A^1 ⟶ A^1)` (first factor integrated, the compactification of `NFT`), `W3 := B ×_{A^1} B`
(`B = A^1 ×_K A^1`) with `E.prod E : W3 ⟶ A^1`. With `FY G` the pull-back of `yInSh G` along the canonical
iso `W3 ≅ A^1 × B` (`bcbcIso`):
* `yInRel` : the inner `R^q` of the relative Leray along `E.baseChange pr_s` is `R^q pr_!(yInSh G)`;
* **`yTotIso`**: `R^(m+2)(W3 ⟶ A^1)_!(FY G) ≅ R^m E_!(Δ_* G)`;
* **`yTotTwo`**: `R^2(W3 ⟶ A^1)_!(FY G) ≅ G`;
* **`yTot_isZero`**: `R^n(W3 ⟶ A^1)_!(FY G) = 0` for `n ≠ 2`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1 RamanujanPetersson.FourierA
  RamanujanPetersson.EtLeray

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- The compactification `E` of `pr_s : A^1 ×_K A^1 ⟶ A^1` (the one of `NFT`). -/
abbrev cE : Cpt (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) := (A1.cpt K).baseChange (A1.toSpecK K)

end RamanujanPetersson.FourierB

end

end


