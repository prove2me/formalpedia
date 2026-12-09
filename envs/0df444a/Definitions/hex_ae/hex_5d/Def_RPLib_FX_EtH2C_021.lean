-- Prove2me | Definitions.hex_ae.hex_5d.Def_RPLib_FX_EtH2C_021
-- name    : RPLib_FX_EtH2C_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:17:06.54974+00:00
-- url     : https://prove2.me/theorems/ae5d8883-065c-57e4-8010-84658bc81fcc
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 021
-- statement:
--   File 021 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_81.hex_e3.Def_RPLib_FX_EtH2C_018

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 021

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

theorem stalkEquivGen_val (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (x : stalk Λ ((push j Λ).obj G) s) :
    (stalkEquivGen j G hG s hs x : stalk Λ G (GenBr.genPt A)) = (spHom j s hs G).hom x :=
  rfl

end P1

end RamanujanPetersson.EtCompact.SpNat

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

end Restr

section Sec

end Sec

section Chain

end Chain

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **The specialization map on global germs**: `κ_F (gg s F z) = gg (j η) F z`. -/
theorem spHom'_gg (F : EtSh Λ (P1 k)) (z : F.obj.obj (op (etId (P1 k)))) :
    (resTrIso j (GenBr.genPt A) Λ F).hom.hom ((spHom' j s hs ((res j Λ).obj F)).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))) =
    gg (geomPtAt (j (GenBr.genPt A))) F z := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have hA := map_gg (geomPtAt s) ((resAdj j Λ).unit.app F) z
  have hB := eqToHom_gg ((push j Λ).obj ((res j Λ).obj F)) (p1Chart_p1Pt k s).symm
    ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hC := resTrIso_inv_gg (p1Chart k s) (p1Pt k s) ((push j Λ).obj ((res j Λ).obj F))
    (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))) ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z)
  have hD := map_gg (geomPtAt (p1Pt k s)) ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))
    ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
      ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))
  have hW : ((((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F)).hom.app (op (etId (A1 k)))).hom
      ((((push j Λ).obj ((res j Λ).obj F)).obj.map (toId ((etComp (p1Chart k s)).obj (etId (A1 k)))).op).hom
        ((((resAdj j Λ).unit.app F).hom.app (op (etId (P1 k)))).hom z))) =
      (F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z :=
    restr3 F z ((etComp j).map (𝟙 ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k))))))
      ((etComp j).map ((etBC (p1Chart k s) j).inv.app (etId (A1 k))))
      ((etComp j).map ((etPull j).map (toId ((etComp (p1Chart k s)).obj (etId (A1 k))))))
      ((etCompAdj j).counit.app (etId (P1 k))) (toId _)
  have hE := sheafFiber_gg (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))
    ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))
    ((F.obj.map (toId ((etComp j).obj ((etComp (pullback.snd (p1Chart k s) j)).obj
        ((etPull (pullback.fst (p1Chart k s) j)).obj (etId (A1 k)))))).op).hom z)
  have hF := genIso_gg (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) j F z
    (toId _) (toId ((etComp j).obj (etId (Spec (CommRingCat.of A)))))
  have hG := resTrIso_gg j (GenBr.genPt A) F (toId ((etComp j).obj (etId (Spec (CommRingCat.of A))))) z
  show (resTrIso j (GenBr.genPt A) Λ F).hom.hom
      ((genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ
          ((res j Λ).obj F)).hom.hom
        (((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
          (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
            ((push (pullback.fst (p1Chart k s) j) Λ).obj
              ((res (pullback.snd (p1Chart k s) j) Λ).obj ((res j Λ).obj F)))).hom
          ((((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app ((res j Λ).obj F))).hom
            ((resTrIso (p1Chart k s) (p1Pt k s) Λ ((push j Λ).obj ((res j Λ).obj F))).inv.hom
              ((eqToHom (congrArg (stalk Λ ((push j Λ).obj ((res j Λ).obj F))) (p1Chart_p1Pt k s).symm)).hom
                ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app F)).hom (gg (geomPtAt s) F z))))))) = _
  exact (congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ ((congrArg _ hA).trans hB)).trans
    hC)).trans (hD.trans (congrArg _ hW)))).trans hE)).trans hF)).trans hG

/-- **`spOne`: the specialization map sends `1` to `1`**: `κ (1_s̄) = 1_{j η̄}` for the constant sheaf `Λ` on `P¹`. -/
theorem spOne :
    (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).hom.hom
      ((spHom' j s hs ((res j Λ).obj (unitSh Λ (P1 k)))).hom
        ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ s))) =
      oneStalk Λ (j (GenBr.genPt A)) := by
  rw [oneStalk_gg s, oneStalk_gg (j (GenBr.genPt A))]
  exact spHom'_gg j s hs (unitSh Λ (P1 k)) _

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_EtH2C_KAr =====
section

/-!
# S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`

For the cone complex of `S4-PD` (`cx1 (c, b) = (c|_{Γ ⊓ I s} - d b_s)_s`, `H2K = Π_s Z¹(Γ ⊓ I s) / range cx1`):
* `bdB`: the coboundaries `Π_s B¹(Γ ⊓ I s)`; `H1K := Π_s Z¹(Γ ⊓ I s) / bdB` (local `H¹`'s);
* `resK : Z¹(Γ) → H1K`, with kernel the parabolic cocycles (`ker_resK`);
* **`card_H1K`**: `Nat.card H1K = Nat.card H2K * Nat.card (H¹ / H¹_par)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem map_range_cx1 :
    (LinearMap.range (cx1 ρ Γ I hρ)).map (bdB ρ Γ I hρ).mkQ = LinearMap.range (resK ρ Γ I hρ) := by
  rw [range_cx1, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, resK, LinearMap.range_comp]

theorem bdB_le : bdB ρ Γ I hρ ≤ LinearMap.range (cx1 ρ Γ I hρ) := by
  rw [range_cx1]
  exact le_sup_left

/-- `H2K ≃ H1K / range resK`. -/
def h2KEquiv : H2K ρ Γ I hρ ≃ₗ[k] H1K ρ Γ I hρ ⧸ LinearMap.range (resK ρ Γ I hρ) :=
  ((Submodule.quotientQuotientEquivQuotient _ _ (bdB_le ρ Γ I hρ)).symm).trans
    (Submodule.quotEquivOfEq _ _ (map_range_cx1 ρ Γ I hρ))

end

end RamanujanPetersson.EtH2C


end

-- ===== S4.Def_RP_EtH2C_H2KCj =====
section

/-!
# S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family

* For `γ : S → Γ` and families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ`: `cnjS` (`Γ ⊓ J s → Γ ⊓ I s`),
  `z1Cnj` (`c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`), `cnjP` (`(c, b) ↦ (c, ρ γ_s b_s - c γ_s)`), `piCnj_cx1` and
  **`h2KCnj : H2K ρ Γ I →ₗ H2K ρ Γ J`**, **`h2KCnj_bijective`**.
* For `σ : S' ≃ S`: **`h2KRe : H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Cnj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

theorem continuous_cnjS (s : S) : Continuous (cnjS Γ γ I J hJ s) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun h : (Γ ⊓ J s : Subgroup G) =>
    (((γ s : G)⁻¹ * (h : G)) * (γ s : G))
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

end Cnj

section Re

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

variable (t : T.obj (ModuleCat.of Λ Λ))

theorem iota_natural {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (m : M) :
    T.map g (T.iota t M m) = T.iota t N (g.hom m) := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) ≫ g =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ N (g.hom m)) := by
    ext
    simp
  rw [iota, iota, ← map_comp, h]

/-- `ι_M` as a `Λ`-linear map. -/
def iotaL (M : ModuleCat.{0} Λ) : M →ₗ[Λ] T.obj M where
  toFun := T.iota t M
  map_add' m m' := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M (m + m')) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) + ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m') := by
      ext
      simp
    rw [iota, h, map_add]
    rfl
  map_smul' r m := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M (r • m)) =
        r • ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) := by
      ext
      simp
    rw [iota, h, map_smul]
    rfl

theorem iotaL_apply (M : ModuleCat.{0} Λ) (m : M) : T.iotaL t M m = T.iota t M m := rfl

theorem iota_one_eq (r : Λ) : T.iota t (ModuleCat.of Λ Λ) r = r • t := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Λ r) = r • 𝟙 (ModuleCat.of Λ Λ) := by
    ext
    simp
  rw [iota, h, map_smul, map_id]

theorem eq_iota_tr (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (z : T.obj (ModuleCat.of Λ Λ)) :
    z = T.iota (tr.symm 1) (ModuleCat.of Λ Λ) (tr z) := by
  rw [iota_one_eq, ← tr.symm.map_smul, smul_eq_mul, mul_one, tr.symm_apply_apply]

section Free

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcFn =====
section

/-!
# S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves

* `CohFun Λ C`: a `Λ`-linear functor `C → Mod_Λ` (on objects `obj`, on maps `map`) that is right exact on short
  exact sequences (`surj`, `exact`). Example: `H^n_c` with `H^{n+1}_c = 0` (`Def_RP_EtH2C_HcCo`).
* `CohFun.toHcFun T Φ`: `T ∘ Φ : Mod_Λ → Mod_Λ` is an `HcFun` for an exact `Λ`-linear `Φ`.
* The constant-sheaf functor is `Λ`-linear and exact; `cS k Λ` on `A¹_k`.
All proofs are abstract (no `H_c` types), which keeps kernel checking cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLin

universe u v w

namespace CohFun

variable {Λ : Type} [CommRing Λ] {C : Type w} [Category.{v} C] [Abelian C] [Linear Λ C] (T : CohFun Λ C)

/-- **`T ∘ Φ`** for an exact `Λ`-linear `Φ : Mod_Λ ⥤ C` is an `HcFun`. -/
def toHcFun (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] : HcFun Λ where
  obj M := T.obj (Φ.obj M)
  map g := T.map (Φ.map g)
  map_id M x := by rw [Φ.map_id]; exact T.map_id _ x
  map_comp f g x := by rw [Φ.map_comp]; exact T.map_comp _ _ x
  map_add f g x := by rw [Φ.map_add]; exact T.map_add _ _ x
  map_smul r f x := by rw [CategoryTheory.Functor.map_smul]; exact T.map_smul r _ x
  surj g hg := T.surj ((LinearMap.shortExact_shortComplexKer hg).map_of_exact Φ)
  exact g hg y hy := T.exact ((LinearMap.shortExact_shortComplexKer hg).map_of_exact Φ) y hy

theorem toHcFun_obj (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] (M : ModuleCat.{0} Λ) : (T.toHcFun Φ).obj M = T.obj (Φ.obj M) := rfl

theorem toHcFun_map (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : (T.toHcFun Φ).obj M) :
    (T.toHcFun Φ).map g x = T.map (Φ.map g) x := rfl

end CohFun

section Gen

end Gen

section A1

end A1

end RamanujanPetersson.EtH2C

end

end


