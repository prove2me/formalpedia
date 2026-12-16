-- Prove2me | Definitions.hex_0e.hex_de.Def_RPLib_FX_EtCupB_015
-- name    : RPLib_FX_EtCupB_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:36:10.512291+00:00
-- url     : https://prove2.me/theorems/0edebc23-3354-55b8-9074-ce81f17d0d12
-- title:
--   Duality for the cup pairing on the affine line, library file 015
-- statement:
--   File 015 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
--   * `S4.Def_RP_EtH2C_ChS`: S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`
--   * `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
--   * `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
import Definitions.hex_aa.hex_73.Def_RPLib_FX_EtCupB_002
import Definitions.hex_b0.hex_b6.Def_RPLib_FX_EtCupB_006
import Definitions.hex_57.hex_49.Def_RPLib_FX_EtCupB_010

/-!
# Duality for the cup pairing on the affine line, library file 015

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
* `S4.Def_RP_EtH2C_ChS`: S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`
* `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
* `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
-/

set_option autoImplicit false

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

theorem continuous_phiE_symm [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) :
    Continuous (phiE A B hAB v hPP hresB).symm := by
  have hcl : IsClosed (GamB A B hAB v : Set (Gal (GenBr.genPt B))) :=
    (isClosed_stabQ A _).preimage (continuous_phi A B hAB)
  have : CompactSpace (GamB A B hAB v) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hc : Continuous (phiE A B hAB v hPP hresB).toEquiv :=
    continuous_induced_rng.2 ((continuous_phi A B hAB).comp continuous_subtype_val)
  exact (hc.homeoOfEquivCompactToT2).symm.continuous

/-- **FL (e), chart step**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stab QA, (j* G')_η̄)`. -/
theorem exists_inj_chart [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal)
    {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A)) (G' : EtSh Λ U) :
    ∃ F : H1 (galRep Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
        (GenBr.genPt B)) (GamB A B hAB v) →
      H1 (galRep Λ ((push jI Λ).obj G') (GenBr.genPt A)) (stabQ A (IStab.QA A B hAB v)),
      Function.Injective F := by
  obtain ⟨T, hT⟩ := IStk.exists_stalkTr A B hAB jI G'
  have hT' : ∀ (σ : GamB A B hAB v) m, T (galRep Λ _ (GenBr.genPt B) σ m) =
      galRep Λ _ (GenBr.genPt A) (phiE A B hAB v hPP hresB σ) (T m) := fun σ m => hT σ m
  exact exists_inj_H1 _ _ _ _ (phiE A B hAB v hPP hresB) T hT'
    (exists_z1_of_equiv _ _ _ _ (phiE A B hAB v hPP hresB) (continuous_phiE_symm A B hAB v hPP hresB) T hT')

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ChS =====
section

/-!
# S4-EtH2-C FL (d)+(e) on one chart: a separating map on sections of `jI_* S.X₃`

`(B, v)` an etale chart of `A¹ = Spec k[X]` over a closed point `t`. Given, for every prime `Q` over `t`, an
injection of `H¹(stab Q, (jI_* S.X₁)_η̄)` into a fixed `T`, **`exists_sep_chart`** gives `Ψ : Γ(B, jI_* S.X₃) → T`
such that `Ψ z = Ψ z'` makes the germ of `z - z'` at `v` liftable through `jI_* S.g`
(`exists_phiB` on the chart, `exists_inj_chart`, then the base injection).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL (d)+(e), one chart**: a map `Ψ : Γ(B, jI_* S.X₃) → T` whose fibres have liftable difference germs. -/
theorem exists_sep_chart (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact)
    (hG : IsLisse Λ S.X₁) {T : Type}
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime],
      Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = t.asIdeal →
      ∃ F : H1 (galRep Λ ((push jI Λ).obj S.X₁) (GenBr.genPt k[X])) (stabQ k[X] Q) → T, Function.Injective F)
    (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂)
    (v : Spec (CommRingCat.of B)) (hv : chMap k B v = t) :
    ∃ Ψ : ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) → T,
      ∀ z z', Ψ z = Ψ z' → ∃ y,
        (((geomPtAt v).stalkF Λ).map ((res (LT.specEt k[X] B).hom Λ).map ((push jI Λ).map S.g))).hom y =
          GGerm.gg (geomPtAt v) ((res (LT.specEt k[X] B).hom Λ).obj ((push jI Λ).obj S.X₃))
            (EtFinite.resSec _ (LT.specEt k[X] B) (z - z')) := by
  have hAB := algebraMap_injective k B
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hvc : IsClosed ({v} : Set (Spec (CommRingCat.of B))) :=
    Cech.isClosed_pt (T := LT.specEt k[X] B) v (by
      rw [show (LT.specEt k[X] B).hom v = t from hv]
      exact ht)
  have hmax : v.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mp hvc
  have hresB : ∀ c : B, ∃ a : k[X], c - algebraMap k[X] B a ∈ v.asIdeal := by
    intro c
    let := Ideal.Quotient.field v.asIdeal
    have : Module.Finite k (B ⧸ v.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ v.asIdeal)
    obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ v.asIdeal)).2
      (Ideal.Quotient.mk v.asIdeal c)
    refine ⟨algebraMap k k[X] c0, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← IsScalarTower.algebraMap_apply k k[X] B,
      Ideal.Quotient.mk_algebraMap, hc0, sub_self]
  have : Etale (gM k[X] B) := etale_chMap k B
  have : Nonempty (pullback (chMap k B) jI : Scheme.{0}) := by
    obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter
      (chMap k B).isOpenMap.isOpen_range jI.isOpenEmbedding.isOpen_range ⟨_, v, rfl⟩
      (Set.range_nonempty _)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
    exact ⟨z⟩
  obtain ⟨Φ, hΦ⟩ := exists_phiB k B v hvc (pullback.fst (chMap k B) jI)
    (S.map (res (pullback.snd (chMap k B) jI) Λ)) (hS.map_of_exact _) (PushBC.isLisse_res _ hG)
    (GamB k[X] B hAB v) (II_le_GamB k[X] B hAB v)
  obtain ⟨F₁, hF₁⟩ := exists_inj_chart k[X] B hAB v (fun b => GenPt.PP_res k B v hvc b) hresB jI S.X₁
  obtain ⟨F₂, hF₂⟩ := hK (IStab.QA k[X] B hAB v) (by
    rw [IStab.QA_comap]
    exact congrArg PrimeSpectrum.asIdeal hv)
  let q : ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) →
      ((push (pullback.fst (chMap k B) jI) Λ).obj (S.map (res (pullback.snd (chMap k B) jI) Λ)).X₃).obj.obj
        (op (etId _)) := fun z =>
    (((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃).hom.app (op (etId _))).hom
      (EtFinite.resSec _ (LT.specEt k[X] B) z)
  have hq : ∀ z z', q (z - z') = q z - q z' := fun z z' => by
    simp only [q, EtFinite.resSec, map_sub]
    exact map_sub _ _ _
  refine ⟨fun z => F₂ (F₁ (Φ (PtSec.ofSec (q z)))), fun z z' h => ?_⟩
  obtain ⟨y, hy⟩ := hΦ _ _ (hF₁ (hF₂ h))
  refine exists_pre_of_natIso _ (PushBC.pushResBC (chMap k B) jI Λ) S.g _ ⟨y, hy.trans ?_⟩
  have e1 : (((geomPtAt v).stalkF Λ).map ((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃)).hom
      (GGerm.gg (geomPtAt v) ((res (LT.specEt k[X] B).hom Λ).obj ((push jI Λ).obj S.X₃))
        (EtFinite.resSec _ (LT.specEt k[X] B) (z - z'))) =
      GGerm.gg (geomPtAt v) _ (q (z - z')) :=
    GGerm.map_gg (geomPtAt v) ((PushBC.pushResBC (chMap k B) jI Λ).hom.app S.X₃)
      (EtFinite.resSec _ (LT.specEt k[X] B) (z - z'))
  refine Eq.trans ?_ e1.symm
  rw [Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply, ← gg_eq_ofSec, ← gg_eq_ofSec, hq]
  unfold GGerm.gg
  exact (map_sub _ _ _).symm

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Cmn =====
section

/-!
# S4-EtH2-C FL (b): finitely many germs on one common chart

* `exists_common`: finitely many objects of a cofiltered category have a common lower bound;
* **`exists_sep_germs`**: for finitely many germs `x i` at a closed point `t` of `A¹` of `jI_* S.X₃`, a map
  `f : ι → T` with `f i = f j → x i - x j ∈ range (jI_* S.g)_t` (common chart via `GenPt.exists_chart_lift`,
  then `exists_sep_chart` and `germ_mem_range`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL (b)**: finitely many germs of `jI_* S.X₃` at `t` are separated modulo `range (jI_* S.g)_t` by a map
to `T`. -/
theorem exists_sep_germs (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact)
    (hG : IsLisse Λ S.X₁) {T : Type}
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime],
      Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = t.asIdeal →
      ∃ F : H1 (galRep Λ ((push jI Λ).obj S.X₁) (GenBr.genPt k[X])) (stabQ k[X] Q) → T, Function.Injective F)
    {ι : Type} [Finite ι] (x : ι → ((geomPtAt t).stalkF Λ).obj ((push jI Λ).obj S.X₃)) :
    ∃ f : ι → T, ∀ i j, f i = f j →
      ∃ y, (((geomPtAt t).stalkF Λ).map ((push jI Λ).map S.g)).hom y = x i - x j := by
  have hrep : ∀ i, ∃ (W : (A1 k).Etale) (a : (geomPtAt t).point.fiber.obj W)
      (z : ((push jI Λ).obj S.X₃).obj.obj (op W)),
      ((geomPtAt t).point.toPresheafFiber W a ((push jI Λ).obj S.X₃).obj).hom z = x i := fun i => by
    obtain ⟨W, a, z, hz⟩ := (geomPtAt t).point.toPresheafFiber_jointly_surjective (x i)
    exact ⟨W, a, z, hz⟩
  choose W a z hz using hrep
  obtain ⟨E, hE⟩ := exists_common (fun i => (geomPtAt t).point.fiber.elementsMk (W i) (a i))
  let g : ∀ i, E ⟶ (geomPtAt t).point.fiber.elementsMk (W i) (a i) := fun i => (hE i).some
  obtain ⟨B, _, _, _, Fm, a', hFa, huniq⟩ := GenPt.exists_chart_lift (A := k[X]) (t := t) E.1 E.2
  obtain ⟨v, hv, hva⟩ : ∃ v : Spec (CommRingCat.of B), chMap k B v = t ∧ Cech.fpt t a' = v :=
    ⟨_, Cech.fib_over t a', rfl⟩
  subst hv
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨v⟩
  have : IsDedekindDomain B := isDedekindDomain_of_uniq k B huniq
  obtain ⟨Ψ, hΨ⟩ := exists_sep_chart k _ ht jI S hS hG hK B huniq v rfl
  let z' : ι → ((push jI Λ).obj S.X₃).obj.obj (op (LT.specEt k[X] B)) := fun i =>
    (((push jI Λ).obj S.X₃).obj.map (Fm ≫ (g i).1).op).hom (z i)
  have hz' : ∀ i, ((geomPtAt (chMap k B v)).point.toPresheafFiber (LT.specEt k[X] B) a'
      ((push jI Λ).obj S.X₃).obj).hom (z' i) = x i := by
    intro i
    have ha : (geomPtAt (chMap k B v)).point.fiber.map (Fm ≫ (g i).1) a' = a i := by
      rw [Functor.map_comp, types_comp_apply, hFa]
      exact (g i).2
    have hw := congrArg (fun f => ModuleCat.Hom.hom f (z i))
      ((geomPtAt (chMap k B v)).point.toPresheafFiber_w (Fm ≫ (g i).1) a' ((push jI Λ).obj S.X₃).obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
    rw [← hz i, ← ha, ← hw]
  refine ⟨fun i => Ψ (z' i), fun i j h => ?_⟩
  have : Etale (LT.specEt k[X] B).hom := (LT.specEt k[X] B).prop
  have : Subsingleton (Gal ((LT.specEt k[X] B).hom v)) := CurveHn.gal_closed k k[X] (chMap k B v) ht
  obtain ⟨y, hy⟩ := germ_mem_range ((push jI Λ).map S.g) (LT.specEt k[X] B) v a' hva (z' i - z' j)
    (hΨ _ _ h)
  refine ⟨y, hy.trans ?_⟩
  rw [map_sub]
  exact congrArg₂ (· - ·) (hz' i) (hz' j)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_FL =====
section

/-!
# S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`

`j = chartA1 k`. If for every prime `Q` over `t∞` the group `H¹(stab Q, (j∞* G|U∞)_η̄)` injects into a finite `T`,
then **`card_R1_le`**: `Nat.card (Λ_{P¹} ⟶ R¹ j_* G) ≤ Nat.card T`.
Proof: germs at `∞` (`R1_hom_eq_zero`), lifted to `(j_* (I/G))_∞`, moved to the `∞`-chart (`stkBC`), separated by
`exists_sep_germs`, and pulled back along `stkBC_natural`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **FL**: `Γ(P¹, R¹ j_* G)` is finite with `|Γ(P¹, R¹ j_* G)| ≤ |T|` when every `H¹(stab Q, (j∞* G|U∞)_η̄)` (`Q` over `t∞`) injects into `T`. -/
theorem card_R1_le (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {T : Type} [Finite T]
    (hK : ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime], OverInf k Q →
      ∃ F : H1 (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X])) (stabQ k[X] Q) →
        T, Function.Injective F) :
    Finite (unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ∧
      Nat.card (unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ≤ Nat.card T := by
  refine card_le_of_finset fun s => ?_
  have hx : PushBC.p1Chart k (P1.infPt k) (tInf k) = P1.infPt k := PushBC.p1Chart_p1Pt k _
  let r : s → ((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).obj
      (LerayG.R1 (push (chartA1 k) Λ) G) := fun b =>
    (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map b.1).hom (oneStalk Λ _)
  have hsurj : Function.Surjective (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
      (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).hom :=
    (ModuleCat.epi_iff_surjective _).1 (Functor.map_epi _ _)
  choose y hy using fun b : s => hsurj (r b)
  let x : s → ((geomPtAt (tInf k)).stalkF Λ).obj
      ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj (LerayG.Qt G))) := fun b =>
    (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom (y b)
  let e := s.equivFin
  obtain ⟨f', hf'⟩ := exists_sep_germs k (tInf k) (isClosed_tInf k) (jInf k) ((injPres G).map (res (sInf k) Λ))
    ((injPres_shortExact G).map_of_exact _) (PushBC.isLisse_res _ hG) (fun Q _ hQ => hK Q hQ)
    (fun i : Fin s.card => x (e.symm i))
  let f : s → T := fun b => f' (e b)
  have hf : ∀ b b', f b = f b' → ∃ w, (((geomPtAt (tInf k)).stalkF Λ).map
      ((push (jInf k) Λ).map ((injPres G).map (res (sInf k) Λ)).g)).hom w = x b - x b' := fun b b' h => by
    obtain ⟨w, hw⟩ := hf' _ _ h
    refine ⟨w, hw.trans ?_⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  have hinj : Function.Injective f := by
    intro b b' hbb
    obtain ⟨w, hw⟩ := hf b b' hbb
    have e1 : (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).hom.hom
        ((PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv.hom w) =
          w := by
      exact (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv_hom_id_apply w
    have h1 : (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
        (LerayG.pushπ (push (chartA1 k) Λ) G)).hom
        ((PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (Injective.under G) (tInf k)).inv.hom w) =
          y b - y b' := by
      apply (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).toLinearEquiv.injective
      show (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom _ =
        (PushBC.stkBC (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) Λ (LerayG.Qt G) (tInf k)).hom.hom _
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, SpNat.stkBC_natural, ModuleCat.hom_comp,
        LinearMap.comp_apply, e1, map_sub]
      exact hw
    have h2 : r b - r b' = 0 := by
      rw [← hy b, ← hy b', ← map_sub, ← h1]
      show ((((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
          (LerayG.pushπ (push (chartA1 k) Λ) G)) ≫
        (((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map
          (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G)))).hom _ = 0
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    have h3 : ((geomPtAt (PushBC.p1Chart k (P1.infPt k) (tInf k))).stalkF Λ).map (b.1 - b'.1) = 0 := by
      rw [Functor.map_sub, sub_eq_zero]
      exact stalk_unitSh_hom_ext Λ _ (sub_eq_zero.1 h2)
    rw [hx] at h3
    exact Subtype.ext (sub_eq_zero.1 (R1_hom_eq_zero k G _ h3))
  calc s.card = Nat.card s := (Nat.card_eq_finsetCard s).symm
    _ ≤ Nat.card T := Nat.card_le_card_of_injective f hinj

end RamanujanPetersson.EtH2C

end

end


