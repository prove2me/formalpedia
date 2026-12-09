-- Prove2me | Definitions.hex_95.hex_e5.Def_RPLib_FX_Lisse2D_037
-- name    : RPLib_FX_Lisse2D_037
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:07:35.793632+00:00
-- url     : https://prove2.me/theorems/95e53e9c-ec4e-510c-a780-1fe46f5ed5dd
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 037
-- statement:
--   File 037 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
--   * `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
--   * `S4.Def_RP_JacLaw_ShrinkC`: S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`
--   * `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
--   * `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
--   * `S4.Def_RP_JacSymB_GenInt`: S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)
--   * `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
--   * `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 037

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
* `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
* `S4.Def_RP_JacLaw_ShrinkC`: S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`
* `S4.Def_RP_JacComplete_CommH`: The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)
* `S4.Def_RP_JacComplete_PicT`: The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)
* `S4.Def_RP_JacSymB_GenInt`: S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)
* `S4.Def_RP_JacFrob_TanP`: S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)
* `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- `h0Eval` with values in the Galois invariants. -/
def h0EvalInv (G : EtSh Λ X) (x : X) : H Λ G 0 →+ (galRep Λ G x).invariants where
  toFun α := ⟨h0Eval Λ G x α, h0Eval_mem Λ G x α⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' α β := Subtype.ext (map_add _ α β)

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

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

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_self (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    orbFun x0 G b m b = m := by
  have h := orbFun_val hst 1
  rw [galAct_one, map_one] at h
  exact h

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

end Span

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- The image of the specialized unit lift: `(j^* g)_η̄ (spHom' (unit_s w₁)) = γ` when `g_s̄ w₁ = 1`. -/
theorem img_spHom' {E : EtSh Λ (P1 k)} (g : E ⟶ unitSh Λ (P1 k)) (w1 : stalk Λ E s)
    (hw1 : (((geomPtAt s).stalkF Λ).map g).hom w1 = oneStalk Λ s) :
    (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g)).hom ((spHom' j s hs ((res j Λ).obj E)).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1)) =
      (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (GenBr.genPt A))) := by
  have nat := congrArg (fun φ => ModuleCat.Hom.hom φ ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1))
    (spHom'_natural j s hs ((res j Λ).map g))
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ w1)
    (((geomPtAt s).stalkF Λ).map_comp g ((resAdj j Λ).unit.app (unitSh Λ (P1 k))))
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ w1)
    (((geomPtAt s).stalkF Λ).map_comp ((resAdj j Λ).unit.app E) ((push j Λ).map ((res j Λ).map g)))
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt s).stalkF Λ).map φ) w1) ((resAdj j Λ).unit.naturality g)
  have un : (((geomPtAt s).stalkF Λ).map ((push j Λ).map ((res j Λ).map g))).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1) =
      (((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ s) :=
    ((h2.symm.trans h3.symm).trans h1).trans (congrArg _ hw1)
  have one := spOne j s hs (Λ := Λ)
  refine nat.symm.trans ((congrArg (spHom' j s hs ((res j Λ).obj (unitSh Λ (P1 k)))).hom un).trans ?_)
  rw [← one]
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ _)
    (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).hom_inv_id).symm

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem prod_inc (c : Fin g → B) : ∏ i, inc i (c i) = (PiTensorProduct.tprod k c : XPow k B g) := by
  simp only [inc, PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  exact Finset.univ_prod_mulSingle c

@[simp] theorem xMap_tprod (f : B →ₐ[k] B') (b : Fin g → B) :
    xMap f (PiTensorProduct.tprod k b) = PiTensorProduct.tprod k (fun i => f (b i)) := by
  rw [xMap, liftFam_tprod, ← prod_inc]
  rfl

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Noeth =====
section

/-!
# S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`

`X^g` and `Sym^g X` are of finite type over `k` (Artin-Tate for the invariants), `X^g` is a finite `Sym^g X`-module,
`Sym^g X` is Noetherian, `symMap` is functorial, and the kernel of a `k`-point of a ring `≃ₐ` a polynomial ring in `g`
variables is generated by `g` elements.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Comp

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {B'' : Type*} [CommRing B''] [Algebra k B''] {g : ℕ}

theorem finiteType_xPow [Algebra.FiniteType k B] : Algebra.FiniteType k (XPow k B g) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  refine ⟨⟨Finset.univ.biUnion (fun i : Fin g => s.image (inc i)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    refine Subalgebra.smul_mem _ ?_ r
    rw [← prod_inc]
    refine prod_mem fun i _ => ?_
    have hb : b i ∈ Algebra.adjoin k (s : Set B) := hs ▸ Algebra.mem_top
    have h1 : inc i (b i) ∈ (Algebra.adjoin k (s : Set B)).map (inc i) := Subalgebra.mem_map.2 ⟨b i, hb, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    refine Algebra.adjoin_mono ?_ h1
    rintro y ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩
  | add x y hx hy => exact add_mem hx hy

end Comp

section Noeth

end Noeth

section Point

end Point

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_SymLoc =====
section

/-!
# S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)

If `B → B'` is injective and `B' = B[1/w]`, then `Sym^g B' = (Sym^g B)[1/N w]` with `N w = ∏_l w_l` (over a field `k`).
So the chart maps `Spec Sym^g B_A' → Spec Sym^g B_A` are open immersions.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section SymLoc

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem secMap_xMap (f : B →ₐ[k] B') (s : B' →ₗ[k] B) (hs : ∀ b, s (f b) = b) (x : XPow k B g) :
    secMap s (xMap f x) = x := by
  change ((secMap s).comp (xMap f).toLinearMap) x = (LinearMap.id : XPow k B g →ₗ[k] XPow k B g) x
  congr 1
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro b
  simp [secMap, PiTensorProduct.map_tprod, hs]

theorem xMap_injective (f : B →ₐ[k] B') (hf : Function.Injective f) : Function.Injective (xMap (g := g) f) := by
  obtain ⟨s, hs⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (by exact hf))
  have hs' : ∀ b, s (f b) = b := fun b => by simpa using LinearMap.congr_fun hs b
  intro x y hxy
  rw [← secMap_xMap f s hs' x, hxy, secMap_xMap f s hs' y]

end SymLoc

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_ShrinkC =====
section

/-!
# S4-JacLaw, file O10d-3: the `AffChunk` on `S[1/u0]`

`PreChunk.toAff`: the birational law of a `PreChunk K S`, base-changed to `R = S[1/u0]`, is an `AffChunk K R`
(`ω' = e·num(μ u0)` with `e = t1 t2`, `ωΦ = num(ρ u0)`, `ωΨ = num(λ u0)`); `PreChunk.toStrict'` is its strict chunk.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

namespace PreChunk

variable {K : Type u} [Field K] [IsAlgClosed K] {S : Type u} [CommRing S] [Algebra K S]
  [Algebra.FiniteType K S] (P : PreChunk K S)

variable [IsDomain S]

/-- The algebraic chunk data on `S[1/u0]`. -/
noncomputable def toAff : AffChunk K (Localization.Away P.u0) where
  ω := extW P.u0 (P.t1 * P.t2) P.μ
  μ := extN P.u0 (P.t1 * P.t2) P.μ
  ωΦ := extW P.u0 1 P.ρ
  gΦ := phiS (extN P.u0 1 P.ρ)
  Φ1 x := by
    have e : x (phiS (extN P.u0 (P.t1 * P.t2) P.μ) (extW P.u0 1 P.ρ)) =
        (x.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (phiS P.μ (numA (P.ρ P.u0))) := by
      change x (((phiS (extN P.u0 (P.t1 * P.t2) P.μ)).comp (jj K P.u0)) (1 * numA (P.ρ P.u0))) = _
      rw [phiS_ext, one_mul]; rfl
    rw [e]
    exact P.phi1 _ (P.t12_left x) P.u0 (extK_uR P.u0 (P.t1 * P.t2) P.μ x)
  Φ3 x y h := by
    refine jj_ext P.u0 ?_
    rw [← extK_phi P.u0 1 P.ρ y, ← extK_base P.u0 (P.t1 * P.t2) P.μ x]
    exact P.phi3 _ _ (by rw [extK_base P.u0 1 P.ρ y, h, extK_phi P.u0 (P.t1 * P.t2) P.μ x])
  Φ4 y x h := by
    refine jj_ext P.u0 ?_
    rw [← extK_phi P.u0 (P.t1 * P.t2) P.μ x, ← extK_base P.u0 1 P.ρ y]
    exact P.phi4 _ _ (by rw [extK_base P.u0 (P.t1 * P.t2) P.μ x, h, extK_phi P.u0 1 P.ρ y])
  ωΨ := extW P.u0 1 P.la
  gΨ := psiS (extN P.u0 1 P.la)
  Ψ1 x := by
    have e : x (psiS (extN P.u0 (P.t1 * P.t2) P.μ) (extW P.u0 1 P.la)) =
        (x.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (psiS P.μ (numA (P.la P.u0))) := by
      change x (((psiS (extN P.u0 (P.t1 * P.t2) P.μ)).comp (jj K P.u0)) (1 * numA (P.la P.u0))) = _
      rw [psiS_ext, one_mul]; rfl
    rw [e]
    exact P.psi1 _ (P.t12_right x) P.u0 (extK_uL P.u0 (P.t1 * P.t2) P.μ x)
  Ψ3 x y h := by
    refine jj_ext P.u0 ?_
    rw [← extK_psi P.u0 1 P.la y, ← extK_base P.u0 (P.t1 * P.t2) P.μ x]
    exact P.psi3 _ _ (by rw [extK_base P.u0 1 P.la y, h, extK_psi P.u0 (P.t1 * P.t2) P.μ x])
  Ψ4 y x h := by
    refine jj_ext P.u0 ?_
    rw [← extK_psi P.u0 (P.t1 * P.t2) P.μ x, ← extK_base P.u0 1 P.la y]
    exact P.psi4 _ _ (by rw [extK_base P.u0 (P.t1 * P.t2) P.μ x, h, extK_psi P.u0 1 P.la y])
  fibL a := by
    have ha : (a.comp (awayι P.u0)) P.u0 ≠ 0 := baseAway_ne P.u0 a
    obtain ⟨b, hb, hab⟩ := P.fibL_S _ ha
    obtain ⟨y, hy, -⟩ := exists_ext_pt P.u0 (P.t1 * P.t2) P.μ _ b ha hb hab
    exact ⟨y, away_algHom_ext hy⟩
  fibR b := by
    have hb : (b.comp (awayι P.u0)) P.u0 ≠ 0 := baseAway_ne P.u0 b
    obtain ⟨a, ha, hab⟩ := P.fibR_S _ hb
    obtain ⟨y, -, hy⟩ := exists_ext_pt P.u0 (P.t1 * P.t2) P.μ a _ ha hb hab
    exact ⟨y, away_algHom_ext hy⟩
  assoc x₁ x₂ x₃ x₄ e₁ e₂ e₃ e₄ e₅ := by
    refine away_algHom_ext ?_
    rw [← extK_nu P.u0 (P.t1 * P.t2) P.μ x₃, ← extK_nu P.u0 (P.t1 * P.t2) P.μ x₄]
    refine P.assoc (x₁.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (x₂.comp (extK P.u0 (P.t1 * P.t2) P.μ)) _ _
      ?_ ?_ ?_ ?_ ?_
    · rw [extK_pR, extK_pL, e₁]
    · rw [extK_pL, e₂, extK_nu]
    · rw [extK_pR, extK_pR, e₃]
    · rw [extK_pL, extK_pL, e₄]
    · rw [extK_pR, e₅, extK_nu]

/-- The strict group chunk on `Spec S[1/u0]` defined by a `PreChunk`. -/
noncomputable def toStrict' : StrictChunk (k := K) (sR K (Localization.Away P.u0)) := P.toAff.toStrict

end PreChunk

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_CommH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommH` (L22: the chunk group is commutative)

* `ChunkComm C`: the law of a strict group chunk is commutative at closed points, `m(a,b) = m(b,a)`.
* `lamB_eq_rhoB`, `H_comm_of_chunkComm`: then `λ_a = ρ_a` for every closed `a`, so the generators of `H` are central
  (every element of `H` commutes with every right translation, `H_comm_rhoB`) and `H` is commutative.
* `AffComm`, `chunkComm_toStrict`: commutativity of algebraic chunk data (`AffChunk`) at `K`-points passes to the
  strict chunk `toStrict`; `PreComm`, `affComm_toAff`: and from a `PreChunk` to its shrunken `toAff`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

end Aff

section Pre

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S]

variable [IsAlgClosed K] [Algebra.FiniteType K S] [IsDomain S]

theorem affComm_toAff (P : PreChunk K S) (hc : PreComm P) : AffComm P.toAff := by
  show ∀ x x' : Localization.Away (extW P.u0 (P.t1 * P.t2) P.μ) →ₐ[K] K, pL x' = pR x → pR x' = pL x →
    x.comp (extN P.u0 (P.t1 * P.t2) P.μ) = x'.comp (extN P.u0 (P.t1 * P.t2) P.μ)
  intro x x' e1 e2
  refine away_algHom_ext ?_
  rw [← extK_nu P.u0 (P.t1 * P.t2) P.μ x, ← extK_nu P.u0 (P.t1 * P.t2) P.μ x']
  refine hc (x.comp (extK P.u0 (P.t1 * P.t2) P.μ)) (x'.comp (extK P.u0 (P.t1 * P.t2) P.μ)) ?_ ?_
  · rw [extK_pL, extK_pR, e1]
  · rw [extK_pR, extK_pL, e2]

end Pre

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicT =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicT` (L20: transports of additivity and rigidity)

* `chunkRigid_of_m`; `psiS ψ` reads a function on `K`-points of `R` on `Spec R` (`psiS_kpt`);
* `AffAdd`, `AffRigid` pass to `toStrict` (`chunkAdd_toStrict`, `rigid_toStrict`); `PreAdd`, `PreRigid` pass to
  the shrunken `toAff` (`affAdd_toAff`, `affRigid_toAff`, with `psiA`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Strict

end Strict

section Aff

end Aff

section Pre

variable {K : Type u} [Field K] {S : Type u} [CommRing S] [Algebra K S] {A : Type*} [AddCommGroup A]

variable [IsAlgClosed K] [Algebra.FiniteType K S] [IsDomain S]

theorem affAdd_toAff (P : PreChunk K S) {ψ : (S →ₐ[K] K) → A} (hψ : PreAdd P ψ) :
    AffAdd P.toAff (psiA P ψ) := by
  show ∀ x : Localization.Away (extW P.u0 (P.t1 * P.t2) P.μ) →ₐ[K] K,
    ψ ((x.comp (extN P.u0 (P.t1 * P.t2) P.μ)).comp (awayι P.u0)) =
      ψ ((pL x).comp (awayι P.u0)) + ψ ((pR x).comp (awayι P.u0))
  intro x
  rw [← extK_nu P.u0 (P.t1 * P.t2) P.μ x, ← extK_pL P.u0 (P.t1 * P.t2) P.μ x,
    ← extK_pR P.u0 (P.t1 * P.t2) P.μ x]
  exact hψ _

theorem affRigid_toAff (P : PreChunk K S) {ψ : (S →ₐ[K] K) → A} (hψ : PreRigid P ψ) :
    AffRigid P.toAff (psiA P ψ) := by
  show ∀ (x : Localization.Away (extW P.u0 (P.t1 * P.t2) P.μ) →ₐ[K] K) (y : Localization.Away P.u0 →ₐ[K] K),
    ψ (y.comp (awayι P.u0)) = ψ ((x.comp (extN P.u0 (P.t1 * P.t2) P.μ)).comp (awayι P.u0)) →
      y = x.comp (extN P.u0 (P.t1 * P.t2) P.μ)
  intro x y e
  refine away_algHom_ext ?_
  rw [← extK_nu P.u0 (P.t1 * P.t2) P.μ x] at e ⊢
  exact hψ _ _ e

end Pre

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_GenInt =====
section

/-!
# S4-JacSymB, file H2d: integrality of `X^g(B)` over the coefficients of `E(w)` (L12, valuative criterion)

If every `b ∈ B` is integral over `k[w]`, then every element of `X^g(B)` is a root of a monic polynomial whose
coefficients are polynomials (over `k`) in the coefficients of `E(w)`: the `w_l` are roots of
`reflect g E(w) = ∏ (X - w_l)`, the `b_l` are integral over `k[w_l]`, and the `b_l` generate `X^g(B)`.
`mem_range_of_monic`: such an element is sent into `O` by any ring map to `Frac O` that sends `k` and the coefficients
into the valuation ring `O`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenInt

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem exists_monic_genE (w : B)
    (hint : ∀ b : B, ∃ p : (Polynomial k)[X], p.Monic ∧ p.eval₂ (Polynomial.aeval w).toRingHom b = 0)
    (t : XPow k B g) :
    ∃ p : (MvPolynomial ℕ k)[X], p.Monic ∧
      p.eval₂ (MvPolynomial.aeval fun j => (genE (k := k) (g := g) w).coeff j).toRingHom t = 0 := by
  classical
  set β : MvPolynomial ℕ k →ₐ[k] XPow k B g := MvPolynomial.aeval fun j => (genE (k := k) (g := g) w).coeff j
    with hβ
  rcases subsingleton_or_nontrivial (XPow k B g) with hT | hT
  · exact ⟨X, monic_X, Subsingleton.elim _ _⟩
  let _ : Algebra (MvPolynomial ℕ k) (XPow k B g) := β.toRingHom.toAlgebra
  set IC := integralClosure (MvPolynomial ℕ k) (XPow k B g) with hIC
  have hA : ∀ l : Fin g, inc l w ∈ IC := by
    intro l
    have hR : (∏ m : Fin g, (X - C (inc (k := k) m w))) ∈ lifts β.toRingHom := by
      rw [lifts_iff_coeff_lifts]
      intro i
      rw [← reflect_genE, coeff_reflect]
      exact ⟨MvPolynomial.X _, MvPolynomial.aeval_X _ _⟩
    obtain ⟨q, hq, -, hqm⟩ :=
      lifts_and_degree_eq_and_monic hR (monic_prod_of_monic _ _ fun m _ => monic_X_sub_C _)
    rw [mem_integralClosure_iff]
    refine ⟨q, hqm, ?_⟩
    change q.eval₂ β.toRingHom (inc l w) = 0
    rw [← eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  have hk : ∀ c : k, algebraMap k (XPow k B g) c ∈ IC := fun c => by
    have : algebraMap k (XPow k B g) c = algebraMap (MvPolynomial ℕ k) (XPow k B g) (MvPolynomial.C c) :=
      (MvPolynomial.aeval_C _ c).symm
    rw [this]
    exact IC.algebraMap_mem _
  have hB : ∀ (l : Fin g) (b : B), inc l b ∈ IC := by
    intro l b
    obtain ⟨p, hpm, hp⟩ := hint b
    let φ : Polynomial k →+* IC :=
      Polynomial.eval₂RingHom ((algebraMap (MvPolynomial ℕ k) IC).comp MvPolynomial.C) ⟨inc l w, hA l⟩
    have hφ : (algebraMap IC (XPow k B g)).comp φ = (inc l).toRingHom.comp (Polynomial.aeval w).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
        change β (MvPolynomial.C c) = inc l (Polynomial.aeval w (Polynomial.C c))
        rw [MvPolynomial.aeval_C, Polynomial.aeval_C, AlgHom.commutes]
      · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, eval₂_X]
        change inc l w = inc l (Polynomial.aeval w Polynomial.X)
        rw [Polynomial.aeval_X]
    have hint' : IsIntegral IC (inc (k := k) (g := g) l b) := by
      refine ⟨p.map φ, hpm.map φ, ?_⟩
      rw [eval₂_map, hφ]
      exact (hom_eval₂ p (Polynomial.aeval (R := k) w).toRingHom (inc (k := k) (g := g) l).toRingHom b).symm.trans (by rw [hp, map_zero])
    have hmem : inc (k := k) (g := g) l b ∈ integralClosure IC (XPow k B g) := hint'
    rw [integralClosure_idem, Algebra.mem_bot] at hmem
    obtain ⟨y, hy⟩ := hmem
    rw [← hy]
    exact y.2
  have hC : ∀ t : XPow k B g, t ∈ IC := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [← prod_inc, Algebra.smul_def]
      exact IC.mul_mem (hk r) (prod_mem fun l _ => hB l (f l))
    | add x y hx hy => exact IC.add_mem hx hy
  obtain ⟨p, hpm, hp⟩ := (mem_integralClosure_iff _ _).mp (hC t)
  exact ⟨p, hpm, hp⟩

end GenInt

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacFrob_TanP =====
section

/-!
# S4-JacFrob, part TanP: `q`-th roots in `Sym^g` (generic)

`k` algebraically closed of characteristic `p`, `q = p^n`.
* `xMap_pow_root`: if every `f b` is a `q`-th power, so is every `xMap f x` (`k` perfect, Frobenius additive);
* `symMap_pow_root`: if moreover `X'^g` is a domain, every `symMap f x` is the `q`-th power of an invariant
  (`(σ • u)^q = u^q` forces `σ • u = u`);
* `snd_pow_char`: in `K[ε]`, `(x^q).snd = 0`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacFrob

open RamanujanPetersson.JacSym

section PowRoot

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]
  {B' : Type*} [CommRing B'] [Algebra k B'] {g : ℕ}
variable (p n : ℕ) [Fact p.Prime] [CharP k p]

theorem xMap_pow_root [IsDomain (XPow k B' g)] (f : B →ₐ[k] B') (hf : ∀ b, ∃ c, f b = c ^ p ^ n)
    (x : XPow k B g) : ∃ u, xMap f x = u ^ p ^ n := by
  have : CharP (XPow k B' g) p := charP_of_injective_algebraMap (algebraMap k (XPow k B' g)).injective p
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    choose c hc using fun i => hf (b i)
    obtain ⟨r', hr'⟩ := IsAlgClosed.exists_pow_nat_eq r (pow_pos (Fact.out : p.Prime).pos n)
    refine ⟨r' • ∏ i, inc i (c i), ?_⟩
    rw [smul_pow, hr', ← Finset.prod_pow, map_smul, xMap_tprod, ← prod_inc]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hc i, map_pow]
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, add_pow_char_pow]⟩

end PowRoot

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtCompact_RelVb =====
section

/-!
# S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections

* `bdStk_g_apply`, `sp_unit`, **`sp_glob`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- `sp_b ((unit_Λ)_b 1) = γ`. -/
theorem sp_unit (b : Bd j) :
    (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (unitSh Λ (P1 k)))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)) =
      (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A))) := by
  rw [← SpOne.spOne (Λ := Λ) j b.1 (bd_closed j b)]
  exact (ModuleCat.inv_hom_apply (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))) _).symm

/-- **A global section of `j_* G` specializes to its generic value**: `sp_b (θψ)_b 1 = ψ_η̄ γ`. -/
theorem sp_glob (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) (b : Bd j) :
    (spHom' j b.1 (bd_closed j b) G).hom
      ((((geomPtAt b.1).stalkF Λ).map (((resAdj j Λ).homEquiv _ _) ψ)).hom (oneStalk Λ b.1)) =
      (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom
        ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))) := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ← sp_unit j b]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ
    ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)))
    (spHom'_natural j b.1 (bd_closed j b) ψ)

end RamanujanPetersson.EtCompact.RelDat

end

end


