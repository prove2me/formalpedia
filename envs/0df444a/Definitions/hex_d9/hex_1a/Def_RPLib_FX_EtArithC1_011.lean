-- Prove2me | Definitions.hex_d9.hex_1a.Def_RPLib_FX_EtArithC1_011
-- name    : RPLib_FX_EtArithC1_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:53:02.957019+00:00
-- url     : https://prove2.me/theorems/d91a3295-6e61-5e7b-9f61-83b62f8f79f8
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 011
-- statement:
--   File 011 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--   * `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_e1.hex_0b.Def_RPLib_FX_EtArithC1_005
import Definitions.hex_38.hex_6c.Def_RPLib_FX_EtArithC1_008
import Definitions.hex_58.hex_cb.Def_RPLib_FX_EtArithC1_010

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 011

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
* `S4.Def_RP_EtCompact_PushSec`: S4-EtCompact (b2) C4d-3/4: sections of `j_* G` with a prescribed generic germ; C4 (the image is `M^II`)
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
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

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

/-- **A section with germ `m` at `b`**, for `m` fixed by the stabilizer of `b`. -/
theorem exists_sec_orb (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G)
    (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    ∃ y : G.obj.obj (op V), ((geomPtAt x0).point.toPresheafFiber V b G.obj).hom y = m := by
  obtain ⟨y, hy⟩ := exists_sec hgen hG hch (orbFun_equi hst)
  exact ⟨y, (hy b).trans (orbFun_self hst)⟩

end RamanujanPetersson.EtCompact.RelFull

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

end Alg

end RamanujanPetersson.EtCompact.SepNbd

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.SepNbd RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.GPtIso

section Nbd

end Nbd

section Conj

end Conj

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **C4c**: for `m` in the generic stalk fixed by `II A t`, a standard etale neighbourhood
`(specE A (sepPair x).Ring, sepPtA x hd)` of `t̄` whose specialized generic point is fixed only by elements of the
stabilizer of `m`. -/
theorem exists_sepNbd [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    (m : stalk Λ F (GenBr.genPt A)) (hm : ∀ σ ∈ II A t, galRep Λ F (GenBr.genPt A) σ m = m) :
    ∃ (x : integralClosure A (genS A).Ω) (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t),
      ∀ σ : Gal (GenBr.genPt A),
        (galAct (GenBr.genPt A) σ).app (specE A (sepPair x).Ring)
            ((spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd)) =
          (spEta k A t ht).hom.app (specE A (sepPair x).Ring) (sepPtA k A t ht x hd) →
        galRep Λ F (GenBr.genPt A) σ m = m := by
  have := isAlgClosed_Om k A t ht
  obtain ⟨x, hxP, hfix, hout⟩ := exists_sep_PP k A t ht F m hm
  have hsep : ∀ σ : Gal (GenBr.genPt A), conj A σ (x : (genS A).Ω) ≠ x → galB (conj A σ) x ∉ PP A t := by
    intro σ hσ
    by_cases hσm : galRep Λ F (GenBr.genPt A) σ m = m
    · exact absurd (congrArg Subtype.val (hfix σ hσm)) hσ
    · exact hout σ hσm
  have hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t := by
    let _ : Algebra (κ0 A) (genS A).Ω := (inferInstance : Algebra (κ0 A) (SeparableClosure (κ0 A)))
    have : IsScalarTower A (κ0 A) (genS A).Ω := GenFrac.towerΩ A
    have : Algebra.IsSeparable (κ0 A) (genS A).Ω :=
      (inferInstance : Algebra.IsSeparable (κ0 A) (SeparableClosure (κ0 A)))
    have : Normal (κ0 A) (genS A).Ω := (inferInstance : Normal (κ0 A) (SeparableClosure (κ0 A)))
    refine deriv_notMem (Ω := (genS A).Ω) (κ0 A) (PP A t) (PP_isPrime A t) x hxP fun y hyx hy => ?_
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := κ0 A) (genS A).Ω).1 hy
    obtain ⟨σ, hσ⟩ := conj_surj A τ
    have e : galB (conj A σ) x = y := Subtype.ext ((hσ (x : (genS A).Ω)).trans hτ)
    intro hyP
    refine hsep σ (fun h => hyx ?_) ?_
    · exact (congrArg Subtype.val e).symm.trans h
    · rw [e]
      exact hyP
  refine ⟨x, hd, fun σ hb => ?_⟩
  by_contra hσm
  let W := specE A (sepPair x).Ring
  let c := (spT k A t ht).hom.app W (sepPtA k A t ht x hd)
  let τS := (genS A).autHom (Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) :
    (genS A).Ω →+* (genS A).Ω))) (tau_w (genS A) (genS_pt A) (conj A σ))
  have hcomm := congrArg (fun φ : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point => φ.hom.app W c)
    (autHom_etaS A σ)
  have hb' : (etaS A).hom.app W (τS.hom.app W c) = (etaS A).hom.app W c := hcomm.symm.trans hb
  have hinj : ∀ z : (genS A).point.fiber.obj W, (ptIso (eS A)).hom.hom.app W ((etaS A).hom.app W z) = z :=
    fun z => congrArg (fun φ : (genS A).point ⟶ (genS A).point => φ.hom.app W z) (ptIso (eS A)).hom_inv_id
  have h4 : τS.hom.app W c = c :=
    (hinj _).symm.trans ((congrArg (fun z => (ptIso (eS A)).hom.hom.app W z) hb').trans (hinj c))
  have h5 : Spec.map (CommRingCat.ofHom ((conj A σ : (genS A).Ω ≃ₐ[A] (genS A).Ω) : (genS A).Ω →+* (genS A).Ω)) ≫
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) =
      genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W
        (sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd) :=
    congrArg (fun z => ((genS A).liftOf z).left) h4
  have h6 := fix_of_genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd (conj A σ) h5
  have e7 : galB (conj A σ) x = x := Subtype.ext h6
  apply hout σ hσm
  rw [e7]
  exact hxP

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

variable {j u0 G}

/-- **Sections of `j_* G` with a prescribed generic germ** (abstract form). -/
theorem exists_push_sec (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart u0 G)
    (hone : ∀ (W : X.Etale) (d : (geomPtAt (j u0)).point.fiber.obj W), ∃ (W2 : X.Etale) (g : W2 ⟶ W)
      (d' : (geomPtAt (j u0)).point.fiber.obj W2), (geomPtAt (j u0)).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = j u0 → W2.hom w₂ = j u0 → w₁ = w₂)
    (W : X.Etale) (b : (geomPtAt (j u0)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (j u0))
    (hst : ∀ σ : Gal (j u0), (galAct (j u0) σ).app W b = b → galRep Λ ((push j Λ).obj G) (j u0) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (j u0)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  -- a representative `z2` of `m` at a lift `d'` above `b`, on a chart with one point over `j u0`
  obtain ⟨W0, c, z0, hz0⟩ :=
    (geomPtAt (j u0)).point.toPresheafFiber_jointly_surjective (P := ((push j Λ).obj G).obj) m
  let e1 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W0, c⟩
  let e2 : (geomPtAt (j u0)).point.fiber.Elements := ⟨W, b⟩
  let h1 := IsCofiltered.minToLeft e1 e2
  let h2 := IsCofiltered.minToRight e1 e2
  let W1 : X.Etale := (IsCofiltered.min e1 e2).1
  let b1 : (geomPtAt (j u0)).point.fiber.obj W1 := (IsCofiltered.min e1 e2).2
  have hb1 : (geomPtAt (j u0)).point.fiber.map h1.1 b1 = c := h1.2
  have hb1' : (geomPtAt (j u0)).point.fiber.map h2.1 b1 = b := h2.2
  obtain ⟨W2, g2, d', hd', huniq⟩ := hone W1 b1
  let g : W2 ⟶ W := g2 ≫ h2.1
  have hg : (geomPtAt (j u0)).point.fiber.map g d' = b := by
    rw [Functor.map_comp_apply, hd', hb1']
  let z2 : ((push j Λ).obj G).obj.obj (op W2) := (((push j Λ).obj G).obj.map (g2 ≫ h1.1).op).hom z0
  have hz2 : ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom z2 = m := by
    rw [Cech.germ_map, Functor.map_comp_apply, hd', hb1]
    exact hz0
  -- the transported data on `U`
  let bU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W) := (openPtIso j u0).inv.hom.app W b
  let dU : (geomPtAt u0).point.fiber.obj ((etPull j).obj W2) := (openPtIso j u0).inv.hom.app W2 d'
  have hdU : (geomPtAt u0).point.fiber.map ((etPull j).map g) dU = bU :=
    (eInv_nat j u0 g d').trans (congrArg ((openPtIso j u0).inv.hom.app W) hg)
  have hz2U : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom z2 = pushTr j u0 G m := by
    rw [← hz2, ← pushTr_germ j u0 G W2 dU z2, eHom_inv j u0 W2 d']
  -- `pushTr m` is fixed by the stabilizer of `bU`
  have hstU : ∀ τ : Gal u0, (galAct u0 τ).app ((etPull j).obj W) bU = bU →
      galRep Λ G u0 τ (pushTr j u0 G m) = pushTr j u0 G m := by
    intro τ hτ
    let d'' : (geomPtAt (j u0)).point.fiber.obj W2 :=
      (openPtIso j u0).hom.hom.app W2 ((galAct u0 τ).app ((etPull j).obj W2) dU)
    have hpt : Cech.fpt (j u0) d' = Cech.fpt (j u0) d'' :=
      huniq _ _ (Cech.fib_over (j u0) d') (Cech.fib_over (j u0) d'')
    obtain ⟨σ, hσ⟩ := Cech.exists_galAct_eq_of_pt (j u0) d' d'' hpt
    have n1 := ConcreteCategory.congr_hom ((galAct (j u0) σ).naturality g) d'
    simp only [CategoryTheory.comp_apply] at n1
    have n2 := ConcreteCategory.congr_hom ((galAct u0 τ).naturality ((etPull j).map g)) dU
    simp only [CategoryTheory.comp_apply] at n2
    have hσb : (galAct (j u0) σ).app W b = b := by
      calc (galAct (j u0) σ).app W b
          = (galAct (j u0) σ).app W ((geomPtAt (j u0)).point.fiber.map g d') := by rw [hg]
        _ = (geomPtAt (j u0)).point.fiber.map g ((galAct (j u0) σ).app W2 d') := n1
        _ = (geomPtAt (j u0)).point.fiber.map g d'' := by rw [hσ]
        _ = (openPtIso j u0).hom.hom.app W ((comapPt j (geomPtAt u0)).fiber.map g
              ((galAct u0 τ).app ((etPull j).obj W2) dU)) := eHom_nat j u0 g _
        _ = (openPtIso j u0).hom.hom.app W ((galAct u0 τ).app ((etPull j).obj W) bU) := by
              rw [← hdU]
              exact congrArg ((openPtIso j u0).hom.hom.app W) n2.symm
        _ = (openPtIso j u0).hom.hom.app W bU := by rw [hτ]
        _ = b := eHom_inv j u0 W b
    have s1 : galRep Λ G u0 τ (pushTr j u0 G m) = ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 := by
      rw [← hz2U]
      exact Trans.galRep_germ u0 Λ G τ _ dU z2
    have s2 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2)
        ((galAct u0 τ).app ((etPull j).obj W2) dU) G.obj).hom z2 =
        pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) :=
      (pushTr_germ j u0 G W2 _ z2).symm
    have s3 : pushTr j u0 G (((geomPtAt (j u0)).point.toPresheafFiber W2 d'' ((push j Λ).obj G).obj).hom z2) =
        pushTr j u0 G m := by
      rw [← hσ]
      exact congrArg (pushTr j u0 G) ((Trans.galRep_germ (j u0) Λ ((push j Λ).obj G) σ W2 d' z2).symm.trans
        ((congrArg (galRep Λ ((push j Λ).obj G) (j u0) σ) hz2).trans (hst σ hσb)))
    exact s1.trans (s2.trans s3)
  -- a section on `U` with germ `pushTr m` at `bU`
  obtain ⟨y, hy⟩ := exists_sec_orb hgen hG hch hstU
  refine ⟨y, ?_⟩
  -- its restriction to `W2` is `z2`: compare on `U`
  have e3 : ((geomPtAt u0).point.toPresheafFiber ((etPull j).obj W2) dU G.obj).hom
      ((G.obj.map ((etPull j).map g).op).hom y) = pushTr j u0 G m := by
    rw [Cech.germ_map, hdU]
    exact hy
  have hs' : (((push j Λ).obj G).obj.map g.op).hom y = z2 := by
    refine GenUniq.eq_of_germ u0 hgen hG ((etPull j).obj W2) _ _ fun a => ?_
    have hpt : Cech.fpt u0 dU = Cech.fpt u0 a :=
      uniq_pull j u0 W2 huniq _ _ (Cech.fib_over u0 dU) (Cech.fib_over u0 a)
    obtain ⟨τ, rfl⟩ := Cech.exists_galAct_eq_of_pt u0 dU a hpt
    exact (Trans.galRep_germ u0 Λ G τ _ dU ((G.obj.map ((etPull j).map g).op).hom y)).symm.trans
      ((congrArg (galRep Λ G u0 τ) (e3.trans hz2U.symm)).trans (Trans.galRep_germ u0 Λ G τ _ dU z2))
  have hfin : ((geomPtAt (j u0)).point.toPresheafFiber W ((geomPtAt (j u0)).point.fiber.map g d')
      ((push j Λ).obj G).obj).hom y = m :=
    (Cech.germ_map ((push j Λ).obj G) g (j u0) d' y).symm.trans
      ((congrArg ((geomPtAt (j u0)).point.toPresheafFiber W2 d' ((push j Λ).obj G).obj).hom hs').trans hz2)
  exact (congrArg (fun b' => ((geomPtAt (j u0)).point.toPresheafFiber W b' ((push j Λ).obj G).obj).hom y)
    hg).symm.trans hfin

/-- The same at any point `x = j u0`. -/
theorem exists_push_sec' (hgen : ∀ O : Set U, IsOpen O → O.Nonempty → u0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart u0 G) (x : X) (hx : j u0 = x)
    (hone : ∀ (W : X.Etale) (d : (geomPtAt x).point.fiber.obj W), ∃ (W2 : X.Etale) (g : W2 ⟶ W)
      (d' : (geomPtAt x).point.fiber.obj W2), (geomPtAt x).point.fiber.map g d' = d ∧
      ∀ w₁ w₂ : W2.left, W2.hom w₁ = x → W2.hom w₂ = x → w₁ = w₂)
    (W : X.Etale) (b : (geomPtAt x).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) x)
    (hst : ∀ σ : Gal x, (galAct x σ).app W b = b → galRep Λ ((push j Λ).obj G) x σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt x).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  subst hx
  exact exists_push_sec hgen hG hch hone W b m hst

end Push

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **C4d**: sections of `j_* G` over `W` with a prescribed generic germ at `b`, `G` lisse on `U ⊆ Spec A`. -/
theorem exists_push_sec_spec {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (W : (Spec (CommRingCat.of A)).Etale)
    (b : (geomPtAt (GenBr.genPt A)).point.fiber.obj W) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hst : ∀ σ : Gal (GenBr.genPt A), (galAct (GenBr.genPt A) σ).app W b = b →
      galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ y : ((push j Λ).obj G).obj.obj (op W),
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W b ((push j Λ).obj G).obj).hom y = m := by
  obtain ⟨u0, hu0, hgen⟩ := GenPt.exists_gen_open A j
  exact exists_push_sec' hgen hG.isLocConst (hChart_open A j u0 hu0 G hG) (GenBr.genPt A) hu0 (hone_spec A)
    W b m hst

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A))
  (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- **C4**: for `G` lisse on a nonempty open `U ⊆ Spec A`, every element of `(j_* G)_η̄` fixed by the inertia
group `II A t` is the specialization of a germ at `t̄`. -/
theorem fixed_mem_range {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j] [Nonempty U]
    (G : EtSh Λ U) (hG : IsLisse Λ G) (m : stalk Λ ((push j Λ).obj G) (GenBr.genPt A))
    (hm : ∀ σ ∈ II A t, galRep Λ ((push j Λ).obj G) (GenBr.genPt A) σ m = m) :
    ∃ v : stalk Λ ((push j Λ).obj G) t,
      ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app
        ((push j Λ).obj G)).hom v = m := by
  obtain ⟨x, hd, hfix⟩ := exists_sepNbd k A t ht ((push j Λ).obj G) m hm
  obtain ⟨y, hy⟩ := exists_push_sec_spec A j G hG _ _ m hfix
  exact ⟨_, (spEta_germ k A t ht _ _ _ y).trans hy⟩

end Spec

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable [IsIntegrallyClosed A] [IsNoetherianRing A] {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A))
  [IsOpenImmersion j] [Nonempty U]

theorem spInv_bijective (G : EtSh Λ U) (hG : IsLisse Λ G) :
    Function.Bijective (spInv k A t ht ((push j Λ).obj G)) := by
  refine ⟨fun x y hxy => spEta_injective k A t ht j hG.isLocConst (congrArg Subtype.val hxy), fun m => ?_⟩
  obtain ⟨v, hv⟩ := fixed_mem_range A k t ht j G hG m.1 ((mem_invII A t _ m.1).1 m.2)
  exact ⟨v, Subtype.ext hv⟩

/-- **(b2)**: `(j_* G)_t̄ ≃ M^{II}` for `G` lisse on a nonempty open `U ⊆ Spec A`. -/
def stalkEquiv (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) t ≃ₗ[Λ] invII A t ((push j Λ).obj G) :=
  LinearEquiv.ofBijective (spInv k A t ht ((push j Λ).obj G)) (spInv_bijective k A t ht j G hG)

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

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ] {X U : Scheme.{0}} (c : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion c]
  (j : U ⟶ X) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]

/-- **(b2) on a chart**: `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}` for `G` lisse on `U`. -/
def stalkEquivBC (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) (c t) ≃ₗ[Λ]
      invII A t ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) :=
  (stkBC c j Λ G t).toLinearEquiv.trans
    (stalkEquiv k A t ht (pullback.fst c j) ((res (pullback.snd c j) Λ).obj G) (isLisse_res _ hG))

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

variable {k} [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U]

/-- **(b2') on `P¹`**: for `s` closed, `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}` on the chart `p1Chart k s`. -/
def stalkEquivP1 (G : EtSh Λ U) (hG : IsLisse Λ G) (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invII (Polynomial k) (p1Pt k s)
      ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) :=
  (eqToIso (congrArg (stalk Λ ((push j Λ).obj G)) (p1Chart_p1Pt k s))).symm.toLinearEquiv.trans
    (stalkEquivBC k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) (p1Chart k s) j G hG)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- **(b3b) on `P¹`**: `(j_* G)_s̄ ≃ (G_η̄)^{θ_s(II)}` for `s` closed and `G` lisse on `Spec A`. -/
def stalkEquivGen (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (s : P1 k)
    (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (galRep Λ G (GenBr.genPt A))
      ((II (Polynomial k) (p1Pt k s)).map (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  (stalkEquivP1 j G hG s hs).trans
    (invEquiv _ _ _ (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).toLinearEquiv
      (fun σ m => genIso_galRep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G σ m)
      (II (Polynomial k) (p1Pt k s)))

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

end Gen

section Rep

end Rep

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **The inertia group `I_s ≤ π₁(U)` at the boundary point `s`**: the inertia of the prime `P_s` of the
pro-chart `proChart A K k[X]`, with `k[X]` acting through the base map `iotaP1 j s` of the chart at `s`. -/
def inertP1 : Subgroup (Pi1 A K) :=
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j s).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j s)).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j s)).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j s a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (chartPrime K j s (fun a => (iotaP1_spec j s a).symm)).inertia (Pi1 A K)

/-- **`θ_s(II)` maps onto `I_s`.** -/
theorem map_II_eq_inertP1 (hs : IsClosed ({s} : Set (P1 k))) :
    ((II (Polynomial k) (p1Pt k s)).map
      (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))).map (GenBr.genToPi1 A K) =
      inertP1 K j s := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j s).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j s)).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j s)).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j s a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact map_II_eq K j s (fun a => (iotaP1_spec j s a).symm) hs

/-- **(b3) on `P¹`**: `(j_* G)_s̄ ≃ M^{I_s}` for `s` closed, `G` lisse on `U = Spec A` with fibre representation
`M = G_η̄` of `π₁(U)` (`EssSurj.fibRep`), and `I_s = inertP1 K j s`. -/
def stalkEquivInert [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
    (hG : IsLisse Λ G) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  (stalkEquivGen j G hG s hs).trans
    (LinearEquiv.ofEq _ _ (by rw [invH_genToPi1 K G hG, map_II_eq_inertP1 K j s hs]))

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **`(j_* G)_s̄ ≃ M^{I_s}` with underlying map `spHom'`.** -/
def stalkEquivInert' (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (Inert.inertP1 K j s) :=
  (thetaIso j s G).toLinearEquiv.trans (Inert.stalkEquivInert K j s G hG hs)

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end


