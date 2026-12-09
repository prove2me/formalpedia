-- Prove2me | Definitions.hex_38.hex_6c.Def_RPLib_FX_EtArithC1_008
-- name    : RPLib_FX_EtArithC1_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:16:02.553975+00:00
-- url     : https://prove2.me/theorems/386c5f65-2f2b-5ddb-8db3-9a0e4c7e7ca0
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 008
-- statement:
--   File 008 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_7a.hex_7f.Def_RPLib_FX_EtArithC1_004

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 008

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SepNbd`: S4-EtCompact (b2) C4c: the standard etale neighbourhood of a separating element
-/

set_option autoImplicit false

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

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- `sepWa` as a ring map. -/
def sepW (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (sepPair x).Ring →+* Om t :=
  letI := (chi t).hom.toAlgebra
  (sepWa t 𝔓 hκ hker x hd).toRingHom

omit [IsSepClosed Ω] in
theorem sepW_comm (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    CommRingCat.ofHom (algebraMap R (sepPair x).Ring) ≫
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) = chi t :=
  CommRingCat.hom_ext (RingHom.ext fun r => by
    let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
    exact (sepWa t 𝔓 hκ hker x hd).commutes r)

/-- The fibre point `X ↦ x mod 𝔓` of `geomPtAt t` over `Spec (sepPair x).Ring`. -/
def sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    (geomPtAt t).point.fiber.obj (specE R (sepPair x).Ring) :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd)))
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (sepW_comm t 𝔓 hκ hker x hd)).trans
        (Spec.map_preimage (geomPtAt t).pt))) :
    CategoryTheory.Over.mk (geomPtAt t).pt ⟶ (Scheme.Etale.forget _).obj (specE R (sepPair x).Ring))

omit [IsSepClosed Ω] in
theorem psiS_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (c : (sepPair x).Ring) : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) c = sepWa t 𝔓 hκ hker x hd c := by
  have h : psi t (V := specE R (sepPair x).Ring) (B := CommRingCat.of (sepPair x).Ring)
      (𝟙 (Spec (CommRingCat.of (sepPair x).Ring))) (sepPt t 𝔓 hκ hker x hd) =
      CommRingCat.ofHom (sepW t 𝔓 hκ hker x hd) := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans (Category.comp_id _)
  exact congrArg (fun f => f.hom c) h

/-- **The generic lift of `sepPt` sends `X ↦ x`.** -/
theorem gl_sepPt_X (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X = (x : Ω) := by
  let _ : Algebra R (Om t) := (chi t).hom.toAlgebra
  have hu : IsUnit (aeval (x : Ω) (sepPair x).g) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hd ?_
    have h1 : aeval x (derivative (minpoly R (x : Ω))) = 0 := Subtype.ext ((coe_aeval _ x _).trans h0)
    rw [h1]
    exact 𝔓.zero_mem
  let ψ : (sepPair x).Ring →ₐ[R] Ω := (sepPair x).lift (x : Ω) ⟨minpoly.aeval R (x : Ω), hu⟩
  have e1 : psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X =
      (quotEquiv 𝔓 hκ hker).symm (Ideal.Quotient.mk 𝔓 x) :=
    (psiS_sepPt t 𝔓 hκ hker x hd _).trans ((sepPair x).lift_X _ _)
  have h := genLift_unique 𝔓 (sepPair x) hκ hker (psiS t (sepPair x) (sepPt t 𝔓 hκ hker x hd)) ψ x
    ((sepPair x).lift_X _ _).symm
    ((congrArg (quotEquiv 𝔓 hκ hker) e1).trans (AlgEquiv.apply_symm_apply _ _)).symm
  exact (DFunLike.congr_fun h (sepPair x).X).symm.trans ((sepPair x).lift_X _ _)

theorem genL_sepPt (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓) :
    genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd)).toRingHom) :=
  (genL_eq t 𝔓 hκ hker _ _ (sepPair x) (𝟙 _) _
    (Functor.map_id_apply _ _ _)).trans (Category.comp_id _)

/-- An automorphism fixing the generic lift of `sepPt` fixes `x`. -/
theorem fix_of_genL (x : integralClosure R Ω) (hd : aeval x (derivative (minpoly R (x : Ω))) ∉ 𝔓)
    (σ : Ω ≃ₐ[R] Ω)
    (h : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
        genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd) =
      genL t 𝔓 hκ hker (specE R (sepPair x).Ring) (sepPt t 𝔓 hκ hker x hd)) :
    σ (x : Ω) = x := by
  rw [genL_sepPt] at h
  have h2 := Spec.map_injective ((Spec.map_comp _ _).trans h)
  have h3 : σ (gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X) =
      gl t 𝔓 hκ hker (sepPair x) (sepPt t 𝔓 hκ hker x hd) (sepPair x).X :=
    congrArg (fun f => f.hom (sepPair x).X) h2
  rw [gl_sepPt_X] at h3
  exact h3

end Nbd

section Conj

end Conj

section Main

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- `sepPt` at the prime `PP A t`. -/
def sepPtA (x : integralClosure A (genS A).Ω)
    (hd : aeval x (derivative (minpoly A (x : (genS A).Ω))) ∉ PP A t) :
    (geomPtAt t).point.fiber.obj (specE A (sepPair x).Ring) :=
  haveI := isAlgClosed_Om k A t ht
  sepPt t (PP A t) (chi_surjective k A t ht) (PP_ker A t) x hd

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end


