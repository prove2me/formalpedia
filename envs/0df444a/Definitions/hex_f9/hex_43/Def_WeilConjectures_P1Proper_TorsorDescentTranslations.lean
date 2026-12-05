-- Prove2me | Definitions.hex_f9.hex_43.Def_WeilConjectures_P1Proper_TorsorDescentTranslations
-- name    : WeilConjectures_P1Proper_TorsorDescentTranslations
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:32:55.097131+00:00
-- url     : https://prove2.me/theorems/f943dbc2-dc07-53a0-81ad-5b3cb2c27bb7
-- title:
--   Translations on the descended algebra of a torsor cocycle, and the torsor property at field points
-- statement:
--   In the setting of `TorsorDescentAlg`: $R\to S$ commutative rings, $\iota$ a finite abelian group, $(e_a)$ a torsor cocycle in $S\otimes_RS$, and $C\subseteq\prod_\iota S$ the descended algebra. Here $R$, $S$, $\iota$ and the fields below all live in the same universe $u$.
--
--   - **Translations.** For $a\in\iota$, $c\mapsto(b\mapsto c(b+a))$ preserves $C$ and gives an $R$-algebra endomorphism $\tau_a$ of $C$, with $\tau_{a+b}=\tau_a\circ\tau_b$ and $\tau_0=\mathrm{id}$: an action of $\iota$ on $C$.
--   - **After base change** ($S$ flat over $R$): $S\otimes\tau_a$ corresponds, under $S\otimes_RC\cong\prod_\iota S$, to the translation of functions, and sends the idempotent $\delta_d$ to $\delta_{d-a}$.
--   - **Field points** ($S$ faithfully flat over $R$, $K$ a field). Every ring map $R\to K$ extends, after enlarging $K$ to a field $L$, to a map $S\to L$. Two ring maps $\rho,\rho':C\to K$ that agree on $R$ differ by a translation: $\rho'=\rho\circ\tau_a$ for some $a$. If $\rho\circ\tau_a=\rho$ then $a=0$.
--
--   So, at field-valued points over a fixed point of $\operatorname{Spec}R$, the action of $\iota$ is transitive and free. The file does not state this for schemes or sheaves.
-- source:
--   Auxiliary statements of this formalization, completing the descent of Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Lemma 37.1 (tag 0245), p. 89, in the case of a trivialized torsor. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Translations on the descended algebra of a torsor cocycle, and the torsor property at field points -/

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.TorsorClass

open WeilConjectures.Etale.Torsor

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

/-- Translation of functions `ι → S` by `a`: `f ↦ (b ↦ f (b + a))`. -/
def shiftHom (a : ι) : (ι → S) →ₐ[R] (ι → S) :=
  AlgHom.pi (fun b ↦ Pi.evalAlgHom R (fun _ ↦ S) (b + a))

@[simp] lemma shiftHom_apply (a : ι) (f : ι → S) (b : ι) : shiftHom (R := R) a f b = f (b + a) :=
  rfl

lemma shiftHom_single (a d : ι) :
    shiftHom (R := R) a (Pi.single d (1 : S)) = Pi.single (d - a) 1 := by
  ext b
  simp only [shiftHom_apply, Pi.single_apply, eq_sub_iff_add_eq]

lemma shiftHom_mem (a : ι) {c : ι → S} (hc : c ∈ descAlg E) : shiftHom (R := R) a c ∈ descAlg E := by
  rw [mem_descAlg] at hc ⊢
  intro b
  simp only [shiftHom_apply]
  rw [hc (b + a)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_right_comm]

/-- Translation by `a` on the descended algebra, as an `R`-algebra endomorphism. -/
def transl (a : ι) : descAlg E →ₐ[R] descAlg E :=
  ((shiftHom (R := R) a).comp (descAlg E).val).codRestrict (descAlg E) (fun c ↦ shiftHom_mem E a c.2)

@[simp] lemma transl_coe (a : ι) (c : descAlg E) :
    ((transl E a c : descAlg E) : ι → S) = shiftHom (R := R) a (c : ι → S) := rfl

lemma transl_add (a b : ι) : transl E (a + b) = (transl E a).comp (transl E b) := by
  ext c x
  simp only [transl_coe, AlgHom.comp_apply, shiftHom_apply, add_assoc]

lemma transl_zero : transl E 0 = AlgHom.id R _ := by
  ext c x
  simp only [transl_coe, shiftHom_apply, add_zero, AlgHom.id_apply]

variable [Module.Flat R S]

/-- The base change `S ⊗[R] descAlg E → S ⊗[R] descAlg E` of the translation by `a`. -/
def tensorTransl (a : ι) : S ⊗[R] descAlg E →ₐ[R] S ⊗[R] descAlg E :=
  Algebra.TensorProduct.map (AlgHom.id R S) (transl E a)

lemma tensorTransl_tmul (a : ι) (s : S) (c : descAlg E) :
    tensorTransl E a (s ⊗ₜ c) = s ⊗ₜ transl E a c := rfl

lemma descEquiv_tensorTransl (a : ι) (t : S ⊗[R] descAlg E) :
    descEquiv E (tensorTransl E a t) = shiftHom (R := R) a (descEquiv E t) := by
  induction t with
  | zero => simp
  | tmul s c =>
    rw [tensorTransl_tmul, descEquiv_tmul, descEquiv_tmul]
    ext b
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

lemma tensorTransl_symm (a : ι) (f : ι → S) :
    tensorTransl E a ((descEquiv E).symm f) = (descEquiv E).symm (shiftHom (R := R) a f) := by
  apply (descEquiv E).injective
  rw [descEquiv_tensorTransl, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The idempotent of `S ⊗[R] descAlg E` corresponding to the indicator function of `d`. -/
abbrev famC (d : ι) : S ⊗[R] descAlg E := (descEquiv E).symm (Pi.single d 1)

lemma fam_tensorTransl (a d : ι) : tensorTransl E a (famC E d) = famC E (d - a) := by
  rw [famC, tensorTransl_symm, shiftHom_single]

section Points

variable [Module.FaithfullyFlat R S] {K : Type u} [Field K]

lemma exists_field (ρR : R →+* K) :
    ∃ (L : Type u) (_ : Field L) (iK : K →+* L) (σ : S →+* L),
      σ.comp (algebraMap R S) = iK.comp ρR := by
  let _ : Algebra R K := ρR.toAlgebra
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (K ⊗[R] S)
  let _ := Ideal.Quotient.field 𝔪
  refine ⟨(K ⊗[R] S) ⧸ 𝔪, inferInstance,
    (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk 𝔪).comp (Algebra.TensorProduct.includeRight (R := R) (A := K)).toRingHom,
    ?_⟩
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

variable {E}

/-- The ring homomorphism `S ⊗[R] descAlg E →+* L` given by compatible maps from `S` and from `descAlg E`. -/
def tensorPt {L : Type u} [Field L] (iK : K →+* L) (σ : S →+* L) (ρ : descAlg E →+* K)
    (h : σ.comp (algebraMap R S) = iK.comp (ρ.comp (algebraMap R (descAlg E)))) :
    S ⊗[R] descAlg E →+* L :=
  letI : Algebra R L := (iK.comp (ρ.comp (algebraMap R (descAlg E)))).toAlgebra
  (Algebra.TensorProduct.lift
    ({ σ with commutes' := fun r ↦ congrArg (· r) h } : S →ₐ[R] L)
    ({ iK.comp ρ with commutes' := fun _ ↦ rfl } : descAlg E →ₐ[R] L)
    (fun _ _ ↦ Commute.all _ _)).toRingHom

lemma tensorPt_tmul {L : Type u} [Field L] (iK : K →+* L) (σ : S →+* L) (ρ : descAlg E →+* K)
    (h : σ.comp (algebraMap R S) = iK.comp (ρ.comp (algebraMap R (descAlg E)))) (s : S)
    (c : descAlg E) : tensorPt iK σ ρ h (s ⊗ₜ c) = σ s * iK (ρ c) := by
  simp [tensorPt, Algebra.TensorProduct.lift_tmul]

/-- The ring homomorphism `(ι → S) →+* L` corresponding to `tensorPt` under `descEquiv`. -/
abbrev bigPt {L : Type u} [Field L] (iK : K →+* L) (σ : S →+* L) (ρ : descAlg E →+* K)
    (h : σ.comp (algebraMap R S) = iK.comp (ρ.comp (algebraMap R (descAlg E)))) :
    (ι → S) →+* L :=
  (tensorPt iK σ ρ h).comp (descEquiv E).symm.toRingEquiv.toRingHom

lemma iK_rho {L : Type u} [Field L] (iK : K →+* L) (σ : S →+* L) (ρ : descAlg E →+* K)
    (h : σ.comp (algebraMap R S) = iK.comp (ρ.comp (algebraMap R (descAlg E)))) (c : descAlg E) :
    iK (ρ c) = σ ((c : ι → S) (ind (bigPt iK σ ρ h))) := by
  have h1 : iK (ρ c) = bigPt iK σ ρ h (c : ι → S) := by
    simp only [bigPt, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, descEquiv_symm_coe, tensorPt_tmul,
      map_one, one_mul]
  rw [h1, apply_eq_ind]
  simp only [bigPt, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, descEquiv_symm_const, tensorPt_tmul,
    map_one, mul_one]

theorem exists_eq_comp_transl (ρ ρ' : descAlg E →+* K)
    (h : ρ.comp (algebraMap R (descAlg E)) = ρ'.comp (algebraMap R (descAlg E))) :
    ∃ a : ι, ρ' = ρ.comp (transl E a).toRingHom := by
  obtain ⟨L, _, iK, σ, hσ⟩ := exists_field (S := S) (ρ.comp (algebraMap R (descAlg E)))
  have hσ' : σ.comp (algebraMap R S) = iK.comp (ρ'.comp (algebraMap R (descAlg E))) := by
    rw [hσ, h]
  let b := ind (bigPt iK σ ρ hσ)
  let b' := ind (bigPt iK σ ρ' hσ')
  refine ⟨b' - b, ?_⟩
  ext c
  apply iK.injective
  rw [iK_rho iK σ ρ' hσ' c]
  change _ = iK (ρ (transl E (b' - b) c))
  rw [iK_rho iK σ ρ hσ, transl_coe, shiftHom_apply, add_sub_cancel]

theorem eq_zero_of_comp_transl (ρ : descAlg E →+* K) (a : ι)
    (h : ρ.comp (transl E a).toRingHom = ρ) : a = 0 := by
  obtain ⟨L, _, iK, σ, hσ⟩ := exists_field (S := S) (ρ.comp (algebraMap R (descAlg E)))
  let Ψ := bigPt iK σ ρ hσ
  have hT : ∀ t, tensorPt iK σ ρ hσ (tensorTransl E a t) = tensorPt iK σ ρ hσ t := by
    intro t
    induction t with
    | zero => simp
    | tmul s c =>
      rw [tensorTransl_tmul, tensorPt_tmul, tensorPt_tmul]
      congr 2
      exact congrArg (· c) h
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hΨ : Ψ.comp (shiftHom (R := R) a).toRingHom = Ψ := by
    refine RingHom.ext fun f ↦ ?_
    change tensorPt iK σ ρ hσ ((descEquiv E).symm (shiftHom (R := R) a f)) =
      tensorPt iK σ ρ hσ ((descEquiv E).symm f)
    rw [← tensorTransl_symm]
    exact hT _
  have h1 : Ψ.comp (shiftHom (R := R) a).toRingHom (Pi.single (ind Ψ + a) 1) = 1 := by
    change Ψ (shiftHom (R := R) a (Pi.single (ind Ψ + a) 1)) = 1
    rw [shiftHom_single, add_sub_cancel_right]
    exact ind_spec Ψ
  have h2 := eq_ind _ h1
  rw [hΨ] at h2
  exact add_eq_left.1 h2

end Points

end WeilConjectures.P1Proper.TorsorClass


