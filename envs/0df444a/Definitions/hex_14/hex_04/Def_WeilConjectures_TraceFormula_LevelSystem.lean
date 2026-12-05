-- Prove2me | Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
-- name    : WeilConjectures_TraceFormula_LevelSystem
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:37:50.792021+00:00
-- url     : https://prove2.me/theorems/1404c94a-1749-43e5-9e60-62a7eb030a9c
-- title:
--   Strict $\ell$-adic systems of matrix complexes over $\mathbb Z/\ell^{\nu+1}$ and their limit over $\mathbb Z_\ell$
-- statement:
--   Fix a prime $\ell$ and ranks $r\colon\mathbb N\to\mathbb N$. Matrix complexes are as in `WeilConjectures_TraceFormula_MatrixComplex`.
--
--   * A **level system** of ranks $r$ consists of matrix complexes $C_\nu$ of ranks $r$ over $\mathbb Z/\ell^{\nu+1}$ for all $\nu\ge 0$, such that the differentials of $C_{\nu+1}$ reduce modulo $\ell^{\nu+1}$ to those of $C_\nu$,
--   $$C_{\nu+1}\otimes_{\mathbb Z/\ell^{\nu+2}}\mathbb Z/\ell^{\nu+1}=C_\nu ,$$
--   together with endomorphisms $\varphi_\nu$ of $C_\nu$ such that $\varphi_{\nu+1}$ reduces to $\varphi_\nu$.
--   * Taking $\ell$-adic limits of the entries gives the **limit complex** $C$ over $\mathbb Z_\ell$ and its limit endomorphism $\Phi$; they reduce to $C_\nu$ and $\varphi_\nu$ modulo $\ell^{\nu+1}$. Extending scalars gives the complex $C\otimes\mathbb Q_\ell$ over $\mathbb Q_\ell$ with endomorphism $\Phi\otimes\mathbb Q_\ell$.
--   * Reduction induces semilinear maps $H^i(C)\to H^i(C_\nu)$ and $H^i(C_{\nu+1})\to H^i(C_\nu)$, hence an additive map
--   $$H^i(C)\longrightarrow\varprojlim_\nu H^i(C_\nu),$$
--   which is shown here to be bijective.
--   * The map $H^i(C)\to H^i(C\otimes\mathbb Q_\ell)$ is a localization at the non-zero elements of $\mathbb Z_\ell$, which gives a $\mathbb Q_\ell$-linear isomorphism $\mathbb Q_\ell\otimes_{\mathbb Z_\ell}H^i(C)\cong H^i(C\otimes\mathbb Q_\ell)$.
--   * The alternating trace $\sum_{i=0}^{N}(-1)^i\operatorname{tr}\big((\Phi^i)^m\big)\in\mathbb Z_\ell$ of the $m$-th power of $\Phi$ is defined.
--
--   A level system is the linear-algebra shadow of a strictly perfect complex of $\ell$-adic sheaves with an endomorphism: it computes cohomology with coefficients $\mathbb Z/\ell^{\nu+1}$, $\mathbb Z_\ell$ and $\mathbb Q_\ell$ at once.
--
--   **Formalization Note.** The file also contains the auxiliary statements used by these definitions: extensionality for $\mathbb Z_\ell$ through the reductions modulo $\ell^{\nu+1}$, and the non-emptiness of an inverse limit of non-empty finite sets indexed by $\mathbb N$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11, pp. 96–97 (complexes $K_n$ of free $\mathbb Z/\ell^{n+1}$-modules with isomorphisms $K_n\otimes\mathbb Z/\ell^n\simeq K_{n-1}$, their limit $K$ over $\mathbb Z_\ell$, and $H^i(K)=\varprojlim H^i(K_n)$), and 4.13, pp. 98–99 (compatible endomorphisms); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter I, §12, Lemma 12.5, pp. 121–122, and Chapter II, §4, proof of Lemma 4.1, pp. 170–171. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strict $\ell$-adic systems of matrix complexes over $\mathbb Z/\ell^{\nu+1}$ and their limit over $\mathbb Z_\ell$ -/

noncomputable section

open CategoryTheory Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

/-- A power of the prime `ℓ` is non-zero. -/
instance neZero_pow (k : ℕ) : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

lemma padic_ext {x y : ℤ_[ℓ]}
    (h : ∀ ν, PadicInt.toZModPow (p := ℓ) (ν + 1) x = PadicInt.toZModPow (p := ℓ) (ν + 1) y) : x = y := by
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  cases k with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ ν => exact h ν

lemma vec_ext {n : ℕ} {x y : Fin n → ℤ_[ℓ]}
    (h : ∀ ν, PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ x = PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ y) : x = y :=
  funext fun j ↦ padic_ext fun ν ↦ congr_fun (h ν) j

lemma mat_ext {m n : Type*} {A B : Matrix m n ℤ_[ℓ]}
    (h : ∀ ν, A.map (PadicInt.toZModPow (p := ℓ) (ν + 1)) = B.map (PadicInt.toZModPow (p := ℓ) (ν + 1))) : A = B :=
  Matrix.ext fun a b ↦ padic_ext fun ν ↦ by
    have := congr_fun (congr_fun (h ν) a) b
    simpa using this

/-- The matrix over `ℤ_[ℓ]` whose entries are the `ℓ`-adic limits of a compatible family of matrices over `ZMod (ℓ ^ (ν + 1))`. -/
def matLim {m n : Type*} (M : ∀ ν, Matrix m n (ZMod (ℓ ^ (ν + 1))))
    (h : ∀ ν, (M (ν + 1)).map (redZ ν) = M ν) : Matrix m n ℤ_[ℓ] :=
  fun a b ↦ padicLimit (fun ν ↦ M ν a b) fun ν ↦ by
    have := congr_fun (congr_fun (h ν) a) b
    simpa using this

lemma matLim_map {m n : Type*} (M : ∀ ν, Matrix m n (ZMod (ℓ ^ (ν + 1))))
    (h : ∀ ν, (M (ν + 1)).map (redZ ν) = M ν) (ν : ℕ) :
    (matLim M h).map (PadicInt.toZModPow (p := ℓ) (ν + 1)) = M ν :=
  Matrix.ext fun _ _ ↦ toZModPow_padicLimit _ _ ν

/-- An inverse system of non-empty finite sets indexed by `ℕ` has a compatible sequence of elements. -/
lemma exists_compat_seq {T : ℕ → Type} [∀ ν, Finite (T ν)] [∀ ν, Nonempty (T ν)]
    (g : ∀ ν, T (ν + 1) → T ν) : ∃ t : ∀ ν, T ν, ∀ ν, g ν (t (ν + 1)) = t ν := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (C := Type) (X := T) fun ν ↦ TypeCat.ofHom (g ν)
  have hfin : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j ↦ (inferInstance : Finite (T j.unop))
  have hne : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j ↦ (inferInstance : Nonempty (T j.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun ν ↦ s (Opposite.op ν), fun ν ↦ ?_⟩
  have := hs (homOfLE (Nat.le_add_right ν 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

/-- A strict `ℓ`-adic system of matrix complexes `C ν` over `ZMod (ℓ ^ (ν + 1))`, compatible under reduction, with compatible endomorphisms `φ ν`. -/
structure LevelSystem (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ → ℕ) where

  C : ∀ ν, MatCx (ZMod (ℓ ^ (ν + 1))) r

  red : ∀ ν i, ((C (ν + 1)).d i).map (redZ ν) = (C ν).d i

  φ : ∀ ν i, Matrix (Fin (r i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1)))
  φ_endo : ∀ ν, (C ν).IsEndo (φ ν)

  φ_red : ∀ ν i, (φ (ν + 1) i).map (redZ ν) = φ ν i

namespace LevelSystem

variable (S : LevelSystem ℓ r)

/-- The limit differentials over `ℤ_[ℓ]`. -/
def D (i : ℕ) : Matrix (Fin (r (i + 1))) (Fin (r i)) ℤ_[ℓ] :=
  matLim (fun ν ↦ (S.C ν).d i) fun ν ↦ S.red ν i

/-- The limit matrix complex over `ℤ_[ℓ]`. -/
def Cz : MatCx ℤ_[ℓ] r where
  d := S.D
  d_d i := mat_ext fun ν ↦ by
    rw [Matrix.map_mul, D, D, matLim_map, matLim_map, (S.C ν).d_d, Matrix.map_zero _ (map_zero _)]

lemma Cz_map (ν i : ℕ) : (S.Cz.d i).map (PadicInt.toZModPow (p := ℓ) (ν + 1)) = (S.C ν).d i :=
  matLim_map (fun ν ↦ (S.C ν).d i) (fun ν ↦ S.red ν i) ν

/-- The limit endomorphism over `ℤ_[ℓ]`. -/
def Φ (i : ℕ) : Matrix (Fin (r i)) (Fin (r i)) ℤ_[ℓ] :=
  matLim (fun ν ↦ S.φ ν i) fun ν ↦ S.φ_red ν i

lemma Φ_map (ν i : ℕ) : (S.Φ i).map (PadicInt.toZModPow (p := ℓ) (ν + 1)) = S.φ ν i :=
  matLim_map (fun ν ↦ S.φ ν i) (fun ν ↦ S.φ_red ν i) ν

lemma Φ_endo : S.Cz.IsEndo S.Φ := fun i ↦ mat_ext fun ν ↦ by
  rw [Matrix.map_mul, Matrix.map_mul, Φ_map, Φ_map, Cz_map]
  exact S.φ_endo ν i

/-- The map `S.Cz.H i → (S.C ν).H i` induced by reduction modulo `ℓ ^ (ν + 1)`. -/
def toLevel (ν i : ℕ) : S.Cz.H i →ₛₗ[PadicInt.toZModPow (p := ℓ) (ν + 1)] (S.C ν).H i :=
  MatCx.Hmap (S.Cz_map ν) i

/-- The map `(S.C (ν + 1)).H i → (S.C ν).H i` induced by reduction modulo `ℓ ^ (ν + 1)`. -/
def redLevel (ν i : ℕ) : (S.C (ν + 1)).H i →ₛₗ[redZ (ℓ := ℓ) ν] (S.C ν).H i :=
  MatCx.Hmap (S.red ν) i

lemma redLevel_toLevel (ν i : ℕ) (x : S.Cz.H i) :
    S.redLevel ν i (S.toLevel (ν + 1) i x) = S.toLevel ν i x := by
  obtain ⟨z, rfl⟩ := S.Cz.cls_surjective i x
  change (S.C ν).cls _ = (S.C ν).cls _
  congr 1
  refine Subtype.ext (funext fun j ↦ ?_)
  exact redZ_toZModPow ν _

/-- The group of compatible families in the cohomology groups `(S.C ν).H i`. -/
def limH (i : ℕ) : AddSubgroup (∀ ν, (S.C ν).H i) where
  carrier := {x | ∀ ν, S.redLevel ν i (x (ν + 1)) = x ν}
  add_mem' {x y} hx hy ν := by simp [map_add, hx ν, hy ν]
  zero_mem' ν := by simp
  neg_mem' {x} hx ν := by simp [map_neg, hx ν]

/-- The map from the cohomology of the limit complex to the compatible families of cohomology classes. -/
def toLim (i : ℕ) : S.Cz.H i →+ S.limH i where
  toFun x := ⟨fun ν ↦ S.toLevel ν i x, fun ν ↦ S.redLevel_toLevel ν i x⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ x y)

lemma toLim_apply (i ν : ℕ) (x : S.Cz.H i) : (S.toLim i x).1 ν =
    S.toLevel ν i x := rfl

lemma toLim_injective (i : ℕ) : Function.Injective (S.toLim i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := S.Cz.cls_surjective i x
  have hν : ∀ ν, (PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ (z : Fin (r i) → ℤ_[ℓ])) ∈ (S.C ν).bd i := by
    intro ν
    have := congr_arg (fun y : S.limH i ↦ y.1 ν) hx
    simp only [toLim_apply, AddSubgroup.coe_zero, Pi.zero_apply] at this
    exact ((S.C ν).cls_eq_zero_iff _).mp this
  rw [MatCx.cls_eq_zero_iff]
  cases i with
  | zero =>
    have : (z : Fin (r 0) → ℤ_[ℓ]) = 0 := vec_ext fun ν ↦ by
      have h := hν ν
      rw [MatCx.bd_zero, Submodule.mem_bot] at h
      rw [h]
      funext j
      simp
    rw [this]
    exact zero_mem _
  | succ i =>
    let T : ℕ → Type := fun ν ↦ {y : Fin (r i) → ZMod (ℓ ^ (ν + 1)) //
      (S.C ν).d i *ᵥ y = PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ (z : Fin (r (i + 1)) → ℤ_[ℓ])}
    have hne : ∀ ν, Nonempty (T ν) := fun ν ↦ by
      obtain ⟨y, hy⟩ := hν ν
      exact ⟨⟨y, hy⟩⟩
    have hfin : ∀ ν, Finite (T ν) := fun ν ↦ inferInstance
    let g : ∀ ν, T (ν + 1) → T ν := fun ν y ↦ ⟨MatCx.vmap (redZ ν) _ y.1, by
      rw [← S.red ν i, ← MatCx.vmap_mulVec, y.2]
      funext j
      exact redZ_toZModPow ν _⟩
    obtain ⟨t, ht⟩ := exists_compat_seq g
    have hc : ∀ j ν, redZ ν ((t (ν + 1)).1 j) = (t ν).1 j := fun j ν ↦ by
      rw [← ht ν]
      rfl
    let y : Fin (r i) → ℤ_[ℓ] := fun j ↦ padicLimit (fun ν ↦ (t ν).1 j) (hc j)
    refine ⟨y, vec_ext fun ν ↦ ?_⟩
    change MatCx.vmap (PadicInt.toZModPow (p := ℓ) (ν + 1)) _ (S.Cz.d i *ᵥ y) = _
    rw [MatCx.vmap_mulVec, Cz_map, ← (t ν).2]
    congr 1
    funext j
    exact toZModPow_padicLimit _ _ ν

lemma toLim_surjective (i : ℕ) : Function.Surjective (S.toLim i) := by
  intro h
  let T : ℕ → Type := fun ν ↦ {y : (S.C ν).cyc i // (S.C ν).cls y = h.1 ν}
  have hne : ∀ ν, Nonempty (T ν) := fun ν ↦ by
    obtain ⟨y, hy⟩ := (S.C ν).cls_surjective i (h.1 ν)
    exact ⟨⟨y, hy⟩⟩
  have hfin : ∀ ν, Finite (T ν) := fun ν ↦ inferInstance
  let g : ∀ ν, T (ν + 1) → T ν := fun ν y ↦ ⟨MatCx.cycMap (S.red ν) i y.1,
    (MatCx.Hmap_cls (S.red ν) y.1).symm.trans ((congrArg (S.redLevel ν i) y.2).trans (h.2 ν))⟩
  obtain ⟨t, ht⟩ := exists_compat_seq g
  have hc : ∀ j ν, redZ ν (((t (ν + 1)).1 : Fin (r i) → ZMod (ℓ ^ (ν + 1 + 1))) j) = ((t ν).1 : Fin (r i) → ZMod (ℓ ^ (ν + 1))) j :=
    fun j ν ↦ by rw [← ht ν]; rfl
  let y : Fin (r i) → ℤ_[ℓ] := fun j ↦ padicLimit (fun ν ↦ ((t ν).1 : Fin (r i) → ZMod (ℓ ^ (ν + 1))) j) (hc j)
  have hy : ∀ ν, PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ y = ((t ν).1 : Fin (r i) → ZMod (ℓ ^ (ν + 1))) := fun ν ↦
    funext fun j ↦ toZModPow_padicLimit _ _ ν
  have hyc : y ∈ S.Cz.cyc i := by
    rw [MatCx.mem_cyc]
    refine vec_ext fun ν ↦ ?_
    change MatCx.vmap (PadicInt.toZModPow (p := ℓ) (ν + 1)) _ (S.Cz.d i *ᵥ y) = _
    rw [MatCx.vmap_mulVec, Cz_map]
    change (S.C ν).d i *ᵥ (PadicInt.toZModPow (p := ℓ) (ν + 1) ∘ y) = _
    rw [hy, (S.C ν).mem_cyc.mp (t ν).1.2]
    funext j
    simp
  refine ⟨S.Cz.cls ⟨y, hyc⟩, Subtype.ext (funext fun ν ↦ ?_)⟩
  rw [toLim_apply, ← (t ν).2]
  change (S.C ν).cls _ = (S.C ν).cls _
  congr 1
  exact Subtype.ext (hy ν)

lemma toLim_bijective (i : ℕ) : Function.Bijective (S.toLim i) :=
  ⟨S.toLim_injective i, S.toLim_surjective i⟩

/-- The limit complex with scalars extended to `ℚ_[ℓ]`. -/
abbrev Cq : MatCx ℚ_[ℓ] r := S.Cz.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])

/-- The limit endomorphism with scalars extended to `ℚ_[ℓ]`. -/
abbrev Φq (i : ℕ) : Matrix (Fin (r i)) (Fin (r i)) ℚ_[ℓ] := (S.Φ i).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])

lemma Φq_endo : S.Cq.IsEndo S.Φq := fun i ↦ by
  change (S.Φ (i + 1)).map _ * (S.Cz.d i).map _ = (S.Cz.d i).map _ * (S.Φ i).map _
  rw [← Matrix.map_mul, ← Matrix.map_mul, S.Φ_endo i]

/-- The `ℤ_[ℓ]`-linear map `S.Cz.H i → S.Cq.H i` induced by `ℤ_[ℓ] → ℚ_[ℓ]`. -/
def gQ (i : ℕ) : S.Cz.H i →ₗ[ℤ_[ℓ]] S.Cq.H i where
  toFun := MatCx.Hmap (C' := S.Cq) (fun _ ↦ rfl) i
  map_add' := map_add _
  map_smul' c x := by
    rw [LinearMap.map_smulₛₗ, RingHom.id_apply, algebraMap_smul]

lemma gQ_cls {i : ℕ} (z : S.Cz.cyc i) :
    S.gQ i (S.Cz.cls z) = S.Cq.cls (MatCx.cycMap (C' := S.Cq) (fun _ ↦ rfl) i z) := rfl

lemma clear_denom {n : ℕ} (w : Fin n → ℚ_[ℓ]) :
    ∃ (b : nonZeroDivisors ℤ_[ℓ]) (z : Fin n → ℤ_[ℓ]),
      algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ z = (b : ℤ_[ℓ]) • w := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) w
  choose z hz using hb
  exact ⟨b, z, funext fun j ↦ hz j⟩

lemma algebraMap_comp_injective {n : ℕ} :
    Function.Injective fun z : Fin n → ℤ_[ℓ] ↦ algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ z := fun _ _ h ↦
  funext fun j ↦ IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] (congr_fun h j)

lemma algebraMap_ne_zero (b : nonZeroDivisors ℤ_[ℓ]) : algebraMap ℤ_[ℓ] ℚ_[ℓ] b ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2

/-- The map `S.gQ i` is a localization at the non-zero-divisors of `ℤ_[ℓ]`. -/
instance isLocalizedModule_gQ (i : ℕ) : IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) (S.gQ i) where
  map_units b := by
    have hc := algebraMap_ne_zero b
    refine (Module.End.isUnit_iff _).2 ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · simp only [Module.algebraMap_end_apply] at hxy
      rw [← algebraMap_smul ℚ_[ℓ] (b : ℤ_[ℓ]) x, ← algebraMap_smul ℚ_[ℓ] (b : ℤ_[ℓ]) y] at hxy
      exact smul_right_injective _ hc hxy
    · refine ⟨(algebraMap ℤ_[ℓ] ℚ_[ℓ] b)⁻¹ • x, ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [← algebraMap_smul ℚ_[ℓ] (b : ℤ_[ℓ]), smul_smul, mul_inv_cancel₀ hc, one_smul]
  surj y := by
    obtain ⟨w, rfl⟩ := S.Cq.cls_surjective i y
    obtain ⟨b, z, hz⟩ := clear_denom (w : Fin (r i) → ℚ_[ℓ])
    have hzc : z ∈ S.Cz.cyc i := by
      rw [MatCx.mem_cyc]
      apply algebraMap_comp_injective
      change MatCx.vmap (algebraMap ℤ_[ℓ] ℚ_[ℓ]) _ (S.Cz.d i *ᵥ z) = _
      rw [MatCx.vmap_mulVec]
      change S.Cq.d i *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ z) = _
      rw [hz, Matrix.mulVec_smul, S.Cq.mem_cyc.mp w.2, smul_zero]
      funext j
      simp
    refine ⟨⟨S.Cz.cls ⟨z, hzc⟩, b⟩, ?_⟩
    change (b : ℤ_[ℓ]) • S.Cq.cls w = S.gQ i (S.Cz.cls ⟨z, hzc⟩)
    rw [gQ_cls, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext hz.symm
  exists_of_eq {x₁ x₂} h := by
    have h0 : S.gQ i (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    suffices ∃ c : nonZeroDivisors ℤ_[ℓ], (c : ℤ_[ℓ]) • (x₁ - x₂) = 0 by
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rw [smul_sub, sub_eq_zero] at hc; exact hc⟩
    obtain ⟨z, hz⟩ := S.Cz.cls_surjective i (x₁ - x₂)
    rw [← hz] at h0 ⊢
    rw [gQ_cls, MatCx.cls_eq_zero_iff] at h0
    change ((algebraMap ℤ_[ℓ] ℚ_[ℓ]) ∘ (z : Fin (r i) → ℤ_[ℓ])) ∈ S.Cq.bd i at h0
    cases i with
    | zero =>
      rw [MatCx.bd_zero, Submodule.mem_bot] at h0
      refine ⟨1, ?_⟩
      rw [OneMemClass.coe_one, one_smul, MatCx.cls_eq_zero_iff, MatCx.bd_zero, Submodule.mem_bot]
      refine algebraMap_comp_injective (h0.trans ?_)
      funext j
      simp
    | succ i =>
      obtain ⟨w, hw⟩ := h0
      obtain ⟨b, y, hy⟩ := clear_denom w
      refine ⟨b, ?_⟩
      rw [← Submodule.Quotient.mk_smul, MatCx.cls_eq_zero_iff]
      refine ⟨y, algebraMap_comp_injective ?_⟩
      change MatCx.vmap (algebraMap ℤ_[ℓ] ℚ_[ℓ]) _ (S.Cz.d i *ᵥ y) = _
      rw [MatCx.vmap_mulVec]
      change S.Cq.d i *ᵥ (algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ y) = _
      rw [hy, Matrix.mulVec_smul]
      change (b : ℤ_[ℓ]) • (S.Cq.d i *ᵥ w) = _
      rw [show S.Cq.d i *ᵥ w = algebraMap ℤ_[ℓ] ℚ_[ℓ] ∘ (z : Fin (r (i + 1)) → ℤ_[ℓ]) from hw]
      funext j
      simp [Algebra.smul_def]

/-- The `ℚ_[ℓ]`-linear isomorphism `ℚ_[ℓ] ⊗[ℤ_[ℓ]] S.Cz.H i ≃ S.Cq.H i`. -/
def ratEquiv (i : ℕ) : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (S.Cz.H i) ≃ₗ[ℚ_[ℓ]] S.Cq.H i :=
  (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] (S.gQ i)).equiv

/-- The alternating trace in `ℤ_[ℓ]` of the `m`-th power of the limit endomorphism, in degrees `≤ N`. -/
def altTraceZ (N m : ℕ) : ℤ_[ℓ] :=
  ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (S.Φ i ^ m)

end LevelSystem

end WeilConjectures.TraceFormula


