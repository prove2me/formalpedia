-- Prove2me | Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
-- name    : SimpleOmega94_SpectralSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:15:05.300749+00:00
-- url     : https://prove2.me/theorems/68ebb709-9f80-5018-a290-080809926f1f
-- title:
--   Spectral spaces, order-$d$ prices, closures, and incidence spaces
-- statement:
--   Core definitions for order-$d$ ($d \ge 2$) Strassen prices $H = D\ln\varphi$ (allowing the degenerate zero price), edge tensors $E_{ij}(q)$, $k$-site polynomial multiplication tensors $M_{\mathrm{out}}(L)$, coordinate tensors, mode relabeling/grouping maps, extra-site closures $\xi$ and the lower extension functional $\beta_H(T)$, complete geodesic spectral spaces $(X, d, H)$, squared-midpoint (CAT(0)) spaces with directional pairing $\langle x, y \rangle_o$ and cluster norms $K_C$, and point--line incidence spaces for $\mathrm{PG}(\ell-1, q)$ and $\mathbb{F}_{q^R}^2$.
-- source:
--   Self-contained proof of omega = 9/4, Sections 1, 3, 5, and 6

import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Definitions.hex_13.hex_e3.Def_mme_duality
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

set_option autoImplicit false

/-! # Spectral spaces, order-`d` prices, closures, and squared-midpoint spaces

Lightweight foundational definitions for Half B (Sections 3–7 of the self-contained
proof of `ω = 9/4`), working over fields `K : Type` (which covers `ZMod p`, its
algebraic closure, finite extensions, and rational/Puiseux function fields after
prime-field specialization). -/

noncomputable section

open PiTensorProduct TensorProduct BigOperators
open scoped Classical

namespace SimpleOmega94

/-! ## Concrete order-`d` tensor constructors -/

/-- Coordinate space family `Fin (n s) → K` indexed by `s : Fin d`. -/
@[reducible]
def finSpace (K : Type) {d : ℕ} (n : Fin d → ℕ) (s : Fin d) : Type :=
  Fin (n s) → K

/-- Package a tensor in `PiTensorProduct K (finSpace K n)` as an `MME.TensorObj K d`. -/
@[reducible]
def mkFinObj (K : Type) [Field K] {d : ℕ} (n : Fin d → ℕ)
    (t : PiTensorProduct K (finSpace K n)) : MME.TensorObj K d where
  V := finSpace K n
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  fin := fun _ => inferInstance
  t := t

/-- Build an order-`d` tensor over `K` from an explicit coordinate array
`c : (∀ s : Fin d, Fin (n s)) → K`. Supports one-line base change `f ∘ c` along any
field homomorphism `f : K →+* L` and evaluation of rational/polynomial tensor families. -/
def coordTensor (K : Type) [Field K] {d : ℕ} (n : Fin d → ℕ)
    (c : (∀ s : Fin d, Fin (n s)) → K) : MME.TensorObj K d :=
  mkFinObj K n <|
    ∑ idx : ∀ s : Fin d, Fin (n s),
      c idx • tprod K (s := finSpace K n) (fun s => Pi.single (idx s) (1 : K))

/-- Edge tensor `E_{ij}(q)` on `Fin d`: if `i ≠ j`, rank-`q` identity matrix between
sites `i` and `j` (dimension `q` at `i, j` and `1` elsewhere); if `i = j`, `oneObj`. -/
def edgeObj (K : Type) [Field K] (d : ℕ) (i j : Fin d) (q : ℕ) : MME.TensorObj K d :=
  if _ : i = j then MME.TensorObj.oneObj
  else
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    mkFinObj K dims <|
      ∑ k : Fin q,
        tprod K (s := finSpace K dims) fun s =>
          if hs : s = i ∨ s = j then
            Pi.single (⟨k.1, by simp only [dims, if_pos hs]; exact k.2⟩ : Fin (dims s)) (1 : K)
          else
            Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)

/-- `k`-site univariate polynomial multiplication `M_out(L)`: inputs `j ≠ out` have
degrees `< L j`, multiplied into output site `out` of degree `< ∑ j ≠ out, L j`. -/
def polyMulKObj (K : Type) [Field K] {k : ℕ} (out : Fin k) (L : Fin k → ℕ) :
    MME.TensorObj K k :=
  let outDim : ℕ := ∑ j ∈ Finset.univ.erase out, L j
  let dims : Fin k → ℕ := fun s => if s = out then outDim else L s
  mkFinObj K dims <|
    ∑ degs : (j : { j : Fin k // j ≠ out }) → Fin (L j.1),
      tprod K (s := finSpace K dims) fun s =>
        if hs : s = out then
          if hlt : (∑ j : { j : Fin k // j ≠ out }, (degs j).1) < dims s then
            Pi.single (⟨∑ j : { j : Fin k // j ≠ out }, (degs j).1, hlt⟩ : Fin (dims s)) (1 : K)
          else 0
        else
          Pi.single (⟨(degs ⟨s, hs⟩).1, by simp only [dims, if_neg hs]; exact (degs ⟨s, hs⟩).2⟩ :
            Fin (dims s)) (1 : K)

/-- Iterated `n`-fold Kronecker power of a tensor object `X : MME.TensorObj K d`. -/
def kronPow {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) : ℕ → MME.TensorObj K d
  | 0 => MME.TensorObj.oneObj
  | n + 1 => MME.TensorObj.kron (kronPow X n) X

/-! ## Relabeling / grouping modes along any map `f : Fin d → Fin d'` -/

private lemma relabelFiber_finite (K : Type) [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (X : MME.TensorObj K d) (j : Fin d') :
    letI := X.acg
    letI := X.mod
    Module.Finite K (PiTensorProduct K (fun i : { i : Fin d // f i = j } => X.V i.1)) := by
  let := X.acg
  let := X.mod
  let := X.fin
  let b : ∀ i : { i : Fin d // f i = j },
      Module.Basis (Module.Free.ChooseBasisIndex K (X.V i.1)) K (X.V i.1) :=
    fun i => Module.Free.chooseBasis K (X.V i.1)
  exact Module.Finite.of_basis (Basis.piTensorProduct b)

/-- Multilinear map grouping modes of `X : MME.TensorObj K d` along `f : Fin d → Fin d'`. -/
def relabelMultilinear (K : Type) [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (X : MME.TensorObj K d) :
    letI := X.acg
    letI := X.mod
    MultilinearMap K X.V
      (PiTensorProduct K (fun j : Fin d' =>
        PiTensorProduct K (fun i : { i : Fin d // f i = j } => X.V i.1))) := by
  letI := X.acg
  letI := X.mod
  refine
    { toFun := fun v =>
        tprod K (fun j : Fin d' => tprod K (fun i : { i : Fin d // f i = j } => v i.1))
      map_update_add' := ?_
      map_update_smul' := ?_ }
  · intro dec m i₀ x y
    let g := fun j : Fin d' =>
      tprod K (fun i : { i : Fin d // f i = j } => m i.1)
    let j₀ : Fin d' := f i₀
    let inner (z : X.V i₀) : PiTensorProduct K (fun i : { i : Fin d // f i = j₀ } => X.V i.1) :=
      tprod K (Function.update (fun i : { i : Fin d // f i = j₀ } => m i.1) ⟨i₀, rfl⟩ z)
    have hupd : ∀ z : X.V i₀,
        (fun j : Fin d' =>
          tprod K (fun i : { i : Fin d // f i = j } => Function.update m i₀ z i.1)) =
        Function.update g j₀ (inner z) := by
      intro z
      funext j
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        dsimp only [inner]
        congr 1; funext ⟨i, hi⟩
        by_cases hii : i = i₀
        · subst hii; simp
        · have hne : (⟨i, hi⟩ : { i : Fin d // f i = j₀ }) ≠ ⟨i₀, rfl⟩ := by
            intro h; exact hii (congrArg Subtype.val h)
          simp [Function.update_of_ne hii, Function.update_of_ne hne]
      · rw [Function.update_of_ne hj]
        dsimp only [g]
        congr 1; funext ⟨i, hi⟩
        have hii : i ≠ i₀ := fun h => hj (hi.symm.trans (congrArg f h))
        simp [Function.update_of_ne hii]
    rw [hupd (x + y), hupd x, hupd y]
    have hinner : inner (x + y) = inner x + inner y := by
      dsimp only [inner]
      exact (tprod K (s := fun i : { i : Fin d // f i = j₀ } => X.V i.1)).map_update_add
        (fun i => m i.1) ⟨i₀, rfl⟩ x y
    rw [hinner]
    exact MultilinearMap.map_update_add (tprod K) g j₀ (inner x) (inner y)
  · intro dec m i₀ c x
    let g := fun j : Fin d' =>
      tprod K (fun i : { i : Fin d // f i = j } => m i.1)
    let j₀ : Fin d' := f i₀
    let inner (z : X.V i₀) : PiTensorProduct K (fun i : { i : Fin d // f i = j₀ } => X.V i.1) :=
      tprod K (Function.update (fun i : { i : Fin d // f i = j₀ } => m i.1) ⟨i₀, rfl⟩ z)
    have hupd : ∀ z : X.V i₀,
        (fun j : Fin d' =>
          tprod K (fun i : { i : Fin d // f i = j } => Function.update m i₀ z i.1)) =
        Function.update g j₀ (inner z) := by
      intro z
      funext j
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        dsimp only [inner]
        congr 1; funext ⟨i, hi⟩
        by_cases hii : i = i₀
        · subst hii; simp
        · have hne : (⟨i, hi⟩ : { i : Fin d // f i = j₀ }) ≠ ⟨i₀, rfl⟩ := by
            intro h; exact hii (congrArg Subtype.val h)
          simp [Function.update_of_ne hii, Function.update_of_ne hne]
      · rw [Function.update_of_ne hj]
        dsimp only [g]
        congr 1; funext ⟨i, hi⟩
        have hii : i ≠ i₀ := fun h => hj (hi.symm.trans (congrArg f h))
        simp [Function.update_of_ne hii]
    rw [hupd (c • x), hupd x]
    have hinner : inner (c • x) = c • inner x := by
      dsimp only [inner]
      exact (tprod K (s := fun i : { i : Fin d // f i = j₀ } => X.V i.1)).map_update_smul
        (fun i => m i.1) ⟨i₀, rfl⟩ c x
    rw [hinner]
    exact MultilinearMap.map_update_smul (tprod K) g j₀ c (inner x)

/-- Relabel and group modes of `X : MME.TensorObj K d` along `f : Fin d → Fin d'`.
Modes mapped to the same target site are tensored together; unused sites get the empty
tensor product `≅ K`. -/
def relabelObj (K : Type) [Field K] {d d' : ℕ}
    (f : Fin d → Fin d') (X : MME.TensorObj K d) : MME.TensorObj K d' :=
  letI := X.acg
  letI := X.mod
  { V := fun j => PiTensorProduct K (fun i : { i : Fin d // f i = j } => X.V i.1)
    acg := fun _ => inferInstance
    mod := fun _ => inferInstance
    fin := fun j => relabelFiber_finite K f X j
    t := PiTensorProduct.lift (relabelMultilinear K f X) X.t }

/-! ## Closures on extra sites `Fin m` -/

/-- Multilinear map applying linear functionals `ξ` on the last `m` modes of `X`. -/
def closureMultilinear {K : Type} [Field K] {d m : ℕ} (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, letI := X.acg; letI := X.mod; X.V (Fin.natAdd d r) →ₗ[K] K) :
    letI := X.acg
    letI := X.mod
    MultilinearMap K X.V (PiTensorProduct K (fun i : Fin d => X.V (Fin.castAdd m i))) := by
  letI := X.acg
  letI := X.mod
  refine
    { toFun := fun v =>
        (∏ r : Fin m, ξ r (v (Fin.natAdd d r))) •
          tprod K (s := fun i : Fin d => X.V (Fin.castAdd m i)) (fun i => v (Fin.castAdd m i))
      map_update_add' := ?_
      map_update_smul' := ?_ }
  · intro dec v i₀ x y
    revert x y
    refine Fin.addCases (m := d) (n := m) ?_ ?_ i₀
    · intro j₀ x y
      have hprod : ∀ z : X.V (Fin.castAdd m j₀),
          (∏ r : Fin m, ξ r (Function.update v (Fin.castAdd m j₀) z (Fin.natAdd d r))) =
          (∏ r : Fin m, ξ r (v (Fin.natAdd d r))) := by
        intro z
        refine Finset.prod_congr rfl fun r _ => ?_
        have hne : Fin.natAdd d r ≠ Fin.castAdd m j₀ := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        rw [Function.update_of_ne hne]
      have hvec : ∀ z : X.V (Fin.castAdd m j₀),
          (fun i : Fin d => Function.update v (Fin.castAdd m j₀) z (Fin.castAdd m i)) =
          Function.update (fun i : Fin d => v (Fin.castAdd m i)) j₀ z := by
        intro z; funext i
        by_cases hij : i = j₀
        · subst hij; simp
        · have hne : Fin.castAdd m i ≠ Fin.castAdd m j₀ := fun heq =>
            hij (Fin.ext (by simpa using congrArg Fin.val heq))
          rw [Function.update_of_ne hne, Function.update_of_ne hij]
      rw [hprod (x + y), hprod x, hprod y, hvec (x + y), hvec x, hvec y,
        MultilinearMap.map_update_add, smul_add]
    · intro r₀ x y
      have hvec : ∀ z : X.V (Fin.natAdd d r₀),
          (fun i : Fin d => Function.update v (Fin.natAdd d r₀) z (Fin.castAdd m i)) =
          (fun i : Fin d => v (Fin.castAdd m i)) := by
        intro z; funext i
        have hne : Fin.castAdd m i ≠ Fin.natAdd d r₀ := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        rw [Function.update_of_ne hne]
      rw [hvec (x + y), hvec x, hvec y, ← add_smul]
      congr 1
      have hsplit : ∀ z : X.V (Fin.natAdd d r₀),
          (∏ r : Fin m, ξ r (Function.update v (Fin.natAdd d r₀) z (Fin.natAdd d r))) =
          ξ r₀ z * ∏ r ∈ Finset.univ.erase r₀, ξ r (v (Fin.natAdd d r)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : Fin.natAdd d r ≠ Fin.natAdd d r₀ := fun heq =>
          (Finset.ne_of_mem_erase hr) (Fin.ext (by
            have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega))
        rw [Function.update_of_ne hne]
      rw [hsplit (x + y), hsplit x, hsplit y, map_add, add_mul]
  · intro dec v i₀ c x
    revert x
    refine Fin.addCases (m := d) (n := m) ?_ ?_ i₀
    · intro j₀ x
      have hprod : ∀ z : X.V (Fin.castAdd m j₀),
          (∏ r : Fin m, ξ r (Function.update v (Fin.castAdd m j₀) z (Fin.natAdd d r))) =
          (∏ r : Fin m, ξ r (v (Fin.natAdd d r))) := by
        intro z
        refine Finset.prod_congr rfl fun r _ => ?_
        have hne : Fin.natAdd d r ≠ Fin.castAdd m j₀ := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        rw [Function.update_of_ne hne]
      have hvec : ∀ z : X.V (Fin.castAdd m j₀),
          (fun i : Fin d => Function.update v (Fin.castAdd m j₀) z (Fin.castAdd m i)) =
          Function.update (fun i : Fin d => v (Fin.castAdd m i)) j₀ z := by
        intro z; funext i
        by_cases hij : i = j₀
        · subst hij; simp
        · have hne : Fin.castAdd m i ≠ Fin.castAdd m j₀ := fun heq =>
            hij (Fin.ext (by simpa using congrArg Fin.val heq))
          rw [Function.update_of_ne hne, Function.update_of_ne hij]
      rw [hprod (c • x), hprod x, hvec (c • x), hvec x,
        MultilinearMap.map_update_smul, smul_comm]
    · intro r₀ x
      have hvec : ∀ z : X.V (Fin.natAdd d r₀),
          (fun i : Fin d => Function.update v (Fin.natAdd d r₀) z (Fin.castAdd m i)) =
          (fun i : Fin d => v (Fin.castAdd m i)) := by
        intro z; funext i
        have hne : Fin.castAdd m i ≠ Fin.natAdd d r₀ := by
          intro heq; have := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
        rw [Function.update_of_ne hne]
      rw [hvec (c • x), hvec x, smul_smul]
      congr 1
      have hsplit : ∀ z : X.V (Fin.natAdd d r₀),
          (∏ r : Fin m, ξ r (Function.update v (Fin.natAdd d r₀) z (Fin.natAdd d r))) =
          ξ r₀ z * ∏ r ∈ Finset.univ.erase r₀, ξ r (v (Fin.natAdd d r)) := by
        intro z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : Fin.natAdd d r ≠ Fin.natAdd d r₀ := fun heq =>
          (Finset.ne_of_mem_erase hr) (Fin.ext (by
            have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega))
        rw [Function.update_of_ne hne]
      rw [hsplit (c • x), hsplit x, map_smul, smul_eq_mul, mul_assoc]

/-- Apply a linear-functional closure `ξ` on the last `m` sites of `X : MME.TensorObj K (d + m)`. -/
def applyClosure {K : Type} [Field K] {d m : ℕ} (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, letI := X.acg; letI := X.mod; X.V (Fin.natAdd d r) →ₗ[K] K) :
    MME.TensorObj K d :=
  letI := X.acg
  letI := X.mod
  letI := X.fin
  { V := fun i => X.V (Fin.castAdd m i)
    acg := fun i => X.acg (Fin.castAdd m i)
    mod := fun i => X.mod (Fin.castAdd m i)
    fin := fun i => X.fin (Fin.castAdd m i)
    t := PiTensorProduct.lift (closureMultilinear X ξ) X.t }

/-! ## Scale-`D` prices and degenerate prices on `Fin d` (`d ≥ 2`) -/

/-- A positive-scale price `H = D · ln φ` on `d ≥ 2` sites over `K`. -/
structure ScalePrice (K : Type) [Field K] (d : ℕ) (hd : 1 < d) where
  scale : ℝ
  scale_pos : 0 < scale
  point : MME.AsymptoticSpectrumPoint (MME.TensorQ K d) (MME.TensorQ.tensorStrassen K d hd)

/-- A price on `d ≥ 2` sites over `K`, allowing the identically-zero degenerate price (`none`). -/
abbrev Price (K : Type) [Field K] (d : ℕ) (hd : 1 < d) := Option (ScalePrice K d hd)

namespace Price

variable {K : Type} [Field K] {d : ℕ} {hd : 1 < d}

/-- Scale `D ≥ 0` of a price (`0` for the degenerate zero price). -/
def scale (P : Price K d hd) : ℝ :=
  match P with
  | none => 0
  | some H => H.scale

/-- Evaluate a price `H(X) = D · ln φ(X)` on a tensor object (`0` on the degenerate price). -/
def eval (P : Price K d hd) (X : MME.TensorObj K d) : ℝ :=
  match P with
  | none => 0
  | some H => H.scale * Real.log (H.point (MME.TensorQ.toQ X))

/-- Bit-price `H_2(X) = H(X) / ln 2`. -/
def evalBits (P : Price K d hd) (X : MME.TensorObj K d) : ℝ :=
  P.eval X / Real.log 2

/-- Pairwise distance `d_H(i, j) = H(E_{ij}(2)) / ln 2` induced by a price `P`. -/
def dist (P : Price K d hd) (i j : Fin d) : ℝ :=
  P.eval (edgeObj K d i j 2) / Real.log 2

/-- Rescale a price by a positive scalar `c > 0`. -/
def rescale (P : Price K d hd) (c : ℝ) (hc : 0 < c) : Price K d hd :=
  match P with
  | none => none
  | some H => some ⟨c * H.scale, mul_pos hc H.scale_pos, H.point⟩

/-- Lower extension functional `β_H(T) = sup_{n ≥ 1, ξ} (1/n) H(ξ(T^{⊗ n}))`
for a tensor `T` on `d + m` sites extending `P` on the first `d` sites. -/
def betaLower (P : Price K d hd) {m : ℕ} (X : MME.TensorObj K (d + m)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (_ : 0 < n),
    let Xn := kronPow X n
    letI := Xn.acg
    letI := Xn.mod
    ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
      (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) }

/-- `P_ext` on `d + m` sites extends `P` on `d` sites if `P_ext` agrees with `P` on all
tensors supported on the first `d` sites (embedded via `Fin.castAdd m`). -/
def Extends {m : ℕ} (P : Price K d hd) (P_ext : Price K (d + m) (by omega)) : Prop :=
  ∀ X : MME.TensorObj K d, X.t ≠ 0 →
    P_ext.eval (relabelObj K (Fin.castAdd m) X) = P.eval X

end Price

/-! ## Spectral spaces and squared-midpoint spaces -/

/-- A complete geodesic spectral space over `K` (Section 3 of the proof):
a complete metric space with unique geodesic segments `[x, y]_t` and compatible prices
on all finite site tuples (`d ≥ 2`). -/
structure SpectralSpace (K : Type) [Field K] where
  carrier : Type
  [metric : MetricSpace carrier]
  [complete : CompleteSpace carrier]
  price : ∀ {d : ℕ} (hd : 1 < d), (Fin d → carrier) → Price K d hd
  price_edge : ∀ {d : ℕ} (hd : 1 < d) (x : Fin d → carrier) (i j : Fin d),
    (price hd x).dist i j = Dist.dist (x i) (x j)
  price_relabel : ∀ {d d' : ℕ} (hd : 1 < d) (hd' : 1 < d')
    (f : Fin d → Fin d') (x : Fin d' → carrier) (X : MME.TensorObj K d),
    X.t ≠ 0 → (price hd (x ∘ f)).eval X = (price hd' x).eval (relabelObj K f X)
  seg : carrier → carrier → ℝ → carrier
  seg_dist_left : ∀ x y t, 0 ≤ t → t ≤ 1 → Dist.dist x (seg x y t) = t * Dist.dist x y
  seg_dist_right : ∀ x y t, 0 ≤ t → t ≤ 1 → Dist.dist (seg x y t) y = (1 - t) * Dist.dist x y
  seg_unique : ∀ x y z t, 0 ≤ t → t ≤ 1 →
    Dist.dist x z = t * Dist.dist x y → Dist.dist z y = (1 - t) * Dist.dist x y → z = seg x y t

attribute [instance] SpectralSpace.metric SpectralSpace.complete

/-- A complete geodesic metric space obeying the squared-midpoint (CAT(0)) inequality
`d(z, [x, y]_{1/2})^2 ≤ 1/2 d(z, x)^2 + 1/2 d(z, y)^2 - 1/4 d(x, y)^2`. -/
class SquaredMidpointSpace (X : Type) [MetricSpace X] where
  complete : CompleteSpace X
  seg : X → X → ℝ → X
  seg_dist_left : ∀ x y t, 0 ≤ t → t ≤ 1 → dist x (seg x y t) = t * dist x y
  seg_dist_right : ∀ x y t, 0 ≤ t → t ≤ 1 → dist (seg x y t) y = (1 - t) * dist x y
  squared_midpoint : ∀ x y z : X,
    dist z (seg x y (1 / 2)) ^ 2 ≤
      (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2

attribute [instance] SquaredMidpointSpace.complete

/-- Directional pairing `⟨x, y⟩_o = lim_{s ↓ 0} (r_x^2 + s^2 r_y^2 - d(x, [o, y]_s)^2) / (2s)`
in a squared-midpoint space (defined via `sSup`, which equals the monotone limit as `s ↓ 0`). -/
def dirPairing {X : Type} [MetricSpace X] [SquaredMidpointSpace X] (o x y : X) : ℝ :=
  sSup { r : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    r = (dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      dist x (SquaredMidpointSpace.seg o y s) ^ 2) / (2 * s) }

/-- Directional cluster norm `K_C = sup_{y ≠ o} (∑_{i ∈ C} ⟨x_i, y⟩_o)_+ / d(o, y)`
for a finite index set `C` (Theorem 5.4). -/
def dirClusterNorm {X : Type} [MetricSpace X] [SquaredMidpointSpace X] {ι : Type}
    (o : X) (x : ι → X) (C : Finset ι) : ℝ :=
  sSup { r : ℝ | ∃ y : X, y ≠ o ∧
    r = max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y }

/-! ## Point–line incidence spaces (Lemma 6.2) -/

/-- A point–line incidence placement in `X` has finite point set `P`, finite line set `L`,
an incidence relation `inc : P → L → Prop`, and placements `px : P → X`, `ly : L → X`. -/
def IncidenceEnergyBound (q : ℕ) (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    {P L : Type} [Fintype P] [Fintype L] (inc : P → L → Prop) [DecidableRel inc]
    (px : P → X) (ly : L → X) : Prop :=
  ∀ o : X,
    (∀ z : X, ∑ p : P, dist o (px p) ^ 2 ≤ ∑ p : P, dist z (px p) ^ 2) →
    let M : ℝ := ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ)
    let A : ℝ := (∑ p : P, dist o (px p) ^ 2) / (Fintype.card P : ℝ)
    let B : ℝ := (∑ l : L, dist o (ly l) ^ 2) / (Fintype.card L : ℝ)
    let e : ℝ := (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) / M
    (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤ e

/-- An incidence space for prime power `q`: a squared-midpoint space obeying
`e ≥ (1 - q^{-1/2})(A + B)` for every placement of:
(I1) points (1-spaces) and lines (2-spaces) of `PG(ℓ-1, q)` (`ℓ ≥ 3`), and
(I2) points of `𝔽_{q^R}^2` (`R ≥ 1`) and affine lines in the `q+1` directions over `𝔽_q`. -/
def IsIncidenceSpace (Fq : Type) [Field Fq] [Fintype Fq]
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X] : Prop :=
  (∀ (ℓ : ℕ), 3 ≤ ℓ →
    haveI : Finite (Submodule Fq (Fin ℓ → Fq)) :=
      Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
        SetLike.coe_injective
    let P := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }
    let L := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }
    letI : Fintype P := Fintype.ofFinite P
    letI : Fintype L := Fintype.ofFinite L
    ∀ (px : P → X) (ly : L → X),
      IncidenceEnergyBound (Fintype.card Fq) X (fun p l => p.1 ≤ l.1) px ly) ∧
  (∀ (R : ℕ), 1 ≤ R →
    ∀ (FQ : Type) [Field FQ] [Fintype FQ] [Algebra Fq FQ],
      Module.finrank Fq FQ = R →
      let P := FQ × FQ
      -- `q + 1` directions over `Fq`: slopes `a ∈ Fq` (`y = a*x + b`) and vertical (`x = b`)
      let L := (Fq × FQ) ⊕ FQ
      let inc : P → L → Prop := fun p l =>
        match l with
        | Sum.inl (a, b) => p.2 = algebraMap Fq FQ a * p.1 + b
        | Sum.inr b => p.1 = b
      ∀ (px : P → X) (ly : L → X),
        IncidenceEnergyBound (Fintype.card Fq) X inc px ly)

end SimpleOmega94


