-- Prove2me | Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
-- name    : WeilConjectures_CurveTrace_PerfectBalanced
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:38.052702+00:00
-- url     : https://prove2.me/theorems/b6d6fbd8-8263-5347-8e6c-19d1261947f0
-- title:
--   Tensor product of a right module and a left module over a noncommutative ring, balanced over the ring
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (possibly noncommutative), $M$ a right $A$-module (written as a left $A^{\mathrm{op}}$-module) and $N$ a left $A$-module, both $k$-modules.
--   - `relations`: the $k$-submodule of $M\otimes_kN$ spanned by $(ma)\otimes n-m\otimes(an)$; `Tensor k A M N` $=M\otimes_AN$ is the quotient, with the canonical bilinear map `mk`.
--   - Universal property: a $k$-bilinear map $f:M\times N\to P$ with $f(ma,n)=f(m,an)$ factors uniquely through $M\otimes_AN$ (`lift`, `existsUnique_lift`, `hom_ext`).
--   - Functoriality `map` in compatible $k$-linear maps $M\to M'$, $N\to N'$, with identity and composition laws.
--
--   This is the underived balanced tensor product; no derived or perfect-complex statement is made.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tensor product of a right module and a left module over a noncommutative ring, balanced over the ring -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Balanced

variable (k A M N : Type*) [CommRing k] [Ring A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N]

/-- The `k`-submodule of `M ⊗[k] N` spanned by the balancing relations `(m a) ⊗ n - m ⊗ (a n)`. -/
def relations : Submodule k (M ⊗[k] N) :=
  Submodule.span k {x | ∃ (a : A) (m : M) (n : N),
    x = (MulOpposite.op a • m) ⊗ₜ[k] n - m ⊗ₜ[k] (a • n)}

/-- The balanced tensor product `M ⊗_A N`, as a quotient of `M ⊗[k] N`. -/
abbrev Tensor := (M ⊗[k] N) ⧸ relations k A M N

/-- The canonical `k`-bilinear map `M → N → M ⊗_A N`. -/
def mk : M →ₗ[k] N →ₗ[k] Tensor k A M N :=
  (TensorProduct.mk k M N).compr₂ (relations k A M N).mkQ

variable {k A M N}

lemma mk_balance (a : A) (m : M) (n : N) :
    mk k A M N (MulOpposite.op a • m) n = mk k A M N m (a • n) := by
  change (relations k A M N).mkQ ((MulOpposite.op a • m) ⊗ₜ[k] n) =
    (relations k A M N).mkQ (m ⊗ₜ[k] (a • n))
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a, m, n, rfl⟩

variable {P : Type*} [AddCommGroup P] [Module k P]

/-- The linear map out of `M ⊗_A N` induced by an `A`-balanced `k`-bilinear map. -/
def lift (f : M →ₗ[k] N →ₗ[k] P)
    (hf : ∀ (a : A) (m : M) (n : N), f (MulOpposite.op a • m) n = f m (a • n)) :
    Tensor k A M N →ₗ[k] P :=
  (relations k A M N).liftQ (TensorProduct.lift f) (by
    rw [relations, Submodule.span_le]
    rintro x ⟨a, m, n, rfl⟩
    change (TensorProduct.lift f) (_ - _) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf, sub_self])

@[simp] lemma lift_mk (f : M →ₗ[k] N →ₗ[k] P)
    (hf : ∀ (a : A) (m : M) (n : N), f (MulOpposite.op a • m) n = f m (a • n))
    (m : M) (n : N) : lift f hf (mk k A M N m n) = f m n := rfl

@[ext] theorem hom_ext {f g : Tensor k A M N →ₗ[k] P}
    (h : ∀ m n, f (mk k A M N m n) = g (mk k A M N m n)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (relations k A M N).mkQ_surjective z
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact h m n
  | add x y hx hy => simp only [map_add, hx, hy]

theorem existsUnique_lift (f : M →ₗ[k] N →ₗ[k] P)
    (hf : ∀ (a : A) (m : M) (n : N), f (MulOpposite.op a • m) n = f m (a • n)) :
    ∃! g : Tensor k A M N →ₗ[k] P, ∀ m n, g (mk k A M N m n) = f m n := by
  refine ⟨lift f hf, fun _ _ => rfl, ?_⟩
  intro g hg
  exact hom_ext fun m n => (hg m n).trans (lift_mk f hf m n).symm

variable {M' N' : Type*}
  [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M']
  [AddCommGroup N'] [Module k N'] [Module A N']

/-- The map `M ⊗_A N → M' ⊗_A N'` induced by compatible linear maps. -/
def map (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (a : A) m, f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) n, g (a • n) = a • g n) :
    Tensor k A M N →ₗ[k] Tensor k A M' N' :=
  lift ((mk k A M' N').compl₁₂ f g) (by
    intro a m n
    simp only [LinearMap.compl₁₂_apply, hf, hg]
    exact mk_balance a (f m) (g n))

@[simp] lemma map_mk (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (a : A) m, f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) n, g (a • n) = a • g n) (m : M) (n : N) :
    map f g hf hg (mk k A M N m n) = mk k A M' N' (f m) (g n) := rfl

theorem map_id :
    map (A := A) (LinearMap.id : M →ₗ[k] M) (LinearMap.id : N →ₗ[k] N)
      (fun _ _ => rfl) (fun _ _ => rfl) = LinearMap.id := by
  apply hom_ext
  intro m n
  rfl

variable {M'' N'' : Type*}
  [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M'']
  [AddCommGroup N''] [Module k N''] [Module A N'']

theorem map_comp (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (f' : M' →ₗ[k] M'') (g' : N' →ₗ[k] N'')
    (hf : ∀ (a : A) m, f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) n, g (a • n) = a • g n)
    (hf' : ∀ (a : A) m, f' (MulOpposite.op a • m) = MulOpposite.op a • f' m)
    (hg' : ∀ (a : A) n, g' (a • n) = a • g' n) :
    (map f' g' hf' hg').comp (map f g hf hg) =
      map (f'.comp f) (g'.comp g)
        (fun a m => by simp only [LinearMap.comp_apply, hf, hf'])
        (fun a n => by simp only [LinearMap.comp_apply, hg, hg']) := by
  apply hom_ext
  intro m n
  rfl

end WeilConjectures.CurveTrace.Balanced


