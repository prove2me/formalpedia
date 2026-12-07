-- Prove2me | Definitions.hex_2a.hex_9a.Def_WeilConjectures_CurveTrace_TwistRootModel
-- name    : WeilConjectures_CurveTrace_TwistRootModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:58.032231+00:00
-- url     : https://prove2.me/theorems/2a9a77ac-46ca-548a-991a-62600015e7b9
-- title:
--   A subfield generated over a finite extension of the constants on which a twisted Frobenius endomorphism has a $p^{er}$-th root, and the finite-order automorphism so obtained
-- statement:
--   Let $k$ be a finite field with $p^e$ elements, $K$ an algebraically closed field containing $k$, $F_0$ a field over $k$ and $F$ a field containing $K$ and $F_0$ compatibly, all of characteristic $p$. Let $o,r>0$, let $\theta$ be a $k$-automorphism of $F_0$ with $\theta^o=1$, and $\psi$ a $K$-algebra endomorphism of $F$ with $\psi(x)=\theta(x)^{p^{er}}$ for $x\in F_0$.
--
--   - `rootConstants` ($\mathbb E$): the subfield of $K$ with $p^{ero}$ elements, as an intermediate field of $K/k$.
--   - `rootModel` ($\mathbb C_0$): the compositum $F_0(\mathbb E)$ inside $F$.
--   - `rootFrob`: the $p^{er}$-power Frobenius endomorphism of $F$; `rootFrob_injective`, `rootFrob_iterate` give its injectivity and its iterates.
--   - `psi_constants`: $\psi$ fixes $\mathbb E$. `constants_frob_surjective`: the $p^{er}$-power map is surjective on $\mathbb E$.
--   - `rootSub` ($\mathbb S$): the image of $\mathbb C_0$ under `rootFrob`; `psi_mem_rootSub`: $\psi$ maps $\mathbb C_0$ into $\mathbb S$.
--   - `rootFrobEquiv`: the ring isomorphism $\mathbb C_0\cong\mathbb S$ induced by `rootFrob`. `rootPsi`: $\psi$ as a ring homomorphism $\mathbb C_0\to\mathbb S$.
--   - `rootHom`: the ring endomorphism $\rho$ of $\mathbb C_0$ with $\rho(x)^{p^{er}}=\psi(x)$ (`rootHom_spec`).
--   - `rootHom_algebraMap`, `rootHom_iterate_algebraMap`: $\rho$ restricts to $\theta$ on $F_0$, and $\rho^n$ to $\theta^n$.
--   - `rootFrob_iterate_rootHom`: $(\rho^n y)^{(p^{er})^n}=\psi^n(y)$.
--   - `rootHom_iterate_eq_id`: $\rho^o=\mathrm{id}$.
--   - `rootAut`: $\rho$ as a ring automorphism of $\mathbb C_0$.
--
--   **Formalization Note.** $k$, $K$ are in `Type`, $F_0$, $F$ in an arbitrary universe. Three local notations abbreviate $\mathbb E$, $\mathbb C_0$, $\mathbb S$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[CharP k p]` is not a hypothesis of `rootFrob`, `rootFrob_injective`, `rootFrob_iterate`; `[CharP K p]` is not a hypothesis of `rootFrob`, `rootFrob_injective`, `rootFrob_iterate`; `[CharP F p]` is not a hypothesis of `rootConstants`, `rootModel`, `constants_frob_surjective`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `rootFrob`, `rootFrob_injective`, `rootFrob_iterate`; `(ho : 0 < o)` is not a hypothesis of `rootConstants`, `rootModel`, `psi_constants`, `rootSub`, `rootFrobEquiv`; `(hr : 0 < r)` is not a hypothesis of `rootConstants`, `rootModel`, `rootFrob`, `psi_constants`, `rootSub`, `rootFrob_injective`, `rootFrobEquiv`, `rootFrob_iterate`; `(hθo : θ ^ o = 1)` is not a hypothesis of `rootConstants`, `rootModel`, `psi_constants`, `constants_frob_surjective`, `psi_mem_rootSub`, `rootSub`, `rootFrobEquiv`, `rootPsi`, `rootHom`, `rootHom_spec`, `rootHom_algebraMap`, `rootHom_iterate_algebraMap`, `rootFrob_iterate_rootHom`; `(hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = (algebraMap F₀ F (θ x)) ^ (p ^ (e * r)))` is not a hypothesis of `rootConstants`, `rootModel`, `rootFrob`, `psi_constants`, `constants_frob_surjective`, `rootSub`, `rootFrob_injective`, `rootFrobEquiv`, `rootFrob_iterate`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
import Definitions.hex_60.hex_df.Def_WeilConjectures_CurveTrace_TwistFiniteConstantExtension
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {k : Type} {K : Type} {F₀ F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [CharP F p] (e : ℕ) (he : Nat.card k = p ^ e)
  (o : ℕ) (ho : 0 < o) (r : ℕ) (hr : 0 < r)
  (θ : F₀ ≃ₐ[k] F₀) (hθo : θ ^ o = 1) (ψ : F →ₐ[K] F)
  (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = (algebraMap F₀ F (θ x)) ^ (p ^ (e * r)))


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootConstants : IntermediateField k K := WeilConjectures.CurveTrace.Twist.finiteConstantExtension K p e he (r * o)


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootModel : IntermediateField F₀ F :=
  WeilConjectures.CurveTrace.Twist.constantCompositum (F₀ := F₀) (F := F) (WeilConjectures.CurveTrace.Twist.rootConstants (K := K) p e he o r)

local notation "𝔼" => WeilConjectures.CurveTrace.Twist.rootConstants (k := k) (K := K) p e he o r

local notation "ℂ₀" => WeilConjectures.CurveTrace.Twist.rootModel (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootFrob : F →+* F := iterateFrobenius F p (e * r)

theorem _root_.WeilConjectures.CurveTrace.Twist.psi_constants (a : 𝔼) :
    ψ (algebraMap (𝔼) F a) = algebraMap (𝔼) F a := by
  rw [IsScalarTower.algebraMap_apply (𝔼) K F]
  exact ψ.commutes _

include ho hr in
theorem _root_.WeilConjectures.CurveTrace.Twist.constants_frob_surjective :
    Function.Surjective (iterateFrobenius (𝔼) p (e * r)) := by
  haveI := WeilConjectures.CurveTrace.Twist.finiteConstantExtension_finite K p e he (r * o) (Nat.mul_pos hr ho)
  haveI : CharP (𝔼) p := (algebraMap (𝔼) K).charP (algebraMap (𝔼) K).injective p
  exact Finite.injective_iff_surjective.1 (iterateFrobenius (𝔼) p (e * r)).injective

include ho hr hψ in
theorem _root_.WeilConjectures.CurveTrace.Twist.psi_mem_rootSub (x : F) (hx : x ∈ ℂ₀) :
    ψ x ∈ (ℂ₀).toSubfield.map (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, hb⟩ := WeilConjectures.CurveTrace.Twist.constants_frob_surjective p e he o ho r hr a
    refine Subfield.mem_map.2 ⟨algebraMap (𝔼) F b,
      subset_adjoin F₀ _ ⟨b, rfl⟩, ?_⟩
    rw [WeilConjectures.CurveTrace.Twist.psi_constants, ← hb, iterateFrobenius_def, iterateFrobenius_def, map_pow]
  | algebraMap x =>
    exact Subfield.mem_map.2 ⟨algebraMap F₀ F (θ x),
      (ℂ₀).algebraMap_mem (θ x), by rw [hψ, iterateFrobenius_def]⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootSub : Subfield F := (ℂ₀).toSubfield.map (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)

local notation "𝕊" => WeilConjectures.CurveTrace.Twist.rootSub (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r

theorem _root_.WeilConjectures.CurveTrace.Twist.rootFrob_injective : Function.Injective (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r) :=
  (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r).injective


def _root_.WeilConjectures.CurveTrace.Twist.rootFrobEquiv : ℂ₀ ≃+* 𝕊 :=
  RingEquiv.ofBijective
    (RingHom.codRestrict ((WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r).comp (ℂ₀).toSubfield.subtype)
      (𝕊) (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩))
    ⟨fun x y h => Subtype.ext (WeilConjectures.CurveTrace.Twist.rootFrob_injective p e r (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩

include ho hr hψ in

def _root_.WeilConjectures.CurveTrace.Twist.rootPsi : ℂ₀ →+* 𝕊 :=
  RingHom.codRestrict (ψ.toRingHom.comp (ℂ₀).toSubfield.subtype)
    (𝕊) (fun x => WeilConjectures.CurveTrace.Twist.psi_mem_rootSub p e he o ho r hr θ ψ hψ x x.2)


def _root_.WeilConjectures.CurveTrace.Twist.rootHom : ℂ₀ →+* ℂ₀ :=
  (WeilConjectures.CurveTrace.Twist.rootFrobEquiv (K := K) (F₀ := F₀) (F := F) p e he o r).symm.toRingHom.comp (WeilConjectures.CurveTrace.Twist.rootPsi p e he o ho r hr θ ψ hψ)

theorem _root_.WeilConjectures.CurveTrace.Twist.rootHom_spec (x : ℂ₀) :
    WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ x : F) = ψ x :=
  congrArg Subtype.val ((WeilConjectures.CurveTrace.Twist.rootFrobEquiv (K := K) (F₀ := F₀) (F := F) p e he o r).apply_symm_apply
    (WeilConjectures.CurveTrace.Twist.rootPsi p e he o ho r hr θ ψ hψ x))

theorem _root_.WeilConjectures.CurveTrace.Twist.rootHom_algebraMap (x : F₀) :
    WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ (algebraMap F₀ (ℂ₀) x) =
      algebraMap F₀ (ℂ₀) (θ x) := by
  apply Subtype.ext
  apply WeilConjectures.CurveTrace.Twist.rootFrob_injective p e r
  rw [WeilConjectures.CurveTrace.Twist.rootHom_spec]
  change ψ (algebraMap F₀ F x) = _
  rw [hψ, iterateFrobenius_def]
  rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.rootHom_iterate_algebraMap (n : ℕ) (x : F₀) :
    (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)^[n] (algebraMap F₀ (ℂ₀) x) =
      algebraMap F₀ (ℂ₀) ((θ ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, WeilConjectures.CurveTrace.Twist.rootHom_algebraMap, pow_succ', AlgEquiv.mul_apply]

theorem _root_.WeilConjectures.CurveTrace.Twist.rootFrob_iterate (n : ℕ) (z : F) :
    (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)^[n] z = z ^ ((p ^ (e * r)) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, iterateFrobenius_def, ← pow_mul, pow_succ]

theorem _root_.WeilConjectures.CurveTrace.Twist.rootFrob_iterate_rootHom (n : ℕ) (y : ℂ₀) :
    (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)^[n] ((WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)^[n] y : F) = ψ^[n] (y : F) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have hc : ∀ z : F, (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)^[n] (ψ z) = ψ ((WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)^[n] z) := by
      intro z
      rw [WeilConjectures.CurveTrace.Twist.rootFrob_iterate, WeilConjectures.CurveTrace.Twist.rootFrob_iterate, map_pow]
    rw [Function.iterate_succ_apply' (⇑(WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)) n y,
      Function.iterate_succ_apply (⇑(WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)) n, WeilConjectures.CurveTrace.Twist.rootHom_spec, hc, ih,
      Function.iterate_succ_apply' (⇑ψ) n (y : F)]

include hθo in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootHom_iterate_eq_id (y : ℂ₀) :
    (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)^[o] y = y := by
  let φ₁ : ℂ₀ →ₐ[F₀] ℂ₀ :=
    { toRingHom := (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ) ^ o
      commutes' := fun x => by
        change ((WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ) ^ o) (algebraMap F₀ (ℂ₀) x) = _
        rw [RingHom.coe_pow, WeilConjectures.CurveTrace.Twist.rootHom_iterate_algebraMap, hθo, AlgEquiv.one_apply] }
  have hφ : φ₁ = AlgHom.id F₀ (ℂ₀) := by
    apply adjoin_algHom_ext F₀
    rintro _ ⟨a, rfl⟩
    apply Subtype.ext
    apply (WeilConjectures.CurveTrace.Twist.rootFrob_injective (F := F) p e r).iterate o
    change (WeilConjectures.CurveTrace.Twist.rootFrob (F := F) p e r)^[o] (((WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ) ^ o) _ : F) = _
    rw [RingHom.coe_pow, WeilConjectures.CurveTrace.Twist.rootFrob_iterate_rootHom,
      Function.iterate_fixed (WeilConjectures.CurveTrace.Twist.psi_constants p e he o r ψ a), AlgHom.id_apply, WeilConjectures.CurveTrace.Twist.rootFrob_iterate]
    change algebraMap (𝔼) F a = algebraMap (𝔼) F a ^ _
    have hN : (p ^ (e * r)) ^ o = (Nat.card k) ^ (r * o) := by
      rw [he, ← pow_mul, ← pow_mul, mul_assoc]
    rw [hN, ← map_pow]
    congr 1
    exact Subtype.ext (by
      rw [SubmonoidClass.coe_pow]
      exact (WeilConjectures.CurveTrace.Twist.finiteConstantExtension_pow K p e he (r * o) a).symm)
  have := congrArg (fun φ : ℂ₀ →ₐ[F₀] ℂ₀ => φ y) hφ
  simpa [φ₁, RingHom.coe_pow] using this

include hθo in

def _root_.WeilConjectures.CurveTrace.Twist.rootAut : RingAut (ℂ₀) :=
  RingEquiv.ofBijective (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ) ⟨(WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ).injective,
    fun y => ⟨(WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)^[o - 1] y, by
      rw [← Function.iterate_succ_apply' (⇑(WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)) (o - 1) y,
        Nat.succ_eq_add_one, Nat.sub_add_cancel ho]
      exact WeilConjectures.CurveTrace.Twist.rootHom_iterate_eq_id p e he o ho r hr θ hθo ψ hψ y⟩⟩

section Trace

end Trace

end WeilConjectures.CurveTrace.Twist

end


