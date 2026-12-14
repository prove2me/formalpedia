-- Prove2me | Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul
-- name    : SimpleOmega94_PolyMul
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T06:59:32.639857+00:00
-- url     : https://prove2.me/theorems/33e04d62-9ed7-57ee-977d-7b5efd96e187
-- title:
--   Order-3 shared-leg tensor constructors and univariate polynomial multiplication spectral profiles
-- statement:
--   We define the basic order-$3$ tensor constructors and spectral profiles over an arbitrary field $K$ used in the $k$-star upper bound ($\omega_K \le \frac{9}{4}$):
--
--   1. Explicit three-mode tensor constructors (`mkSpaces`, `mkObj`, `mkVec`) and the binary shared-leg direct sum `shared0Add` combining two tensors on modes $1$ and $2$ while sharing mode $0$.
--   2. The univariate polynomial multiplication tensor $M(a, b) := \sum_{i < a}\sum_{j < b} e_i \otimes e_j \otimes e_{i+j}$ (`polyMulObj`) in $K^a \otimes K^b \otimes K^{a+b}$.
--   3. The mode-permutation pushforward `permPoint` of a Strassen spectral point $\varphi$ along $\sigma \in S_3$.
--   4. For a spectral point $\varphi$, the normalized asymptotic polynomial multiplication profile
--
--   $$\mathrm{polyProfileVal}(\varphi, x, y) := \sup_{N \ge 1} \frac{\varphi(M(\lfloor Nx \rfloor, \lfloor Ny \rfloor))}{N},$$
--
--   together with its reparametrized concave slice $F_\varphi(t) := \mathrm{polyProfileVal}(\varphi, 1, t)^{1/\theta_3(\varphi)}$, asymptotic slope $\sigma_\varphi := \inf_{t > 0} F_\varphi(t)/t$, and normalized intercept $\beta_\varphi := \bigl(\sup_{t > 0}(F_\varphi(t) - \sigma_\varphi t)\bigr)/\sigma_\varphi$.
-- source:
--   Self-contained proof of ω = 9/4, Section 2 (Lemma 2.1 and Theorem 2.2 polynomial multiplication profiles)

import Definitions.hex_9c.hex_8d.Def_mme_tensor_bridge

set_option autoImplicit false

universe u

open MME PiTensorProduct BigOperators

namespace SimpleOmega94

/-! # Order-3 tensor constructors and univariate polynomial multiplication profiles

Lightweight, sorry-free definitions supporting the $k$-star upper bound ($\omega_F \le 9/4$):
* `mkSpaces` / `mkObj` / `mkVec`: build an order-3 `TensorObj` from three explicit spaces;
* `shared0Add`: direct sum on modes `1` and `2` sharing mode `0`;
* `polyMulObj`: univariate polynomial multiplication tensor of degrees `< a` (mode `0`) and
  `< b` (mode `1`) into degree `< a + b` (mode `2`);
* `permPoint`: pushforward of a spectral point `φ` along a mode permutation `σ : Equiv.Perm (Fin 3)`;
* `polyProfileVal`, `polyF`, `polySlope`, `polyIntercept`: normalized asymptotic spectral profile,
  reparametrized concave profile $F(t) = \exp(P(1, t)/d(1,2))$, asymptotic slope $\sigma$, and
  normalized intercept $\beta$.
-/

/-- Mode spaces built from three explicit vector spaces. -/
@[reducible] def mkSpaces (V0 V1 V2 : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => V0
  | ⟨1, _⟩ => V1
  | ⟨2, _⟩ => V2

@[reducible] instance mkSpaces_acg (V0 V1 V2 : Type u)
    [AddCommGroup V0] [AddCommGroup V1] [AddCommGroup V2] (s : Fin 3) :
    AddCommGroup (mkSpaces V0 V1 V2 s) :=
  match s with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

@[reducible] instance mkSpaces_mod (K : Type u) [Field K] (V0 V1 V2 : Type u)
    [AddCommGroup V0] [Module K V0]
    [AddCommGroup V1] [Module K V1]
    [AddCommGroup V2] [Module K V2] (s : Fin 3) :
    Module K (mkSpaces V0 V1 V2 s) :=
  match s with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

instance mkSpaces_fin (K : Type u) [Field K] (V0 V1 V2 : Type u)
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
    [AddCommGroup V2] [Module K V2] [Module.Finite K V2] (s : Fin 3) :
    Module.Finite K (mkSpaces V0 V1 V2 s) :=
  match s with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

/-- Construct an order-3 `TensorObj` from three explicit spaces and a tensor element. -/
@[reducible] def mkObj (K : Type u) [Field K] (V0 V1 V2 : Type u)
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
    [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
    (t : PiTensorProduct K (mkSpaces V0 V1 V2)) : TensorObj K 3 where
  V := mkSpaces V0 V1 V2
  t := t

/-- Helper to build a dependent triple `(v0, v1, v2)` in `mkSpaces V0 V1 V2`. -/
@[reducible] def mkVec {V0 V1 V2 : Type u} (v0 : V0) (v1 : V1) (v2 : V2) :
    ∀ s : Fin 3, mkSpaces V0 V1 V2 s
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2

/-- Direct sum of two order-3 tensors on modes `1` and `2`, sharing mode `0`. -/
noncomputable def shared0Add {K : Type u} [Field K]
    {V0 V1₁ V2₁ V1₂ V2₂ : Type u}
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1₁] [Module K V1₁] [Module.Finite K V1₁]
    [AddCommGroup V2₁] [Module K V2₁] [Module.Finite K V2₁]
    [AddCommGroup V1₂] [Module K V1₂] [Module.Finite K V1₂]
    [AddCommGroup V2₂] [Module K V2₂] [Module.Finite K V2₂]
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) : TensorObj K 3 :=
  let inc₁ : ∀ s : Fin 3, mkSpaces V0 V1₁ V2₁ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
    fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.inl K V1₁ V1₂
      | ⟨2, _⟩ => LinearMap.inl K V2₁ V2₂
  let inc₂ : ∀ s : Fin 3, mkSpaces V0 V1₂ V2₂ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
    fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.inr K V1₁ V1₂
      | ⟨2, _⟩ => LinearMap.inr K V2₁ V2₂
  mkObj K V0 (V1₁ × V1₂) (V2₁ × V2₂) (PiTensorProduct.map inc₁ t₁ + PiTensorProduct.map inc₂ t₂)

/-- Univariate polynomial multiplication tensor on `(Fin a → K) ⊗ (Fin b → K) ⊗ (Fin (a + b) → K)`:
`∑_{i < a} ∑_{j < b} e_i ⊗ e_j ⊗ e_{i + j}`. -/
noncomputable def polyMulObj (K : Type u) [Field K] (a b : ℕ) : TensorObj K 3 :=
  mkObj K (Fin a → K) (Fin b → K) (Fin (a + b) → K)
    (∑ i : Fin a, ∑ j : Fin b,
      tprod K (mkVec
        (Pi.single i (1 : K))
        (Pi.single j (1 : K))
        (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K))))

/-- Pushforward of a spectral point `φ` along a mode permutation `σ : Equiv.Perm (Fin 3)`. -/
noncomputable def permPoint {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (σ : Equiv.Perm (Fin 3)) :
    AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K) where
  toRingHom := φ.toRingHom.comp (TensorQ.permAut σ)
  monotone' := fun h => φ.monotone' (TensorQ.permAut_le σ h)

/-- Normalized asymptotic spectral profile of univariate polynomial multiplication:
`polyProfileVal φ x y = sSup_{N ≥ 1} φ(polyMulObj K ⌊N x⌋ ⌊N y⌋) / N`. -/
noncomputable def polyProfileVal {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (x y : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ N : ℕ, 1 ≤ N ∧
    r = φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) }

/-- Reparametrized concave slice $F_\varphi(t) := \mathrm{polyProfileVal}(\varphi, 1, t)^{1/\theta_3(\varphi)}$. -/
noncomputable def polyF {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (t : ℝ) : ℝ :=
  (polyProfileVal φ 1 t) ^ (((mmTensorData K).θ₃ φ)⁻¹)

/-- Asymptotic slope $\sigma_\varphi := \inf_{t > 0} F_\varphi(t) / t$. -/
noncomputable def polySlope {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) : ℝ :=
  sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = polyF φ t / t }

/-- Normalized intercept $\beta_\varphi := \bigl(\sup_{t > 0} (F_\varphi(t) - \sigma_\varphi t)\bigr) / \sigma_\varphi$. -/
noncomputable def polyIntercept {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) : ℝ :=
  sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = polyF φ t - polySlope φ * t } / polySlope φ

end SimpleOmega94


