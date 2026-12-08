-- Prove2me | Definitions.hex_1d.hex_70.Def_HarrowThesis_WignerEckart_Basic
-- name    : HarrowThesis_WignerEckart_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:40.284484+00:00
-- url     : https://prove2.me/theorems/1d701241-e73c-5041-8f07-db239535bc66
-- title:
--   Representations of $U_d$ and $S_n$ for Chapter 7: intertwiners, all irreps of $U_d$, $M^\lambda_{\mu\nu}$, $N^\lambda_{\mu\nu}$, $U_d\subset U_{d+1}$, $S_k\times S_m\subset S_{k+m}$, interlacing
-- statement:
--   Representations are complex, finite dimensional and unitary (p. 116). The polynomial irrep $Q^d_\lambda$, $\lambda\in\mathbb Z^d_{++}$, is the published Schur module `schurModule λ` with `polynomialRepresentation λ`; the $S_n$-irrep $P_\lambda$ is the published Specht module `spechtSpace λ` with `spechtRepresentation λ`.
--
--   1. `Intertwiners ρ σ` is $\mathrm{Hom}(V,W)^G=\{f : f\circ\rho(g)=\sigma(g)\circ f\ \forall g\}$ (p. 116).
--   2. `RepIso ρ σ` ($V\overset{G}{\cong}W$): a linear isomorphism $\Phi$ with $\Phi\circ\rho(g)=\sigma(g)\circ\Phi$ for all $g$.
--   3. `directSumAction`: $G$ acting summand by summand on $\bigoplus_i V_i$.
--   4. `polyRep λ U` $=q^d_\lambda(U)$; `homAction μ λ U` is $T\mapsto q_\lambda(U)\,T\,q_\mu(U^{-1})$ on $\mathrm{Hom}(Q^d_\mu,Q^d_\lambda)$ (p. 148).
--   5. `DominantWeight d`: triples $(n,p,k)$, $p$ a shape with $n$ boxes and at most $d-1$ rows, $k\in\mathbb Z$, standing for the dominant weight $\nu=p+k(1,\dots,1)\in\mathbb Z^d$ (for $d\ge1$ a bijection onto $\{\nu\in\mathbb Z^d:\nu_1\ge\dots\ge\nu_d\}$, the labels of all irreps of $U_d$); `ratRep ν U` $=\det(U)^k\,q^d_p(U)$ on $Q^d_p$.
--   6. `cgMultiplicity μ ν λ` $=M^\lambda_{\mu\nu}=\dim\mathrm{Hom}(Q^d_\lambda,Q^d_\mu\otimes Q^d_\nu)^{U_d}$ (Eq. (5.4), p. 117).
--   7. `youngSubgroupEmbed k m`: $S_k\times S_m\subset S_{k+m}$, $\sigma$ on $\{1..k\}$, $\tau$ on $\{k+1..k+m\}$ (p. 144); `restrictionMultiplicity μ ν λ` $=N^\lambda_{\mu\nu}=\dim\mathrm{Hom}(P_\mu\hat\otimes P_\nu,P_\lambda{\downarrow})^{S_k\times S_m}$ (Eq. (7.13)).
--   8. `unitaryEmbed U` $=U\oplus I_1$ (Eq. (7.3)) and `restrictedPolyRep λ U` $=q^{d+1}_\lambda(U\oplus I_1)$.
--   9. `Interlaces μ λ` ($\mu\precsim\lambda$): $\lambda_1\ge\mu_1\ge\lambda_2\ge\dots\ge\mu_d\ge\lambda_{d+1}$ (p. 141); `InterlacingShape d λ` the interlacing $\mu\in\mathbb Z^d_{++}$.
--   10. `RemoveBox λ` ($\lambda-\square$, p. 143): the partitions $\mu\vdash n$ whose diagram lies inside that of $\lambda\vdash n+1$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §5.2.1–5.2.2 (pp. 116–118), §7.1.2 (pp. 141, 143), §7.2.1 (p. 144), §7.3.1 (p. 148)

import Mathlib
import Definitions.hex_30.hex_0b.Def_QAlgorithms_Defs_SchurModules
import Definitions.hex_f5.hex_05.Def_QAlgorithms_Defs_SpechtModules

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-!
# Representations of `U_d` and `S_n` for Chapter 7 (Harrow, arXiv:quant-ph/0512255v1)

Representations are complex, finite dimensional and unitary (p. 116). The polynomial irrep
`Q^d_λ`, `λ ∈ ℤ^d_{++}` (p. 141), is the published Young-image Schur module
`QAlgorithms.Schur.schurModule λ` with its action `polynomialRepresentation λ`; a shape
`λ : QAlgorithms.Schur.Partition d n` is a Young diagram with `n` boxes and at most `d` rows, so
`ℤ^d_{++} = ⋃_n I_{d,n}` is `Σ n, Partition d n`. The `S_n`-irrep `P_λ` (p. 143) is the
published Specht module `QAlgorithms.Schur.spechtSpace λ` with action `spechtRepresentation λ`.

* `UnitaryGroup d`: `U_d`, the `d × d` complex unitary matrices.
* `Intertwiners ρ σ`: `Hom(V, W)^G`, the linear maps `f` with `f ∘ ρ g = σ g ∘ f` for all `g`
  (p. 116).
* `RepIso ρ σ`: `V ≅_G W`, a linear isomorphism intertwining the two actions (p. 116).
* `directSumAction ρ`: the action of `G` on `⨁ i, V i`, summand by summand.
* `polyRep λ`: `U ↦ q^d_λ(U)` on `Q^d_λ`.
* `homAction μ λ`: the action `T ↦ q_λ(U) T q_μ(U)^{-1}` of `U_d` on `Hom(Q^d_μ, Q^d_λ)` (p. 148);
  `q_μ(U)^{-1}` is written `q_μ(U^{-1})`.
* `DominantWeight d`: the labels `ν ∈ ℤ^d`, `ν_1 ≥ … ≥ ν_d`, of all irreps of `U_d`
  (polynomial or not), encoded as a triple `(n, p, k)` with `p` a shape of `n` boxes and at most
  `d − 1` rows and `k ∈ ℤ`, standing for `ν = p + k·(1,…,1)` (so `k = ν_d`); for `d ≥ 1` this is
  a bijection onto the dominant weights. `ratModule ν = Q^d_p` and `ratRep ν U = det(U)^k q^d_p(U)`.
* `cgMultiplicity μ ν λ`: `M^λ_{μν} = dim Hom(Q^d_λ, Q^d_μ ⊗ Q^d_ν)^{U_d}` (Eq. (5.4), p. 117).
* `youngSubgroupEmbed k m`: `S_k × S_m ⊂ S_{k+m}`, the permutations leaving `{1,…,k}` and
  `{k+1,…,k+m}` invariant (p. 144); `S_n ⊂ S_{n+1}` (fixing the last point, p. 143) is
  `youngSubgroupEmbed n 1 (σ, 1)`.
* `restrictionMultiplicity μ ν λ`: `N^λ_{μν} = dim Hom(P_μ ⊗̂ P_ν, P_λ↓_{S_k × S_m})^{S_k × S_m}`,
  the multiplicity in Eq. (7.13) (p. 144).
* `unitaryEmbed U = U ⊕ I_1` (Eq. (7.3), p. 141), `U_d ⊂ U_{d+1}`.
* `Interlaces μ λ`: `μ ≾ λ`, i.e. `λ_1 ≥ μ_1 ≥ λ_2 ≥ … ≥ μ_d ≥ λ_{d+1}` (p. 141).
-/

namespace HarrowThesis.WignerEckart

open QAlgorithms.Schur
open scoped TensorProduct DirectSum

/-- `U_d`: the group of `d × d` complex unitary matrices. -/
abbrev UnitaryGroup (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

section General

variable {G V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `Hom(V, W)^G`: linear maps commuting with the two actions (p. 116). -/
def Intertwiners (ρ : G → V →ₗ[ℂ] V) (σ : G → W →ₗ[ℂ] W) : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := {f | ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro f h hf hh g
    rw [LinearMap.add_comp, LinearMap.comp_add, hf g, hh g]
  smul_mem' := by
    intro c f hf g
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf g]

/-- `V ≅_G W`: a linear isomorphism `Φ : V ≃ W` with `Φ ∘ ρ g = σ g ∘ Φ` for every `g`
(p. 116). -/
def RepIso (ρ : G → V →ₗ[ℂ] V) (σ : G → W →ₗ[ℂ] W) : Prop :=
  ∃ Φ : V ≃ₗ[ℂ] W, ∀ g, (Φ : V →ₗ[ℂ] W) ∘ₗ ρ g = σ g ∘ₗ (Φ : V →ₗ[ℂ] W)

/-- The action of `G` on a direct sum `⨁ i, V i`, summand by summand. -/
def directSumAction {ι : Type*} {Vi : ι → Type*} [∀ i, AddCommGroup (Vi i)]
    [∀ i, Module ℂ (Vi i)] (ρ : ∀ i, G → Vi i →ₗ[ℂ] Vi i) (g : G) :
    (⨁ i, Vi i) →ₗ[ℂ] ⨁ i, Vi i :=
  DFinsupp.mapRange.linearMap (fun i => ρ i g)

end General

/-- `q^d_λ(U)`: the action of `U ∈ U_d` on the polynomial irrep `Q^d_λ`. -/
def polyRep {d n : ℕ} (lam : Partition d n) (U : UnitaryGroup d) :
    schurModule lam →ₗ[ℂ] schurModule lam :=
  polynomialRepresentation lam (U : Matrix (Fin d) (Fin d) ℂ)

/-- The action `T ↦ q_λ(U) T q_μ(U)^{-1}` of `U_d` on `Hom(Q^d_μ, Q^d_λ)` (p. 148). -/
def homAction {d m l : ℕ} (mu : Partition d m) (lam : Partition d l) (U : UnitaryGroup d) :
    (schurModule mu →ₗ[ℂ] schurModule lam) →ₗ[ℂ] (schurModule mu →ₗ[ℂ] schurModule lam) :=
  LinearMap.llcomp ℂ _ _ _ (polyRep lam U) ∘ₗ (LinearMap.lcomp ℂ _ (polyRep mu U⁻¹))

/-- Labels of all irreps of `U_d`: `(n, p, k)` stands for the dominant weight
`ν = p + k·(1,…,1) ∈ ℤ^d`, `p` a shape of `n` boxes with at most `d − 1` rows. -/
abbrev DominantWeight (d : ℕ) :=
  Σ n : ℕ, {p : Partition d n // p.val.colLen 0 < d} × ℤ

/-- The carrier `Q^d_p` of the irrep with dominant weight `ν = p + k·(1,…,1)`. -/
abbrev ratModule {d : ℕ} (nu : DominantWeight d) := schurModule nu.2.1.val

/-- The irrep of `U_d` with dominant weight `ν = p + k·(1,…,1)`: `U ↦ det(U)^k q^d_p(U)`. -/
def ratRep {d : ℕ} (nu : DominantWeight d) (U : UnitaryGroup d) :
    ratModule nu →ₗ[ℂ] ratModule nu :=
  ((Matrix.det (U : Matrix (Fin d) (Fin d) ℂ)) ^ nu.2.2) • polyRep nu.2.1.val U

/-- The action `U ↦ q_μ(U) ⊗ q_ν(U)` on `Q^d_μ ⊗ Q^d_ν` (polynomial `ν`). -/
def tensorPolyRep {d m k : ℕ} (mu : Partition d m) (nu : Partition d k) (U : UnitaryGroup d) :
    (schurModule mu ⊗[ℂ] schurModule nu) →ₗ[ℂ] (schurModule mu ⊗[ℂ] schurModule nu) :=
  TensorProduct.map (polyRep mu U) (polyRep nu U)

/-- `M^λ_{μν} = dim Hom(Q^d_λ, Q^d_μ ⊗ Q^d_ν)^{U_d}` (Eq. (5.4), p. 117), the
Littlewood–Richardson coefficient. -/
def cgMultiplicity {d m k n : ℕ} (mu : Partition d m) (nu : Partition d k)
    (lam : Partition d n) : ℕ :=
  Module.finrank ℂ (Intertwiners (polyRep lam) (tensorPolyRep mu nu))

/-- `S_k × S_m ⊂ S_{k+m}`: `σ` permutes `{1,…,k}`, `τ` permutes `{k+1,…,k+m}` (p. 144). -/
def youngSubgroupEmbed (k m : ℕ) (g : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + m)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr g.1 g.2)

/-- The action `(σ, τ) ↦ P_μ(σ) ⊗ P_ν(τ)` of `S_k × S_m` on `P_μ ⊗̂ P_ν`. -/
def outerSpechtRep {d k m : ℕ} (mu : Partition d k) (nu : Partition d m)
    (g : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    (spechtSpace mu ⊗[ℂ] spechtSpace nu) →ₗ[ℂ] (spechtSpace mu ⊗[ℂ] spechtSpace nu) :=
  TensorProduct.map (spechtRepresentation mu g.1) (spechtRepresentation nu g.2)

/-- `N^λ_{μν}`: the multiplicity of `P_μ ⊗̂ P_ν` in `P_λ↓_{S_k × S_m}` (Eq. (7.13), p. 144),
as `dim Hom(P_μ ⊗̂ P_ν, P_λ)^{S_k × S_m}`. -/
def restrictionMultiplicity {d k m : ℕ} (mu : Partition d k) (nu : Partition d m)
    (lam : Partition d (k + m)) : ℕ :=
  Module.finrank ℂ (Intertwiners (outerSpechtRep mu nu)
    (fun g => spechtRepresentation lam (youngSubgroupEmbed k m g)))

/-- `U ⊕ I_1` (Eq. (7.3), p. 141): `U_d ⊂ U_{d+1}` as the unitaries fixing `|d+1⟩`. -/
def unitaryEmbed {d : ℕ} (U : UnitaryGroup d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (U : Matrix (Fin d) (Fin d) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))

/-- `q^{d+1}_λ(U ⊕ I_1)`: the restriction of `Q^{d+1}_λ` to `U_d` (p. 141). -/
def restrictedPolyRep {d n : ℕ} (lam : Partition (d + 1) n) (U : UnitaryGroup d) :
    schurModule lam →ₗ[ℂ] schurModule lam :=
  polynomialRepresentation lam (unitaryEmbed U)

/-- `μ ≾ λ` (p. 141): `λ_1 ≥ μ_1 ≥ λ_2 ≥ … ≥ μ_d ≥ λ_{d+1}`, row lengths indexed from `0`
(rows beyond the `d`-th of `μ` and the `(d+1)`-th of `λ` are empty). -/
def Interlaces {d m n : ℕ} (mu : Partition d m) (lam : Partition (d + 1) n) : Prop :=
  ∀ i : ℕ, lam.val.rowLen (i + 1) ≤ mu.val.rowLen i ∧ mu.val.rowLen i ≤ lam.val.rowLen i

/-- The `U_d`-irreps `μ ∈ ℤ^d_{++}` with `μ ≾ λ`, indexed with their box count. -/
abbrev InterlacingShape (d : ℕ) {n : ℕ} (lam : Partition (d + 1) n) :=
  Σ m : ℕ, {mu : Partition d m // Interlaces mu lam}

/-- `λ − □` (p. 143): the partitions `μ ⊢ n` obtained from `λ ⊢ n + 1` by removing one box,
i.e. whose diagram lies inside that of `λ`. -/
abbrev RemoveBox {n : ℕ} (lam : Partition (n + 1) (n + 1)) :=
  {mu : Partition n n // mu.val ≤ lam.val}

end HarrowThesis.WignerEckart


