-- Prove2me | Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest
-- name    : FebitNonlocal_SelfTest
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:58.994139+00:00
-- url     : https://prove2.me/theorems/3c0feb02-b63c-56e0-979c-b51d8016b55b
-- title:
--   Section F objects: $M_x$, $\mathcal X_i$, $\mathcal Z_i$, Bell operators I and II, $Z_S$, $X_S$, the [SBB23] partially self-tested form, $H^{\rm cond}_i$, junk supports, the setting of Lemmas F.3-F.8
-- statement:
--   **Observables** (B.20)-(B.21), (F.14): $\hat M_x=\hat\Pi^{1_+}_x-\hat\Pi^{1_-}_x$; $\mathcal X_1=(\hat M^{(1)}_0+\hat M^{(1)}_1)/\sqrt2$, $\mathcal Z_1=(\hat M^{(1)}_0-\hat M^{(1)}_1)/\sqrt2$, $\mathcal X_i=\hat M^{(i)}_1$, $\mathcal Z_i=\hat M^{(i)}_0$ ($i\ge2$). **Bell operators** (F.10)-(F.11): $B_{1,2}=\pm(N-1)(M^{(1)}_0+M^{(1)}_1)M^{(2)}_1\cdots M^{(N)}_1+\sum_{i\ge2}(M^{(1)}_0-M^{(1)}_1)M^{(i)}_0$.
--
--   **System ⊗ junk** on a party's space $(S_{iR}\otimes J_{iR})\otimes(S_{iL}\otimes J_{iL})$, $S\cong\mathbb C^2$: $|b\rangle\langle b|\otimes1$, $Z_S\otimes1$, $X_S\otimes1$ with $Z_S=|01\rangle\langle01|-|10\rangle\langle10|$, $X_S=|01\rangle\langle10|+|10\rangle\langle01|$ (B.23); $(\tfrac{X+iY}2\otimes T+\tfrac{X-iY}2\otimes T^\dagger)$ with $\tfrac{X+iY}2=|01\rangle\langle10|$, $\tfrac{X-iY}2=|10\rangle\langle01|$ and $T$ acting on the junk in the order $J_L\otimes J_R$ (F.25); $(|01\rangle+e^{i\varphi}|10\rangle)/\sqrt2\otimes\zeta$ (B.19); the partially self-tested source $(|01\rangle\otimes\zeta^c+|10\rangle\otimes\zeta^a)/\sqrt2$ (F.3).
--
--   **Partially self-tested strategy** (F.3)-(F.4): junk spaces $J_{\theta L}=\ell^2(J_O\theta)$ (own half) and $J_{(\theta+1)R}=\ell^2(J_S\theta)$ (sent half), junk states $\zeta^c_\theta,\zeta^a_\theta$, sources of the form (F.3) and measurements on $(S_{iR}J_{iR})(S_{iL}J_{iL})$. In the fixed loop: the conditional observables and $\mathcal X_i,\mathcal Z_i$; the junk supports (F.22) $J^{c/a}_{iL}=\operatorname{supp}\operatorname{Tr}_{J_{(i+1)R}}|\zeta^{c/a}_i\rangle\langle\zeta^{c/a}_i|$, $J^{c/a}_{iR}=\operatorname{supp}\operatorname{Tr}_{J_{(i-1)L}}|\zeta^{c/a}_{i-1}\rangle\langle\zeta^{c/a}_{i-1}|$; the conditional subspace (F.21)/(F.40) $H^{\rm cond}_i=\operatorname{span}\{|10\rangle\}\otimes J^c_{iR}\otimes J^c_{iL}\oplus\operatorname{span}\{|01\rangle\}\otimes J^a_{iR}\otimes J^a_{iL}$; $J^c_{iL}\otimes J^c_{iR}$ and $J^a_{iL}\otimes J^a_{iR}$; the decomposition property of Lemma F.5 for a pair $(T_i,T_i^{-1})$; $T$ applied to the junk pair $(J_{iL},J_{iR})$ of $\zeta_{i-1}\otimes\zeta_i$; $|\zeta_1\cdots\zeta_N\rangle$ regrouped by party.
--
--   **Section F setting** (pp. 30-34): unit junk states, valid strategy, the coarse-grained measurements (F.4) $\hat\Pi^0=|00\rangle\langle00|\otimes1$, $\hat\Pi^2=|11\rangle\langle11|\otimes1$, $\hat\Pi^{1_+}+\hat\Pi^{1_-}=(|01\rangle\langle01|+|10\rangle\langle10|)\otimes1$ for every input, and reproduction of the trusted distribution of Theorem B.2 in the fixed loop.
--
--   **Formalization Note** The [SBB23] partial self-test (quoted, not proved in the paper) enters only as these hypotheses; "up to local isometries" is absorbed by writing the strategy on the image spaces $\mathbb C^2\otimes J$.
-- source:
--   arXiv:2606.12363v1, Section F, pp. 30-37, Eqs. (B.19)-(B.23), (F.3)-(F.4), (F.10)-(F.14), (F.19)-(F.25), (F.38)-(F.44)

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game

open scoped ComplexConjugate

namespace FebitNonlocal

universe u

/-! ## Conditional observables and Bell operators (Section F, pp. 32-33) -/

section Observables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Conditional observable (B.20), (F.35): `M̂_x = Π̂^{1₊}_x − Π̂^{1₋}_x`. -/
def condObs (P : Outcome → E →L[ℂ] E) : E →L[ℂ] E := P .onePlus - P .oneMinus

/-- `𝒳ᵢ` of (B.21)/(F.14): `𝒳₁ = (M̂^{(1)}_0 + M̂^{(1)}_1)/√2` for the first party (`first = true`,
index `0`), `𝒳ᵢ = M̂^{(i)}_1` otherwise; `M0 = M̂^{(i)}_0`, `M1 = M̂^{(i)}_1`. -/
noncomputable def Xobs (first : Bool) (M0 M1 : E →L[ℂ] E) : E →L[ℂ] E :=
  if first then ((Real.sqrt 2)⁻¹ : ℂ) • (M0 + M1) else M1

/-- `𝒵ᵢ` of (B.21)/(F.14): `𝒵₁ = (M̂^{(1)}_0 − M̂^{(1)}_1)/√2`, `𝒵ᵢ = M̂^{(i)}_0` otherwise. -/
noncomputable def Zobs (first : Bool) (M0 M1 : E →L[ℂ] E) : E →L[ℂ] E :=
  if first then ((Real.sqrt 2)⁻¹ : ℂ) • (M0 - M1) else M0

/-- Ordered product `O_{i₁} ⋯ O_{i_k}` over the parties `i` with `p i`, in increasing order. -/
def partyProd {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (O : Fin N → E →L[ℂ] E) : E →L[ℂ] E :=
  (((List.finRange N).filter fun i => decide (p i)).map O).prod

/-- `𝒳₁ ⋯ 𝒳_N` for observables `M i x = M̂^{(i+1)}_x`. -/
noncomputable def Xprod {N : ℕ} (M : Fin N → Fin 2 → E →L[ℂ] E) : E →L[ℂ] E :=
  partyProd (fun _ => True) fun i => Xobs (decide (i.val = 0)) (M i 0) (M i 1)

/-- Bell operator I (F.10), parties `1, …, N` = indices `0, …, N-1`:
`B₁ = (N−1)(M^{(1)}_0 + M^{(1)}_1) M^{(2)}_1 ⋯ M^{(N)}_1 + Σ_{i≥2} (M^{(1)}_0 − M^{(1)}_1) M^{(i)}_0`. -/
noncomputable def bellI {N : ℕ} (M : Fin N → Fin 2 → E →L[ℂ] E) : E →L[ℂ] E :=
  if h : 0 < N then
    ((N - 1 : ℕ) : ℂ) • ((M ⟨0, h⟩ 0 + M ⟨0, h⟩ 1) * partyProd (fun i => i.val ≠ 0) (fun i => M i 1))
      + ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val ≠ 0), (M ⟨0, h⟩ 0 - M ⟨0, h⟩ 1) * M i 0
  else 0

/-- Bell operator II (F.11):
`B₂ = −(N−1)(M^{(1)}_0 + M^{(1)}_1) M^{(2)}_1 ⋯ M^{(N)}_1 + Σ_{i≥2} (M^{(1)}_0 − M^{(1)}_1) M^{(i)}_0`. -/
noncomputable def bellII {N : ℕ} (M : Fin N → Fin 2 → E →L[ℂ] E) : E →L[ℂ] E :=
  if h : 0 < N then
    -(((N - 1 : ℕ) : ℂ) • ((M ⟨0, h⟩ 0 + M ⟨0, h⟩ 1) *
        partyProd (fun i => i.val ≠ 0) (fun i => M i 1)))
      + ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val ≠ 0), (M ⟨0, h⟩ 0 - M ⟨0, h⟩ 1) * M i 0
  else 0

end Observables

/-! ## System ⊗ junk operators on a party's space `(S_R ⊗ J_R) ⊗ (S_L ⊗ J_L)` -/

section SystemJunk

variable {JR JL : Type*}

/-- `(|b⟩⟨b|_{S_R S_L} ⊗ 1_J) w` for `b = (s_R, s_L)`. -/
def sysProj (b : Fin 2 × Fin 2) (w : (Fin 2 × JR) × (Fin 2 × JL) → ℂ) :
    (Fin 2 × JR) × (Fin 2 × JL) → ℂ :=
  fun p => if (p.1.1, p.2.1) = b then w p else 0

/-- `(Z_S ⊗ 1_J) w`, `Z_S = |01⟩⟨01| − |10⟩⟨10|` on `S_R S_L` (B.23). -/
def ZS (w : (Fin 2 × JR) × (Fin 2 × JL) → ℂ) : (Fin 2 × JR) × (Fin 2 × JL) → ℂ :=
  fun p => if (p.1.1, p.2.1) = (0, 1) then w p else if (p.1.1, p.2.1) = (1, 0) then -w p else 0

/-- `(X_S ⊗ 1_J) w`, `X_S = |01⟩⟨10| + |10⟩⟨01|` on `S_R S_L` (B.23). -/
def XS (w : (Fin 2 × JR) × (Fin 2 × JL) → ℂ) : (Fin 2 × JR) × (Fin 2 × JL) → ℂ :=
  fun p => if (p.1.1, p.2.1) = (0, 1) then w ((1, p.1.2), (0, p.2.2))
    else if (p.1.1, p.2.1) = (1, 0) then w ((0, p.1.2), (1, p.2.2)) else 0

/-- `((X + iY)/2 ⊗ T + (X − iY)/2 ⊗ T†) w` of (F.25)/(F.42), with `(X + iY)/2 = |01⟩⟨10|`,
`(X − iY)/2 = |10⟩⟨01|` on `S_R S_L`, `T : J^c_L ⊗ J^c_R → J^a_L ⊗ J^a_R` acting on the junk in the
order `J_L ⊗ J_R` and `Tinv` its inverse (`= T†` on `J^a_L ⊗ J^a_R`). -/
noncomputable def xtForm (T Tinv : L2 (JL × JR) →L[ℂ] L2 (JL × JR))
    (w : (Fin 2 × JR) × (Fin 2 × JL) → ℂ) : (Fin 2 × JR) × (Fin 2 × JL) → ℂ :=
  fun p => if (p.1.1, p.2.1) = (0, 1) then T (toL2 fun q => w ((1, q.2), (0, q.1))) (p.2.2, p.1.2)
    else if (p.1.1, p.2.1) = (1, 0) then Tinv (toL2 fun q => w ((0, q.2), (1, q.1))) (p.2.2, p.1.2)
    else 0

/-- The vector `|s_R s_L⟩_{S_R S_L} ⊗ u_{J_R} ⊗ w_{J_L}`. -/
def sysJunkVec (b : Fin 2 × Fin 2) (u : JR → ℂ) (w : JL → ℂ) : (Fin 2 × JR) × (Fin 2 × JL) → ℂ :=
  fun p => if (p.1.1, p.2.1) = b then u p.1.2 * w p.2.2 else 0

/-- The closed span of `{u ⊗ w : u ∈ K, w ∈ K'}` in `ℓ²(α × β)`: the Hilbert tensor product
`K ⊗̂ K'` of closed subspaces. -/
noncomputable def subTensor {α β : Type*} (K : Submodule ℂ (L2 α)) (K' : Submodule ℂ (L2 β)) :
    Submodule ℂ (L2 (α × β)) :=
  (Submodule.span ℂ {v | ∃ u ∈ K, ∃ w ∈ K', v = toL2 fun p => u p.1 * w p.2}).topologicalClosure

end SystemJunk

/-- `(|01⟩ + e^{iφ}|10⟩)/√2 ⊗ ζ` on `(S J) ⊗ (S' J')` (B.19), (F.45). -/
noncomputable def bellJunk {JA JB : Type*} (φ : ℝ) (ζ : JA × JB → ℂ) :
    (Fin 2 × JA) × (Fin 2 × JB) → ℂ :=
  fun p => ((Real.sqrt 2)⁻¹ : ℂ) *
    ((if (p.1.1, p.2.1) = (0, 1) then 1 else if (p.1.1, p.2.1) = (1, 0) then
      Complex.exp (Complex.I * φ) else 0) * ζ (p.1.2, p.2.2))

/-- The partially self-tested source (F.3)/(F.38):
`(|01⟩ ⊗ ζ^c + |10⟩ ⊗ ζ^a)/√2` on `(S_{iL} J_{iL}) ⊗ (S_{(i+1)R} J_{(i+1)R})`. -/
noncomputable def partialSource {JA JB : Type*} (ζc ζa : JA × JB → ℂ) :
    (Fin 2 × JA) × (Fin 2 × JB) → ℂ :=
  fun p => ((Real.sqrt 2)⁻¹ : ℂ) *
    (if (p.1.1, p.2.1) = (0, 1) then ζc (p.1.2, p.2.2)
      else if (p.1.1, p.2.1) = (1, 0) then ζa (p.1.2, p.2.2) else 0)

/-! ## Strategies in partially self-tested form -/

/-- An `N`-party loop strategy written on the image spaces of the [SBB23] partial self-test
(Section F, (F.3)-(F.4)): party `θ`'s own half is `S_{θL} ⊗ J_{θL} = ℓ²(Fin 2 × JO θ)`, the half it
sends is `S_{(θ+1)R} ⊗ J_{(θ+1)R} = ℓ²(Fin 2 × JS θ)`, the source is
`(|01⟩ ⊗ ζ^c_θ + |10⟩ ⊗ ζ^a_θ)/√2` (F.3), and party `i` measures on
`(S_{iR} J_{iR}) ⊗ (S_{iL} J_{iL})`. -/
structure PartialFormStrategy (N : ℕ) where
  JO : Fin N → Type u
  JS : Fin N → Type u
  ζc : ∀ θ, L2 (JO θ × JS θ)
  ζa : ∀ θ, L2 (JO θ × JS θ)
  meas : ∀ i θ' : Fin N, Fin 2 → Outcome →
    (L2 ((Fin 2 × JS θ') × (Fin 2 × JO i)) →L[ℂ] L2 ((Fin 2 × JS θ') × (Fin 2 × JO i)))

namespace PartialFormStrategy

variable {N : ℕ} (P : PartialFormStrategy.{u} N)

/-- The underlying local strategy. -/
noncomputable def toStrategy : LocalQStrategy.{u} N where
  ιR := fun θ => Fin 2 × P.JO θ
  ιL := fun θ => Fin 2 × P.JS θ
  ψ := fun θ => toL2 (partialSource (P.ζc θ) (P.ζa θ))
  meas := P.meas

/-- Party `i`'s conditional observable `M̂^{(i)}_x` in the fixed loop. -/
noncomputable def M (i : Fin N) (x : Fin 2) :=
  condObs (P.meas i (loopPerm N i) x)

/-- `𝒳ᵢ` (F.14)/(F.39) in the fixed loop. -/
noncomputable def X (i : Fin N) := Xobs (decide (i.val = 0)) (P.M i 0) (P.M i 1)

/-- `𝒵ᵢ` (F.14)/(F.39) in the fixed loop. -/
noncomputable def Z (i : Fin N) := Zobs (decide (i.val = 0)) (P.M i 0) (P.M i 1)

/-- The junk supports (F.22): `J^c_{iL} = supp Tr_{J_{(i+1)R}} |ζ^c_i⟩⟨ζ^c_i|`. -/
noncomputable def JcL (i : Fin N) : Submodule ℂ (L2 (P.JO i)) := leftSupport (P.ζc i)
/-- `J^a_{iL} = supp Tr_{J_{(i+1)R}} |ζ^a_i⟩⟨ζ^a_i|`. -/
noncomputable def JaL (i : Fin N) : Submodule ℂ (L2 (P.JO i)) := leftSupport (P.ζa i)
/-- `J^c_{iR} = supp Tr_{J_{(i-1)L}} |ζ^c_{i-1}⟩⟨ζ^c_{i-1}|`, a subspace of the junk of the half
sent by `θ = i - 1`. -/
noncomputable def JcR (θ : Fin N) : Submodule ℂ (L2 (P.JS θ)) := rightSupport (P.ζc θ)
/-- `J^a_{iR} = supp Tr_{J_{(i-1)L}} |ζ^a_{i-1}⟩⟨ζ^a_{i-1}|`. -/
noncomputable def JaR (θ : Fin N) : Submodule ℂ (L2 (P.JS θ)) := rightSupport (P.ζa θ)

/-- The conditional subspace (F.21)/(F.40) of party `i` in the fixed loop:
`H^cond_i = span{|10⟩}_{S_{iR}S_{iL}} ⊗ J^c_{iR} ⊗ J^c_{iL} ⊕ span{|01⟩} ⊗ J^a_{iR} ⊗ J^a_{iL}`. -/
noncomputable def Hcond (i : Fin N) :
    Submodule ℂ (L2 ((Fin 2 × P.JS (loopPerm N i)) × (Fin 2 × P.JO i))) :=
  (Submodule.span ℂ
    ({v | ∃ u ∈ P.JcR (loopPerm N i), ∃ w ∈ P.JcL i, v = toL2 (sysJunkVec (1, 0) u w)} ∪
     {v | ∃ u ∈ P.JaR (loopPerm N i), ∃ w ∈ P.JaL i, v = toL2 (sysJunkVec (0, 1) u w)})).topologicalClosure

/-- `J^c_{iL} ⊗ J^c_{iR}` (junk order `L, R` as in Lemma F.5). -/
noncomputable def Kc (i : Fin N) := subTensor (P.JcL i) (P.JcR (loopPerm N i))
/-- `J^a_{iL} ⊗ J^a_{iR}`. -/
noncomputable def Ka (i : Fin N) := subTensor (P.JaL i) (P.JaR (loopPerm N i))

/-- Conclusion of Lemma F.5 for party `i`: `T` is a unitary from `J^c_{iL} ⊗ J^c_{iR}` onto
`J^a_{iL} ⊗ J^a_{iR}` (inverse `Tinv`) and `𝒳ᵢ = (X+iY)/2 ⊗ Tᵢ + (X−iY)/2 ⊗ Tᵢ†` on `H^cond_i`. -/
def IsXDecomp (i : Fin N) (T Tinv : L2 (P.JO i × P.JS (loopPerm N i)) →L[ℂ]
    L2 (P.JO i × P.JS (loopPerm N i))) : Prop :=
  UnitaryBetween T Tinv (P.Kc i) (P.Ka i) ∧ ∀ v ∈ P.Hcond i, ⇑(P.X i v) = xtForm T Tinv ⇑v

/-- `T` applied to the junk pair `(J_{iL}, J_{iR})` of `ζ_{i-1} ⊗ ζ_i`, i.e. on the factors
`J_{iR}` (of `ζ_{i-1}`) and `J_{iL}` (of `ζ_i`); `G` is any map on functions of `J_{iL} × J_{iR}`. -/
noncomputable def midApply (i : Fin N)
    (G : (P.JO i × P.JS (loopPerm N i) → ℂ) → (P.JO i × P.JS (loopPerm N i) → ℂ))
    (v : (P.JO (loopPerm N i) × P.JS (loopPerm N i)) × (P.JO i × P.JS i) → ℂ) :
    (P.JO (loopPerm N i) × P.JS (loopPerm N i)) × (P.JO i × P.JS i) → ℂ :=
  fun p => G (fun q => v ((p.1.1, q.2), (q.1, p.2.2))) (p.2.1, p.1.2)

/-- `|ζ_{i-1}⟩ ⊗ |ζ_i⟩` on `(J_{(i-1)L} J_{iR}) ⊗ (J_{iL} J_{(i+1)R})`. -/
noncomputable def pairVec (ζ : ∀ θ, L2 (P.JO θ × P.JS θ)) (i : Fin N) :
    (P.JO (loopPerm N i) × P.JS (loopPerm N i)) × (P.JO i × P.JS i) → ℂ :=
  fun p => ζ (loopPerm N i) p.1 * ζ i p.2

/-- `|ζ_1 ⋯ ζ_N⟩` regrouped by party: party `i` holds `J_{iL} ⊗ J_{iR}`. -/
noncomputable def junkProd (ζ : ∀ θ, L2 (P.JO θ × P.JS θ)) :
    (∀ i, P.JO i × P.JS (loopPerm N i)) → ℂ :=
  fun f => ∏ j, ζ (loopPerm N j) ((f (loopPerm N j)).1, (f j).2)

/-- The [SBB23] partial self-test hypotheses of Section F (pp. 31-34) for the fixed loop with
phases `φ`: unit junk states, valid strategy, the coarse-grained measurements (F.4)
`Π̂⁰ = |00⟩⟨00| ⊗ 1`, `Π̂² = |11⟩⟨11| ⊗ 1`, `Π̂^{1₊} + Π̂^{1₋} = (|01⟩⟨01| + |10⟩⟨10|) ⊗ 1` for
every input, and reproduction of the trusted distribution of Theorem B.2 (coefficients (B.17)
for party `1`, (B.18) for the others). -/
def SectionFSetting (φ : Fin N → ℝ) : Prop :=
  (∀ θ, ‖P.ζc θ‖ = 1 ∧ ‖P.ζa θ‖ = 1) ∧ P.toStrategy.IsValid ∧
  (∀ i x v, ⇑(P.meas i (loopPerm N i) x .zero v) = sysProj (0, 0) ⇑v ∧
    ⇑(P.meas i (loopPerm N i) x .two v) = sysProj (1, 1) ⇑v ∧
    ⇑((P.meas i (loopPerm N i) x .onePlus + P.meas i (loopPerm N i) x .oneMinus) v) =
      fun p => sysProj (0, 1) ⇑v p + sysProj (1, 0) ⇑v p) ∧
  ∀ a x, P.toStrategy.prob (loopPerm N) a x =
    (qubitStrategy φ (paperCoeffs N)).prob (loopPerm N) a x

end PartialFormStrategy

end FebitNonlocal


