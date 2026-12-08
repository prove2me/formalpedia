-- Prove2me | Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain
-- name    : HaagEntropic_Chain
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:17.996537+00:00
-- url     : https://prove2.me/theorems/7e9ca9ac-90b2-5499-95d8-a3c6223b91b6
-- title:
--   Translation-invariant spin chains, entropy density, clustering (21), on-site symmetry and anomaly
-- statement:
--   On $A_{\mathbb Z}=\bigotimes_{\mathbb Z}M_d(\mathbb C)$:
--
--   - The translation $\tau^j$ maps $A_S$ to $A_{S+j}$; $\omega$ is **translation invariant** if $\omega\circ\tau=\omega$.
--   - $S_n=S([0,n))_\omega$; the **entropy density** is $s=\lim_nS_n/n$ (Eq. (17)); "$s=0$" is $S_n/n\to0$.
--   - With $D_m=(-m,m]$, $A_{m,n}=(-n,-m]$, $B_{m,n}=(m,n]$ (Eq. (18)): $I(D_m:D_n^c\mid A_{m,n})_\omega=S(D_m\cup A_{m,n})+S(D_m\cup B_{m,n})-S(A_{m,n})-S(B_{m,n})$.
--   - **Clustering (21)**: $\sup_{a\in A_L,b\in A_R,\|a\|,\|b\|\le1}|\omega(a\tau^j(b))-\omega(a)\omega(b)|\to0$ as $j\to\infty$, $L=(-\infty,0]$, $R=[1,\infty)$.
--   - A **projective unitary representation** $U$ of a group $G$ on $\mathbb C^d$ with cocycle $c$: unitary $U(g)$, Borel measurable in $g$, $U(g)U(h)=c(g,h)U(gh)$. The **on-site action** is $\beta(g)=\bigotimes_x\mathrm{Ad}(U_x(g))$; $\omega$ is symmetric if $\omega\circ\beta(g)=\omega$. The symmetry $G\times\mathbb Z$ is **anomalous** if $[c]\ne0$ in $H^2(G,U(1))$: $c$ is not of the form $b(gh)b(g)^{-1}b(h)^{-1}$ with $b:G\to U(1)$ Borel.
--
--   **Formalization Note** The supremum in (21) over the quasi-local algebras equals the supremum over local elements (density and continuity) and is written in $\varepsilon$–$J$ form; norms are operator norms. The cohomology is Moore's Borel-cochain $H^2$, which for Lie groups agrees with the differentiable (locally smooth) cohomology of [70].
-- source:
--   Liu, van Luijk, arXiv:2609.13550v2, Sections 2.2, 2.2.1, Eqs. (17)-(21), pp. 7-8

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin

/-!
Translation-invariant spin chains and the Lieb-Schultz-Mattis data (Liu and van Luijk,
arXiv:2609.13550v2, Sections 2.2 and 2.2.1, Eqs. (17)-(21), pp. 7-8).

* `A_ℤ = ⊗_ℤ M_d(ℂ)`; the translation `τ^j` maps `A_S` onto `A_{S+j}` by relabelling sites.
* `ω` is translation invariant when `ω ∘ τ = ω`.
* `S_n = S([0, n))_ω`; the entropy density is `s = lim S_n / n` (Eq. (17)).
* Half chains `(−∞, 0]`, `(0, ∞)`; `D_m = (−m, m]`, `A_{m,n} = (−n, −m]`, `B_{m,n} = (m, n]` (Eq. (18)).
* The clustering condition (21), with `L = (−∞, 0]`, `R = [1, ∞)`.
* A projective unitary representation `U` of `G` on `ℂ^d` with cocycle `c`
  (`U(g) U(h) = c(g, h) U(gh)`), the on-site action `β(g) = ⊗_x Ad(U_x(g))` and the anomaly
  `[c] ≠ 0` in `H²(G, U(1))` (Borel-measurable cochains, Moore's cohomology).
-/

namespace HaagEntropic

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- The translated region `S + j`. -/
def shiftSet (j : ℤ) (S : Finset ℤ) : Finset ℤ := S.map (Equiv.addRight j).toEmbedding

/-- The configuration on `S` read off a configuration `σ` on `S + j`: `x ↦ σ(x + j)`. -/
def pullConfig (j : ℤ) (S : Finset ℤ) (σ : shiftSet j S → Fin d) : S → Fin d :=
  fun x => σ ⟨(Equiv.addRight j).toEmbedding x.1, Finset.mem_map_of_mem _ x.2⟩

/-- The translation `τ^j : A_S → A_{S+j}` of the quasi-local algebra `A_ℤ`. -/
def shiftAlg (j : ℤ) {S : Finset ℤ} (X : LocalAlg d S) : LocalAlg d (shiftSet j S) :=
  fun σ τ => X (pullConfig j S σ) (pullConfig j S τ)

/-- `ω` is translation invariant: `ω ∘ τ = ω`. -/
def IsTranslationInvariant (ω : QLState ℤ d) : Prop :=
  ∀ (S : Finset ℤ) (X : LocalAlg d S), ω.val (shiftSet 1 S) (shiftAlg 1 X) = ω.val S X

/-- `S_n = S([0, n))_ω` (p. 7). -/
def chainEntropy (ω : QLState ℤ d) (n : ℕ) : ℝ := localEntropy ω (Finset.Ico (0 : ℤ) n)

/-- `ω` has vanishing entropy density, `s = lim_n S_n / n = 0` (Eq. (17)). -/
def ZeroEntropyDensity (ω : QLState ℤ d) : Prop :=
  Filter.Tendsto (fun n : ℕ => chainEntropy ω n / n) Filter.atTop (nhds 0)

/-- Eq. (19) (left-hand side, by Eq. (4)): `I(D_m : D_nᶜ | A_{m,n})_ω = S(D_m ∪ A_{m,n})
+ S(D_m ∪ B_{m,n}) − S(A_{m,n}) − S(B_{m,n})` with `D_m = (−m, m]`, `A_{m,n} = (−n, −m]`,
`B_{m,n} = (m, n]` (Eq. (18)). -/
def cmiChain (ω : QLState ℤ d) (m n : ℕ) : ℝ :=
  localEntropy ω (Finset.Ioc (-(m : ℤ)) m ∪ Finset.Ioc (-(n : ℤ)) (-(m : ℤ)))
    + localEntropy ω (Finset.Ioc (-(m : ℤ)) m ∪ Finset.Ioc (m : ℤ) n)
    - localEntropy ω (Finset.Ioc (-(n : ℤ)) (-(m : ℤ)))
    - localEntropy ω (Finset.Ioc (m : ℤ) n)

/-- The clustering condition (21): `sup_{a ∈ A_L, b ∈ A_R, ‖a‖, ‖b‖ ≤ 1}
|ω(a τ^j(b)) − ω(a) ω(b)| → 0` as `j → ∞`, `L = (−∞, 0]`, `R = [1, ∞)`. The supremum over the
quasi-local algebras equals the supremum over local elements (`a ∈ A_S`, `S ⊆ L` finite, `b ∈ A_T`,
`T ⊆ R` finite) by density and continuity; the norm is the operator norm. -/
def IsClustering (ω : QLState ℤ d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    ∀ (S T : Finset ℤ), (∀ x ∈ S, x ≤ 0) → (∀ y ∈ T, 1 ≤ y) →
      ∀ (X : LocalAlg d S) (Y : LocalAlg d T), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖ω.val (S ∪ shiftSet j T) (ext (S ∪ shiftSet j T) X * ext (S ∪ shiftSet j T) (shiftAlg j Y))
          - ω.val S X * ω.val T Y‖ ≤ ε

/-- `U` is a projective unitary representation of `G` on `ℂ^d` with (Borel) cocycle `c`:
every `U(g)` is unitary, `g ↦ U(g)` is Borel measurable and `U(g) U(h) = c(g, h) U(gh)`. -/
structure IsProjRep {G : Type*} [Group G] [MeasurableSpace G]
    (U : G → Matrix (Fin d) (Fin d) ℂ) (c : G → G → ℂ) : Prop where
  unitary_mem : ∀ g, U g ∈ unitary (Matrix (Fin d) (Fin d) ℂ)
  measurable : ∀ i j, Measurable fun g => U g i j
  cocycle : ∀ g h, U g * U h = c g h • U (g * h)

/-- The symmetry `G × ℤ` is anomalous (p. 8): the class `[c] ∈ H²(G, U(1))` of the cocycle is
nontrivial, i.e. `c` is not a coboundary `c(g, h) = b(gh) b(g)⁻¹ b(h)⁻¹` of a Borel map
`b : G → U(1)`. -/
def IsAnomalous {G : Type*} [Group G] [MeasurableSpace G] (c : G → G → ℂ) : Prop :=
  ¬ ∃ b : G → ℂ, Measurable b ∧ (∀ g, ‖b g‖ = 1) ∧
    ∀ g h, c g h = b (g * h) * (b g)⁻¹ * (b h)⁻¹

/-- `U_S(g) = ⊗_{x ∈ S} U_x(g)` on `⊗_{x ∈ S} ℂ^d`. -/
def onsiteUnitary {G : Type*} (U : G → Matrix (Fin d) (Fin d) ℂ) (g : G) (S : Finset ℤ) :
    LocalAlg d S :=
  fun σ τ => ∏ x : S, U g (σ x) (τ x)

/-- `ω` is symmetric under the on-site action `β(g) = ⊗_x Ad(U_x(g))`: `ω ∘ β(g) = ω` for every
`g`, i.e. `ω(U_S(g) X U_S(g)^*) = ω(X)` on every local algebra (independent of the phases of `U`). -/
def IsOnsiteSymmetric {G : Type*} (U : G → Matrix (Fin d) (Fin d) ℂ) (ω : QLState ℤ d) : Prop :=
  ∀ (g : G) (S : Finset ℤ) (X : LocalAlg d S),
    ω.val S (onsiteUnitary U g S * X * (onsiteUnitary U g S)ᴴ) = ω.val S X

end

end HaagEntropic


