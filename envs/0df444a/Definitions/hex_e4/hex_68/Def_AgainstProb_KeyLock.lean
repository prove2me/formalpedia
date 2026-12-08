-- Prove2me | Definitions.hex_e4.hex_68.Def_AgainstProb_KeyLock
-- name    : AgainstProb_KeyLock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:31.005235+00:00
-- url     : https://prove2.me/theorems/e468cc4a-3c89-5868-9530-ec1eed6fe675
-- title:
--   The key-lock GPT: lock systems (Definition C.7), key systems (Definition C.8) and their composite (Definition C.9)
-- statement:
--   $L^1([0,1])$ is `Lp ℝ 1` of Lebesgue measure on $[0,1]$. For a bit string $s\in\{0,1\}^*$, $0.s=\sum_is_i2^{-(i+1)}$, $I_s=[0.s,0.s+2^{-|s|}]$ and $\chi_{I_s}$ is its indicator.
--
--   1. **Key system (Definition C.8).** $V_K=L^1([0,1])$, $S_K=\operatorname{conv}\{\chi_{I_s}/|I_s|\}$, $\mathbf 1_K(f)=\int_{[0,1]}f$. $\mathcal E_K$ is the convex hull of the effects $\sum_{s\in R}E^{n\to s}_K$ with $R\subseteq\{0,1\}^n$, where $E^{n\to s}_K(f)=\int_{I_s}f$ (C.23).
--   2. **Lock system (Definition C.7).** $V_L=L^1([0,1])\oplus\mathbb R$, $S_L=\{(f,1):f\in\operatorname{conv}(\{\chi_{I_s}\}\cup\{0\})\}$, $\mathbf 1_L(f,c)=c$. $\mathcal E_L$ is the convex hull of $E^{s\to\checkmark}_L(f,c)=|I_s|^{-1}\int_{I_s}f$ (C.14) and $E^{s\to\times}_L=\mathbf 1_L-E^{s\to\checkmark}_L$ (C.15).
--   3. **Composite (Definition C.9).** $V_{KL}=V_K\otimes V_L$ (algebraic tensor product over $\mathbb R$), $\imath=\otimes$, $S_{KL}=\operatorname{conv}(S_K\otimes S_L)$, $\mathbf 1_{KL}=\mathbf 1_K\otimes\mathbf 1_L$. $\mathcal E_{KL}$ is the set of linear functionals $E$ with $E(S_{KL})\subseteq[0,1]$ that equal $\sum_ip_iE_{K,i}\otimes E_{L,i}$ or $\mathbf 1_{KL}-\sum_ip_iE_{K,i}\otimes E_{L,i}$ with $p_i\ge0$, $E_{K,i}\in\mathcal E_K$, $E_{L,i}\in\mathcal E_L$ (C.26). Product effects are $E_K\otimes E_L:v\otimes w\mapsto E_K(v)E_L(w)$.
--   4. `keyLock` is the bipartite system $(K,L,KL,\otimes,E_K\otimes E_L)$.
-- source:
--   arXiv:2601.18872v2, Appendix C.2, Definitions C.7-C.9, (C.13)-(C.15), (C.22)-(C.26), pp. 33-35

import Mathlib
import Definitions.hex_5b.hex_53.Def_AgainstProb_GPT

/-!
The key-lock GPT of Hausmann and Renner, arXiv:2601.18872v2, Appendix C.2 (pp. 32-36):
lock systems (Definition C.7, (C.13)-(C.15)), key systems (Definition C.8, (C.22)-(C.23)) and
their composition (Definition C.9, (C.26)).

Conventions.
* `L¹([0,1])` is `Lp ℝ 1` for Lebesgue measure restricted to `[0,1]` (a.e. classes).
* For a bit string `s ∈ {0,1}*` (a `List Bool`, first bit first), `0.s = Σ_i s_i 2^{−(i+1)}` and
  `I_s = [0.s, 0.s + 2^{−|s|}]`, `|I_s| = 2^{−|s|}`; `I_∅ = [0,1]`. `χ_{I_s}` is its indicator.
* `∫_{I} f` for `f ∈ L¹([0,1])` and `I ⊆ [0,1]` is the set integral.
* `V_L = L¹([0,1]) ⊕ ℝ` is the product `L¹([0,1]) × ℝ`; `V_KL = V_K ⊗ V_L` is the algebraic tensor
  product over `ℝ`, `ı = ⊗`, and `E_K ⊗ E_L` is the functional `v ⊗ w ↦ E_K(v) E_L(w)`.
-/

noncomputable section

namespace AgainstProb

open MeasureTheory
open scoped ENNReal TensorProduct

/-- Lebesgue measure on `[0,1]`. -/
abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `L¹([0,1])`. -/
abbrev L1I : Type := Lp ℝ 1 unitMeasure

/-- `0.s`, the number with binary expansion `0.s`. -/
def dyLeft : List Bool → ℝ
  | [] => 0
  | b :: s => (if b then 1 / 2 else 0) + dyLeft s / 2

/-- `I_s = [0.s, 0.s + 2^{−|s|}]`. -/
def dyI (s : List Bool) : Set ℝ := Set.Icc (dyLeft s) (dyLeft s + (1 / 2 : ℝ) ^ s.length)

/-- `χ_{I_s} ∈ L¹([0,1])`. -/
def chiI (s : List Bool) : L1I :=
  indicatorConstLp 1 (s := dyI s) measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)

/-- `f ↦ ∫_I f` on `L¹([0,1])`. -/
def intOver (I : Set ℝ) : Module.Dual ℝ L1I where
  toFun f := ∫ x in I, f x ∂unitMeasure
  map_add' f g := by
    have h : (fun x => ((f + g : L1I) : ℝ → ℝ) x) =ᵐ[unitMeasure.restrict I]
        fun x => (f : ℝ → ℝ) x + (g : ℝ → ℝ) x :=
      ae_restrict_le (Lp.coeFn_add f g)
    rw [integral_congr_ae h, integral_add (L1.integrable_coeFn f).restrict
      (L1.integrable_coeFn g).restrict]
  map_smul' c f := by
    have h : (fun x => ((c • f : L1I) : ℝ → ℝ) x) =ᵐ[unitMeasure.restrict I]
        fun x => c • (f : ℝ → ℝ) x :=
      ae_restrict_le (Lp.coeFn_smul c f)
    rw [integral_congr_ae h, integral_smul]
    rfl

/-! ### Key systems (Definition C.8) -/

/-- `E^{n→s}_K(f) = ∫_{I_s} f` (C.23). -/
def keyEff (s : List Bool) : Module.Dual ℝ L1I := intOver (dyI s)

/-- `1_K(f) = ∫_{[0,1]} f`. -/
def keyUnit : Module.Dual ℝ L1I := intOver (Set.Icc 0 1)

/-- The key system `K`: `S_K = conv{χ_{I_s}/|I_s|}` (C.22), `1_K(f) = ∫_{[0,1]} f`, `E_K` the convex
hull of the effects `Σ_{s ∈ R} E^{n→s}_K`, `R ⊆ {0,1}^n`. -/
def keySystem : GPTData where
  V := L1I
  S := convexHull ℝ (Set.range fun s : List Bool => ((2 : ℝ) ^ s.length) • chiI s)
  unit := keyUnit
  E := convexHull ℝ {e | ∃ (n : ℕ) (R : Finset (List Bool)),
    (∀ s ∈ R, s.length = n) ∧ e = ∑ s ∈ R, keyEff s}

/-! ### Lock systems (Definition C.7) -/

/-- `E^{s→✓}_L(f, c) = |I_s|^{−1} ∫_{I_s} f` (C.14). -/
def lockOpen (s : List Bool) : Module.Dual ℝ (L1I × ℝ) :=
  ((2 : ℝ) ^ s.length) • (intOver (dyI s)).comp (LinearMap.fst ℝ L1I ℝ)

/-- `1_L(f, c) = c`. -/
def lockUnit : Module.Dual ℝ (L1I × ℝ) := LinearMap.snd ℝ L1I ℝ

/-- `E^{s→×}_L = 1_L − E^{s→✓}_L` (C.15). -/
def lockClosed (s : List Bool) : Module.Dual ℝ (L1I × ℝ) := lockUnit - lockOpen s

/-- The lock system `L`: `V_L = L¹([0,1]) ⊕ ℝ`, `S_L = {(f, 1) | f ∈ conv({χ_{I_s}} ∪ {0})}` (C.13),
`1_L(f, c) = c`, `E_L` the convex hull of the effects `E^{s→✓}_L`, `E^{s→×}_L`. -/
def lockSystem : GPTData where
  V := L1I × ℝ
  S := {v | v.2 = 1 ∧ v.1 ∈ convexHull ℝ (Set.range chiI ∪ {0})}
  unit := lockUnit
  E := convexHull ℝ (Set.range lockOpen ∪ Set.range lockClosed)

/-! ### Composition (Definition C.9) -/

/-- The product functional `E_K ⊗ E_L : v ⊗ w ↦ E_K(v) E_L(w)` on `V_K ⊗ V_L`. -/
def dualTensor {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (eK : Module.Dual ℝ V) (eL : Module.Dual ℝ W) : Module.Dual ℝ (V ⊗[ℝ] W) :=
  (TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ TensorProduct.map eK eL

/-- The composite key-lock system `KL` (Definition C.9): `V_KL = V_K ⊗ V_L`,
`S_KL = conv(S_K ⊗ S_L)`, `1_KL = 1_K ⊗ 1_L`, and `E_KL` the linear functionals `E` with
`E(S_KL) ⊆ [0,1]` of the form `Σ_i p_i E_{K,i} ⊗ E_{L,i}` or `1_KL − Σ_i p_i E_{K,i} ⊗ E_{L,i}`
with `p_i ≥ 0`, `E_{K,i} ∈ E_K`, `E_{L,i} ∈ E_L` (C.26). -/
def keyLockSystem : GPTData where
  V := L1I ⊗[ℝ] (L1I × ℝ)
  S := convexHull ℝ {v | ∃ k ∈ keySystem.S, ∃ l ∈ lockSystem.S, v = k ⊗ₜ[ℝ] l}
  unit := dualTensor keyUnit lockUnit
  E := {E | (∀ v ∈ convexHull ℝ {v | ∃ k ∈ keySystem.S, ∃ l ∈ lockSystem.S, v = k ⊗ₜ[ℝ] l},
      E v ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ (n : ℕ) (p : Fin n → ℝ) (eK : Fin n → Module.Dual ℝ L1I)
      (eL : Fin n → Module.Dual ℝ (L1I × ℝ)),
      (∀ i, 0 ≤ p i ∧ eK i ∈ keySystem.E ∧ eL i ∈ lockSystem.E) ∧
      (E = ∑ i, p i • dualTensor (eK i) (eL i) ∨
        E = dualTensor keyUnit lockUnit - ∑ i, p i • dualTensor (eK i) (eL i))}

/-- The key-lock bipartite system `(K, L, KL)` with `ı = ⊗` and product effects `E_K ⊗ E_L`. -/
def keyLock : GPTBipartite where
  A := keySystem
  B := lockSystem
  AB := keyLockSystem
  ι := TensorProduct.mk ℝ L1I (L1I × ℝ)
  peff eK eL := dualTensor eK eL

end AgainstProb


