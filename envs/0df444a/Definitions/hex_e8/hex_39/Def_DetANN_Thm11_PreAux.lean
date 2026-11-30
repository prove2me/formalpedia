-- Prove2me | Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
-- name    : DetANN_Thm11_PreAux
-- status  : Definition
-- author  : @milia
-- created : 2026-11-28T09:36:00.850731+00:00
-- url     : https://prove2.me/theorems/e8390db1-c490-4c0e-9f9b-c9b253fc798e
-- title:
--   Theorem 1.1, outer preprocessing: time bounds, frames and table predicates of its phases
-- statement:
--   Auxiliary notions for the correctness proof of the outer preprocessing program $\mathrm{outerPre}$ of §7.4 (definition `DetANN_Thm11_OuterProg`), split into the phases A (pc $0\to485$), relocated construction (to pc $1299$), B ($1299\to1373$), C ($1373\to1578$).
--
--   - **Frames.** $\mathrm{F11}(W_p,W_r,W_m,W_i,s,s')$: from $s$ to $s'$ only the pointers in $W_p$, the real registers in $W_r$, the real cells in $W_m$ and the integer cells in $W_i$ change. `BP`, `BR`, `CP` are the pointer and register sets that phases B and C may change; `HdMem`, `HdIM`, `SvReg`, `SvAll` describe the header and data cells of the windows $W_v=b_0+vS+[\,\cdot\,]$.
--   - **Parameters.** $d'=\mathrm{dpOf}\,d=2^{\lceil\log_2 d\rceil}$; $\tau=\mathrm{tauOf}\,\varepsilon=\varepsilon^2/10^6$; $\mathrm{clogR}\,B=\lceil\log_2\lceil B\rceil\rceil$; the run bound $B_T=\mathrm{BT}$ of the construction and $J=\mathrm{JT}=\mathrm{clogR}\,B_T$, $\mathrm{JA}$, and the radius $R_T=\mathrm{RTA}=(n+d'+3)\,2^{2^{J}}$ of the window $W_T$; the inner time bound $x_B=\mathrm{xB}=C_p\big((n+M)n/\delta\big)^K(C_b/\delta)^{MK}+M^2(n/\delta)^2C_p$ and $c=\mathrm{cB}=\mathrm{clogR}\,x_B$.
--   - **Time bounds.** $\mathrm{TA}$ (phase A), $\mathrm{TB}$ (phase B), $\mathrm{TE}(L,k)=82\,L\,2^k(1+k)$ (one run of `ev`), $\mathrm{Bpt}$ (phase C per point), and $\mathrm{preT}$ (one run of the construction program `pre` of Theorem 3.2).
--   - **Tables.** The neighbour codes of the Lemma 7.1 graph (`nbRawX`, `nbRawY`, `nbEnc`) and the coordinate tables `VTab`; the base-16 digits `dig`, `digw`, the walk iteration `wIter`, and `AllW` (the cells $w_B+v\,16^\ell+c$ hold the end of walk $c$ from $v$).
--   - **Inner data.** `Jw` (the walk table of `annTuples` on naturals), `xin` (the input cells of $P$), `padZ`, `sbN` (signed block values), `innerPts` (the points that phase C writes into window $W_v$), and `gSigns` (the greedy signs for $L$ repetitions).
--
--   These notions only state the intermediate results `outer_pre_phase_a`, …, `outer_pre_stage_abc` of the proof of `outer_pre_spec`.
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32

-- ===== T11_Loop =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

/-- From `s` to `s'` only the pointers in `Wp`, the reals in `Wr`, the real cells in `Wm` and the
integer cells in `Wi` change. -/
def F11 (Wp Wr : Finset ℕ) (Wm Wi : ℤ → Prop) (s s' : State) : Prop :=
  (∀ y, y ∉ Wp → s'.core.ptrs y = s.core.ptrs y) ∧ (∀ y, y ∉ Wr → s'.core.regs y = s.core.regs y) ∧
    (∀ z, ¬ Wm z → s'.core.mem z = s.core.mem z) ∧ (∀ z, ¬ Wi z → s'.integerMemory z = s.integerMemory z)

end DetANN.Thm11

-- ===== T11_PreCL =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- The data cells of the windows `W_v`, `v < dp`, for point offset `ri` and length `M`. -/
def SvReg (b0 S ri : ℤ) (M : ℕ) (dp : ℕ) (z : ℤ) : Prop :=
  ∃ v : ℕ, v < dp ∧ b0 + v * S + ri ≤ z ∧ z < b0 + v * S + ri + M

end DetANN.Thm11

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

end Input

/-- The step bound of the whole construction run. -/
def preT (n k N m p₀ : ℕ) : ℕ :=
  (25 + 4 * n + 6 * k + 4 * 2 ^ k + 2 ^ k * (k * (10 * 2 ^ k + 8) + 5 * 2 ^ k + 14)) +
  (n * (n * pairB (2 ^ k) (n * n) + 8) + 7) +
  (48 + 4 * N + 40 * (N * 2 ^ k) + 6 * m + 40 * p₀ + 4 * 2 ^ m + 5 * (2 ^ m * 2 ^ k)) + 1 +
  (2 ^ m * 2 ^ k * (2 * evalB N (2 ^ k) (2 ^ m) p₀ + 14) + 3)

end DetANN.Supplement.Thm32

-- ===== T11_PreEv =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

/-- The time bound of `ev`. -/
def TE (L k : ℕ) : ℕ := 82 * (L * 2 ^ k * (1 + k))

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreC =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.Supplement.Thm32

/-- The signed block value `(A_j z)_ℓ`, indexed by naturals (`0` out of range). -/
noncomputable def sbN (k L : ℕ) (ξ : Fin L → Fin (2 ^ k) → Bool) (z : EuclideanSpace ℝ (Fin (2 ^ k)))
    (j l : ℕ) : ℝ :=
  if h : j < 2 ^ k ∧ l < L then signedBlocks (sylvester k) L ξ ⟨j, h.1⟩ z ⟨l, h.2⟩ else 0

/-- The padded point `c ↦ x c` for `c < d`, `0` for `d ≤ c < 2^k`. -/
noncomputable def padZ (k d : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin (2 ^ k)) :=
  WithLp.toLp 2 fun r => if (r : ℕ) < d then x r else 0

/-- The pointers that phase C changes (below `200`). -/
abbrev CP : Finset ℕ := {9, 20, 23, 33, 37, 38, 48, 49, 50, 59, 60, 61}

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreC2 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.Supplement.Thm32

/-- The time of one point. -/
def Bpt (k L W16 : ℕ) : ℕ := 13 + 11 * 2 ^ k + 2 * TE L k + 2 ^ k * (7 + W16 * (10 + 7 * L))

/-- The data cells of the points `i' < i`. -/
def SvAll (b0 S : ℤ) (M dp i : ℕ) (z : ℤ) : Prop := ∃ i' : ℕ, i' < i ∧ SvReg b0 S (1 + (i' : ℤ) * M) M dp z

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreBL =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- The header cells of the windows `W_v`, `v < dp`: centre `b₀ + v S`. -/
def HdMem (b0 S : ℤ) (dp : ℕ) (z : ℤ) : Prop := ∃ v : ℕ, v < dp ∧ z = b0 + v * S

def HdIM (b0 S : ℤ) (dp : ℕ) (z : ℤ) : Prop := ∃ v : ℕ, v < dp ∧ (z = b0 + v * S ∨ z = b0 + v * S + 1)

end DetANN.Thm11

-- ===== T11_PreB =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The least `J` with `B ≤ 2^J` (for `B ≥ 0`): the exponent found by doubling. -/
noncomputable def clogR (B : ℝ) : ℕ := Nat.clog 2 ⌈B⌉₊

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreBF =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The quantity whose `clogR` phase B3 computes. -/
noncomputable def xB (Cb K Cp n M : ℕ) (δ : ℝ) : ℝ :=
  (Cp : ℝ) * (((((n : ℤ) : ℝ) + ((M : ℤ) : ℝ)) * (((n : ℤ) : ℝ) / δ)) ^ K * ((Cb : ℝ) / δ) ^ (M * K)) +
    ((M : ℤ) : ℝ) * ((M : ℤ) : ℝ) * (((n : ℤ) : ℝ) / δ) * (((n : ℤ) : ℝ) / δ) * (Cp : ℝ)

/-- The exponent `c` with `T₃ = 2^c`. -/
noncomputable abbrev cB (Cb K Cp n M : ℕ) (δ : ℝ) : ℕ := clogR (xB Cb K Cp n M δ)

/-- The time bound of phase B. -/
noncomputable def TB (Cb K Cp n dp W16 L : ℕ) (δ : ℝ) : ℕ :=
  (6 + 4 * W16) + (15 + 6 * dp) + (K * (6 + 4 * (W16 * L)) + 14 + 5 * cB Cb K Cp n (W16 * L) δ) +
    (4 * 2 ^ cB Cb K Cp n (W16 * L) δ + 11 + 8 * dp)

/-- The writable pointers of phase B. -/
abbrev BP : Finset ℕ := {9, 12, 16, 20, 23, 44, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60}

/-- The writable registers of phase B. -/
abbrev BR : Finset ℕ := {3, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21}

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreA5 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The time bound `B_T` computed by the program. -/
noncomputable def BT (c0 n dp kk : ℕ) (τ : ℝ) : ℝ :=
  ((35123696 * (2 * (1 + 6 * c0)) ^ 13 : ℕ) : ℝ) * ((2 : ℝ) * n * dp / τ) ^ 13 +
    ((n + 2 : ℕ) : ℝ) * ((82 * (1 + 6 * c0) : ℕ) : ℝ) * n * dp * (kk + 1) / (τ * τ)

/-- The exponent of `T̄ = 2^J`. -/
noncomputable def JT (c0 n dp kk : ℕ) (τ : ℝ) : ℕ := Nat.clog 2 ⌈BT c0 n dp kk τ⌉₊

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_ABCAux =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

/-- The walk table as a function on naturals. -/
noncomputable def Jw (k : ℕ) (ε : ℝ) (v w : ℕ) : ℕ :=
  if h : v < 2 ^ k ∧ w < 16 ^ walkLen ε then
    (annTuples k ε ⟨v, h.1⟩ (finFunctionFinEquiv.symm ⟨w, h.2⟩) : ℕ)
  else 0

/-- The input cells of `P`, as a function on naturals. -/
noncomputable def xin {n d : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (i c : ℕ) : ℝ :=
  (inputState P ε).core.mem (1 + (i : ℤ) * d + c)

/-- The inner points written by phase C into window `v`. -/
noncomputable def innerPts (n k d L W16 : ℕ) (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ)
    (x : ℕ → ℕ → ℝ) (v : ℕ) : Fin n → EuclideanSpace ℝ (Fin (W16 * L)) :=
  fun i => WithLp.toLp 2 fun c => sbN k L ξ (padZ k d (x i)) (J v ((c : ℕ) / L)) ((c : ℕ) % L)

end DetANN.Thm11

-- ===== T11_Links =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

variable {d n : ℕ}

/-- The greedy signs for `L` repetitions, as a function of `L`. -/
noncomputable def gSigns (k : ℕ) (τ : ℝ) (p₀ : ℕ) (D : Finset (EuclideanSpace ℝ (Fin (2 ^ k)))) (L : ℕ) :
    Fin L → Fin (2 ^ k) → Bool :=
  greedySigns (lemma62Expr (sylvester k) L τ p₀ D) (L * 2 ^ k)

end DetANN.Thm11

-- ===== T11_PreA3 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The unreduced first coordinate of MGG neighbour `o` of `(x, y)` (`mggNbr`). -/
def nbRawX (x y : ℤ) : ℕ → ℤ
  | 0 => x + 2 * y | 1 => x - 2 * y | 2 => x + (2 * y + 1) | 3 => x - (2 * y + 1) | _ => x

/-- The unreduced second coordinate of MGG neighbour `o` of `(x, y)`. -/
def nbRawY (x y : ℤ) : ℕ → ℤ
  | 0 | 1 | 2 | 3 => y | 4 => y + 2 * x | 5 => y - 2 * x | 6 => y + (2 * x + 1) | _ => y - (2 * x + 1)

/-- The stored code of neighbour `o`: `((nx mod m₂) m₂ + (ny mod m₂)) s`. -/
def nbEnc (M sv x y : ℤ) (o : ℕ) : ℤ := (nbRawX x y o % M * M + nbRawY x y o % M) * sv

/-- The coordinate tables. -/
def VTab (s : State) (M : ℕ) (sv : ℤ) (XB : ℤ) : Prop :=
  ∀ j : ℕ, j < M → s.integerMemory (XB + j) = (j : ℤ) * M * sv ∧ s.integerMemory (XB + M + j) = (j : ℤ) * sv

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Digits =====
namespace DetANN.Thm11

/-- Digit `j` of `c` in base 16. -/
def dig (c j : ℕ) : ℕ := c / 16 ^ j % 16

section Walk

variable {V : Type} (nbr : V → Fin 16 → V)

/-- `ℓ` steps from `v`, step `i` taking neighbour `w i`. -/
def wIter (w : ℕ → Fin 16) : ℕ → V → V
  | 0, v => v
  | i + 1, v => nbr (wIter w i v) (w i)

end Walk

end DetANN.Thm11

-- ===== T11_PreA4 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The digits of `c`, as steps. -/
def digw (c : ℕ) : ℕ → Fin 16 := fun j => ⟨dig c j, Nat.mod_lt _ (by norm_num)⟩

/-- The walk cells of all vertices `v' < v`. -/
def AllW (s : State) (k ℓ : ℕ) (wB : ℤ) (v : ℕ) : Prop :=
  ∀ v' (hv' : v' < 2 ^ k), v' < v → ∀ c' : ℕ, c' < 16 ^ ℓ →
    s.integerMemory (wB + (v' * 16 ^ ℓ : ℕ) + c') = ((wIter (lemma71Nbr k) (digw c') ℓ ⟨v', hv'⟩ : Fin (2 ^ k)) : ℕ)

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_PreAF =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

/-- The padded dimension `d' = 2^⌈log₂ d⌉`. -/
abbrev dpOf (d : ℕ) : ℕ := 2 ^ Nat.clog 2 d

/-- The balance parameter as computed: `τ = ε · ε · 10⁻⁶`. -/
noncomputable abbrev tauOf (ε : ℝ) : ℝ := ε * ε * (1 / 1000000)

/-- The exponent `J` with `T̄ = 2^J`. -/
noncomputable abbrev JA (c0 n d : ℕ) (ε : ℝ) : ℕ := JT c0 n (dpOf d) (Nat.clog 2 d) (tauOf ε)

/-- The radius `R_T = (n + d' + 3) 2^{T̄}`. -/
noncomputable abbrev RTA (c0 n d : ℕ) (ε : ℝ) : ℤ := ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ (2 ^ JA c0 n d ε)

/-- The time bound of phase A. -/
noncomputable def TA (c0 n d : ℕ) (ε : ℝ) : ℕ :=
  60 + 11 * Nat.clog 2 d + 12 * walkLen ε +
    (18 + 6 * n + 2 ^ (Nat.clog 2 d / 2) * (4 * 2 ^ (Nat.clog 2 d / 2) + 14) + 4 * 2 ^ Nat.clog 2 d) +
    (6 + 2 ^ (Nat.clog 2 d / 2) * (5 + 2 ^ (Nat.clog 2 d / 2) * (5 + (Nat.clog 2 d % 2 + 1) * 420))) +
    (6 + 2 ^ Nat.clog 2 d * (9 + 5 * walkLen ε + 16 ^ walkLen ε * (10 + 18 * walkLen ε))) +
    (4 * n + 92 + 5 * JA c0 n d ε) + (4 * 2 ^ JA c0 n d ε + 9) + (n * (11 + 7 * d) + 1)

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11


