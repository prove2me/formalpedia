-- Prove2me | Definitions.hex_da.hex_49.Def_OptORAMWorld
-- name    : OptORAMWorld
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-12T18:20:53.498955+00:00
-- url     : https://prove2.me/theorems/da492a29-171f-56a3-9379-434b13b6304f
-- title:
--   OptORAMa headline: hybrid world, epoch schedule and final simulator
-- statement:
--   the hybrid world: per-epoch hash-table hybrids (`WPar`, `WOL.wol`, events `Ev`, step/run laws `stepF/runF`, `world`), schedule `schedE`, epoch parameters `l0`, `KK`, `ipI`; `worldI`; the final simulator `HFinal.SimF`; `WIPub.gI`; `Headline.Pub.{WI,worldI}`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine

-- Definitions for the OptORAMa headline split: the hybrid world of the security proof
-- (hash-table hybrids `WPar`/`WOL`, schedule `schedE`, world law `world`, simulator `HFinal.SimF`).
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
variable {σ : Type}
def cnt : List (LIns σ w) → ℕ
  | [] => 0
  | .rd _ _ :: p => cnt p + 1
  | .wr _ _ _ :: p => cnt p + 1
  | .up _ :: p => cnt p
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
def fk (k : ℕ) : Ent w → Bool := fun e => decide (key e = k)
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_symm {α : Type*} {p q : PMF α} {ε : ℝ} (h : Close p q ε) : Close q p ε := by
  intro E; rw [abs_sub_comm]; exact h E
namespace Machine
theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]
theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]
theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]
end Machine
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.PExec
open OblivRAM Headline.Dict
variable {w : ℕ} {σ : Type}
def AllSt (P Q : σ → Prop) : List (LIns σ w) → σ → Prop
  | [], s => Q s
  | .rd _ u :: q, s => P s ∧ ∀ v, AllSt P Q q (u s v)
  | .wr _ _ u :: q, s => P s ∧ AllSt P Q q (u s)
  | .up u :: q, s => P s ∧ AllSt P Q q (u s)
def Bd (B : ℕ) (s : DS w) : Prop := s.key < 2 ^ w ∧ s.pos ≤ B ∧ s.j ≤ B
end Headline.PExec
end
section
set_option autoImplicit false
namespace CombX.Call
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap
variable {w : ℕ}
def iLo : Fin (990 + 3) := ⟨963, by norm_num⟩
def iHi : Fin (990 + 3) := ⟨964, by norm_num⟩
def cnt (r : Regs w 990) : ℕ := (r iHi).val * 2 ^ w + (r iLo).val
def relT (b : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, b + e.2)
end CombX.Call
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall
def ldTr (sb k : ℕ) : Trace := (List.range k).map fun i => (false, sb + i)
def svTr (sb k : ℕ) : Trace := (List.range k).map fun i => (true, sb + i)
end Headline.CCall
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0
def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))
def circTrace (c : Circ w) : Trace := c.flatMap gateTrace
section run
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
end run
end PerfORAM.EmbedR
end
section
set_option autoImplicit false
namespace Headline.Tape
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def msz (M : Machine w K) (r : Regs w K) : ℕ :=
  match M.step r with
  | .sample m _ _ => m
  | _ => 1
theorem msz_pos (M : Machine w K) (r : Regs w K) : 0 < msz M r := by
  unfold msz
  split
  · rename_i hm _ _; exact hm
  · exact Nat.one_pos
theorem msz_of_sample {M : Machine w K} {r : Regs w K} {m : ℕ} {hm : 0 < m} {nx : Fin m → Regs w K}
    (h : M.step r = .sample m hm nx) : msz M r = m := by
  unfold msz; rw [h]
abbrev Coin (M : Machine w K) := (r : Regs w K) → Fin (msz M r)
instance instNonemptyCoin (M : Machine w K) : Nonempty (Coin M) := ⟨fun r => ⟨0, msz_pos M r⟩⟩
def detRun (M : Machine w K) (O : Oracle w) :
    (f : ℕ) → (Fin f → Coin M) → Regs w K → Mem w → Option (Regs w K × Mem w × Trace)
  | 0, _, _, _ => none
  | f + 1, t, r, mem =>
    match h : M.step r with
    | .halt => some (r, mem, [])
    | .read a nx =>
        (detRun M O f (Fin.tail t) (nx (mem a)) mem).map fun x => (x.1, x.2.1, (false, a) :: x.2.2)
    | .write a v nx =>
        (detRun M O f (Fin.tail t) nx (Function.update mem a v)).map
          fun x => (x.1, x.2.1, (true, a) :: x.2.2)
    | .sample _ _ nx => detRun M O f (Fin.tail t) (nx (Fin.cast (msz_of_sample h) (t 0 r))) mem
    | .query x nx => detRun M O f (Fin.tail t) (nx (O x)) mem
end Headline.Tape
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.CCall Headline.XLoop Headline.Access Headline.BCall
variable {w : ℕ}
def COk (cc : PerfORAM.EmbedR.Circ w) : Prop :=
  cc.length < 2 ^ w * 2 ^ w ∧ OblivCircuit.Circuit.MaxArity cc 512 ∧
    OblivCircuit.Circuit.MaxSample cc (2 ^ w) ∧ ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w
structure RHyp (a : APar w) (p : RPar w) (c : ℕ) : Prop where
  hw : 990 < 2 ^ w
  hLw : a.L < 2 ^ w
  hnX : p.nX < 2 ^ w
  hCX : p.CX c < 2 ^ w * 2 ^ w
  hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w
  hcCB : p.cCB (p.tj c) < 2 ^ w * 2 ^ w
  hnB : p.nB c + 1 < 2 ^ w
  hCB : p.CB c < 2 ^ w * 2 ^ w
  hA : COk (p.cA c)
  hB : COk (p.cB c)
  hC : COk (p.cC c)
structure AHyp (a : APar w) (c : ℕ) : Prop where
  hw : 990 < 2 ^ w
  hLw : a.L < 2 ^ w
  hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w
  hc : c + 1 < 2 ^ w * 2 ^ w
  hCP : a.CP c < 2 ^ w * 2 ^ w
  hlL : (a.pL c).length < 2 ^ w
  hlI : (a.pI c).length < 2 ^ w
  hIL : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pL c) s
  hII : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (a.pI c) s
end Headline.Rebuild
end
section
set_option autoImplicit false
namespace WrapS
open OblivRAM
theorem om_apply {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s = ∑' x, s.indicator p x := PMF.toOuterMeasure_apply p s
theorem om_ne_top {α : Type*} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [om_apply]; exact le_trans (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self s p x)
      (le_of_eq p.tsum_coe))
theorem bind_sub_le {α β : Type*} (p q : PMF α) (G : α → PMF β) (E : Set β) :
    ((p.bind G).toOuterMeasure E).toReal ≤ ((q.bind G).toOuterMeasure E).toReal +
      ((p.toOuterMeasure {x | q x ≤ p x}).toReal - (q.toOuterMeasure {x | q x ≤ p x}).toReal) := by
  classical
  set A : Set α := {x | q x ≤ p x}
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have hg : ∀ x, (G x).toOuterMeasure E ≤ 1 := fun x => by
    rw [om_apply]; exact le_trans (ENNReal.tsum_le_tsum fun y => Set.indicator_le_self E _ y)
      (le_of_eq (G x).tsum_coe)
  have hpt : ∀ x, p x * (G x).toOuterMeasure E + A.indicator q x ≤
      q x * (G x).toOuterMeasure E + A.indicator p x := fun x => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hx' : q x ≤ p x := hx
      calc p x * (G x).toOuterMeasure E + q x
          = (q x + (p x - q x)) * (G x).toOuterMeasure E + q x := by
            rw [add_tsub_cancel_of_le hx']
        _ = q x * (G x).toOuterMeasure E + ((p x - q x) * (G x).toOuterMeasure E + q x) := by
            rw [add_mul, add_assoc]
        _ ≤ q x * (G x).toOuterMeasure E + ((p x - q x) * 1 + q x) := by
            gcongr; exact hg x
        _ = _ := by rw [mul_one, tsub_add_cancel_of_le hx']
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero, add_zero]
      have hx' : p x < q x := lt_of_not_ge hx
      exact mul_le_mul_of_nonneg_right hx'.le zero_le
  have hsum := ENNReal.tsum_le_tsum hpt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ← om_apply, ← om_apply] at hsum
  have hfin1 : ∑' x, q x * (G x).toOuterMeasure E ≠ ⊤ := by
    rw [← PMF.toOuterMeasure_bind_apply]; exact om_ne_top _ _
  have hfin2 : ∑' x, p x * (G x).toOuterMeasure E ≠ ⊤ := by
    rw [← PMF.toOuterMeasure_bind_apply]; exact om_ne_top _ _
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, om_ne_top p A⟩) hsum
  rw [ENNReal.toReal_add hfin1 (om_ne_top p A), ENNReal.toReal_add hfin2 (om_ne_top q A)] at h2
  linarith
theorem close_bind {α β : Type*} {p q : PMF α} {ε : ℝ} (G : α → PMF β) (h : Close p q ε) :
    Close (p.bind G) (q.bind G) ε := by
  intro E
  rw [abs_le]
  constructor
  · have h1 := bind_sub_le q p G E
    have h2 := h {x | p x ≤ q x}
    rw [abs_le] at h2
    linarith [h2.1]
  · have h1 := bind_sub_le p q G E
    have h2 := h {x | q x ≤ p x}
    rw [abs_le] at h2
    linarith [h2.2]
end WrapS
end
section
set_option autoImplicit false
namespace Headline.RandAdv
open OblivRAM OblivHT OblivHT2 OblivRAMLib
open scoped ENNReal
theorem le_add_of_abs_le {x y : ℝ≥0∞} {ε : ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hε : 0 ≤ ε)
    (h : |x.toReal - y.toReal| ≤ ε) : x ≤ y + ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_add
    ENNReal.toReal_nonneg hε]
  exact ENNReal.ofReal_le_ofReal (by rw [abs_le] at h; linarith)
theorem toReal_le_of_le_add {x y : ℝ≥0∞} {ε : ℝ} (hy : y ≠ ⊤) (hε : 0 ≤ ε)
    (h : x ≤ y + ENNReal.ofReal ε) : x.toReal ≤ y.toReal + ε := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at this
theorem mix_le {R α : Type*} (μ : PMF R) (P Q : R → PMF α) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ρ ∈ μ.support, Close (P ρ) (Q ρ) ε) (E : Set α) :
    ((μ.bind P).toOuterMeasure E).toReal ≤ ((μ.bind Q).toOuterMeasure E).toReal + ε := by
  apply toReal_le_of_le_add (WrapS.om_ne_top _ _) hε
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' ρ, μ ρ * (P ρ).toOuterMeasure E
      ≤ ∑' ρ, μ ρ * ((Q ρ).toOuterMeasure E + ENNReal.ofReal ε) := by
        refine ENNReal.tsum_le_tsum fun ρ => ?_
        by_cases hρ : ρ ∈ μ.support
        · exact mul_le_mul' le_rfl (le_add_of_abs_le (WrapS.om_ne_top _ _) (WrapS.om_ne_top _ _)
            hε (h ρ hρ E))
        · rw [PMF.mem_support_iff, not_not] at hρ; simp [hρ]
    _ = ∑' ρ, μ ρ * (Q ρ).toOuterMeasure E + ENNReal.ofReal ε := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem close_mixture {R α : Type*} (μ : PMF R) (P Q : R → PMF α) {ε : ℝ}
    (h : ∀ ρ ∈ μ.support, Close (P ρ) (Q ρ) ε) : Close (μ.bind P) (μ.bind Q) ε := by
  obtain ⟨ρ₀, hρ₀⟩ := μ.support_nonempty
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h ρ₀ hρ₀ ∅)
  intro E
  rw [abs_le]
  have h1 := mix_le μ P Q hε h E
  have h2 := mix_le μ Q P hε (fun ρ hρ => close_symm (h ρ hρ)) E
  constructor <;> linarith
variable {w K n : ℕ}
def merge {α β : Type*} (p : α → Prop) [DecidablePred p] (O₁ O₂ : α → β) : α → β :=
  fun x => if p x then O₁ x else O₂ x
theorem merge_invol {α β : Type*} (p : α → Prop) [DecidablePred p] :
    Function.Involutive fun x : (α → β) × (α → β) => (merge p x.1 x.2, merge p x.2 x.1) := by
  intro x; ext a <;> by_cases h : p a <;> simp [merge, h]
theorem unif_bind_merge {α β γ : Type*} [Fintype (α → β)] [Nonempty (α → β)] (p : α → Prop)
    [DecidablePred p] (G : (α → β) → PMF γ) :
    (PMF.uniformOfFintype (α → β)).bind G =
      (PMF.uniformOfFintype (α → β)).bind fun O₁ =>
        (PMF.uniformOfFintype (α → β)).bind fun O₂ => G (merge p O₁ O₂) := by
  ext b
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  set c : ℝ≥0∞ := (Fintype.card (α → β) : ℝ≥0∞)⁻¹
  have hc : c * (Fintype.card (α → β) : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  have hsum : ∑ O₁ : α → β, ∑ O₂ : α → β, G (merge p O₁ O₂) b =
      (Fintype.card (α → β) : ℝ≥0∞) * ∑ O : α → β, G O b := by
    rw [← Fintype.sum_prod_type' (fun O₁ O₂ => G (merge p O₁ O₂) b)]
    rw [show (∑ x : (α → β) × (α → β), G (merge p x.1 x.2) b) =
        ∑ x, (fun y : (α → β) × (α → β) => G y.1 b) ((Function.Involutive.toPerm _ (merge_invol (β := β) p)) x) from rfl]
    refine (Equiv.sum_comp (Function.Involutive.toPerm _ (merge_invol (β := β) p))
      (fun y : (α → β) × (α → β) => G y.1 b)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have r : ∑ O₁ : α → β, c * ∑ O₂ : α → β, c * G (merge p O₁ O₂) b =
      c * c * ∑ O₁ : α → β, ∑ O₂ : α → β, G (merge p O₁ O₂) b := by
    rw [Finset.mul_sum]; congr 1; funext O₁
    rw [Finset.mul_sum, Finset.mul_sum]; congr 1; funext O₂; ring
  rw [r, hsum, ← Finset.mul_sum, mul_assoc c c, ← mul_assoc c (Fintype.card (α → β) : ℝ≥0∞), hc,
    one_mul]
theorem unif_bind_split {α β γ : Type*} [Fintype (α → β)] [Nonempty (α → β)] (p : α → Prop)
    [DecidablePred p] (G : (α → β) → (α → β) → PMF γ)
    (h1 : ∀ O O' O₂, (∀ x, p x → O x = O' x) → G O O₂ = G O' O₂)
    (h2 : ∀ O₁ O O', (∀ x, ¬ p x → O x = O' x) → G O₁ O = G O₁ O') :
    (PMF.uniformOfFintype (α → β)).bind (fun O => G O O) =
      (PMF.uniformOfFintype (α → β)).bind fun O₁ =>
        (PMF.uniformOfFintype (α → β)).bind fun O₂ => G O₁ O₂ := by
  rw [unif_bind_merge p]
  congr 1; funext O₁; congr 1; funext O₂
  rw [h1 (merge p O₁ O₂) O₁ (merge p O₁ O₂) (fun x hx => by simp [merge, hx]),
    h2 O₁ (merge p O₁ O₂) O₂ (fun x hx => by simp [merge, hx])]
theorem run_congr {M : Machine w K} {τ b c : ℕ} (hQ : QueriesWithin M τ b c) {O O' : Oracle w}
    (hO : ∀ x, (x 2 : ℕ) = τ → O x = O' x) : M.run O = M.run O' := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih =>
    funext r mem
    cases hs : M.step r with
    | halt => rw [Machine.run_succ_halt _ _ _ _ _ hs, Machine.run_succ_halt _ _ _ _ _ hs]
    | read a nx => rw [Machine.run_succ_read _ _ _ _ _ hs, Machine.run_succ_read _ _ _ _ _ hs, ih]
    | write a v nx =>
      rw [Machine.run_succ_write _ _ _ _ _ hs, Machine.run_succ_write _ _ _ _ _ hs, ih]
    | sample k hk nx =>
      rw [Machine.run_succ_sample _ _ _ _ _ hs, Machine.run_succ_sample _ _ _ _ _ hs, ih]
    | query x nx =>
      rw [Machine.run_succ_query _ _ _ _ _ hs, Machine.run_succ_query _ _ _ _ _ hs, ih,
        hO x (hQ r x nx hs).1]
theorem realLookupsX_congr {m₁ m₂ : ℕ} {M : Machine w K} {τ b c : ℕ}
    (hQ : QueriesWithin M τ b c) {O O' : Oracle w} (hO : ∀ x, (x 2 : ℕ) = τ → O x = O' x)
    (fuel : ℕ) (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    realLookupsX M fuel O a S₁ S₂ = realLookupsX M fuel O' a S₁ S₂ := by
  funext T
  induction T with
  | zero => rfl
  | succ T ih =>
    funext r mem h
    simp only [realLookupsX, run_congr hQ hO, ih]
end Headline.RandAdv
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.XLoop Headline.DOp Headline.GCall Headline.CCall Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
section whole
variable (a : APar w) (p : RPar w) (O : Oracle w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
def nRb (p : RPar w) (c : ℕ) : ℕ :=
  (∑ j ∈ Finset.range p.nX, Dict.cnt (qX (w := w) p.xa0 j)) +
    ∑ j ∈ Finset.range (p.nB c + 1), Dict.cnt (qB (w := w) p.bB j)
end whole
section fam
variable (a : APar w) (p : RPar w) (fP : ℕ) (fB : ℕ → ℕ) (fE fC : ℕ → ℕ)
open Classical in
noncomputable def nR (c : ℕ) : ℕ :=
  if AHyp a c ∧ (a.due (c + 1) = true → RHyp a p (c + 1)) then
    Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + (if a.due (c + 1) = true then nRb p (c + 1) else 0)
  else 0
end fam
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Access Headline.DOp
variable {w : ℕ}
def tagE (t : ℕ) (k v : Word w) : Ent w := ![k, Word.ofNat w t, v]
def tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) : List (Ent w) :=
  (List.finRange m).filterMap fun p => (S p).map fun kv => tagE t kv.1 kv.2
def lvE {m₁ m₂ : ℕ} (i : ℕ) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) : List (Ent w) :=
  tgE (8 * i + 1) S₁ ++ tgE (8 * i + 2) S₂
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
variable (x : Fin S → α)
  (hT : ∀ y : Fin S → α, ∀ i j : Fin S, i ≤ j → mark (y (σc (fun k => mark (y k)) j)) = true →
    mark (y (σc (fun k => mark (y k)) i)) = true)
  (hz : mark z = false) (hd : ∀ i, mark (x i) = false → x i = z)
def nR : ℕ := (Finset.univ.filter fun i => mark (x i) = true).card
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
def wB (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) : Mem w :=
  (List.finRange k).foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem
def cat {α : Type} (y : (i : Fin k) → Fin (ns i) → α) : Fin (∑ i, ns i) → α :=
  fun j => y (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
end blocks
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
structure BSL : Prop where
  hw : 1 ≤ w
  hrz : ∀ i, 3 * ns i ≤ rz i
  hRD : ∀ i j, i ≠ j → bs i + rz i ≤ bs j ∨ bs j + rz j ≤ bs i
  hBW : ∀ i, bs i + rz i ≤ W ∨ W + 3 * Sz ns ≤ bs i
  hBQ : ∀ i, bs i + rz i ≤ Q ∨ Q + Bq ns nT ≤ bs i
  hWQ : W + 3 * Sz ns ≤ Q ∨ Q + Bq ns nT ≤ W
  hWT : W + 3 * Sz ns ≤ tb ∨ tb + tSp ≤ W
  hQT : Q + Bq ns nT ≤ tb ∨ tb + tSp ≤ Q
  hTs : 3 * nT ≤ tSp
  hS : Sz ns < 2 ^ w
  hnT : nT < 2 ^ w
end circ
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
@[simp] theorem blk_zero (x0 : ℕ) (f : ℕ → ℕ) (l : List ℕ) : blk x0 f l 0 = x0 := rfl
@[simp] theorem blk_succ (x0 : ℕ) (f : ℕ → ℕ) (l : List ℕ) (j : Fin l.length) :
    blk x0 f l j.succ = f (l.get j) := rfl
theorem sum_blk (x0 : ℕ) (f : ℕ → ℕ) (l : List ℕ) : ∑ i, blk x0 f l i = x0 + (l.map f).sum := by
  rw [Fin.sum_univ_succ]; simp only [blk_zero, blk_succ]
  rw [← Fin.sum_univ_fun_getElem l f]; rfl
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
theorem tgt_lt {K : ℕ} (hK : 0 < K) (r : ℕ) : tgt K r < K := by unfold tgt; omega
theorem xlR_full (K r i : ℕ) (h : xlR K r i = true) : fullR K (r - 1) i = true := by
  cases r with
  | zero => simp [xlR] at h
  | succ r => simp only [xlR, Bool.and_eq_true] at h; simpa using h.1
theorem fullR_bt (K : ℕ) : ∀ r i, fullR K r i = true →
    1 ≤ bt K r i ∧ tgt K (bt K r i) = i ∧ bt K r i ≤ r
  | 0, i, h => by simp [fullR] at h
  | r + 1, i, h => by
    have hspec : ∀ m, m ≤ r + 1 → 1 ≤ m ∧ tgt K m = i →
        1 ≤ bt K (r + 1) i ∧ tgt K (bt K (r + 1) i) = i ∧ bt K (r + 1) i ≤ r + 1 := fun m hm hP =>
      ⟨(Nat.findGreatest_spec (P := fun r' => 1 ≤ r' ∧ tgt K r' = i) hm hP).1,
        (Nat.findGreatest_spec (P := fun r' => 1 ≤ r' ∧ tgt K r' = i) hm hP).2,
        Nat.findGreatest_le _⟩
    simp only [fullR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | h2
    · obtain ⟨b1, b2, b3⟩ := fullR_bt K r i h1
      exact hspec _ (by omega) ⟨b1, b2⟩
    · exact hspec (r + 1) le_rfl ⟨by omega, h2.symm⟩
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
namespace IPar
variable (I : IPar w)
theorem cOff_ge : ∀ i, I.zb + I.Z ≤ I.cOff i
  | 0 => le_rfl
  | i + 1 => by have := cOff_ge i; simp only [cOff]; omega
theorem cOff_mono : ∀ {i j : ℕ}, i < j → I.cOff i + 990 + I.cSp i ≤ I.cOff j
  | i, 0, h => absurd h (Nat.not_lt_zero _)
  | i, j + 1, h => by
    simp only [cOff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · have := cOff_mono h'; omega
    · exact le_rfl
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem vAdL_length : ∀ (n i c : ℕ), (CircA1.vAdL n i c).length + 2 ^ i ≤ 2 ^ (i + n)
  | 0, i, c => by simp [CircA1.vAdL]
  | n + 1, i, c => by
    have ih := vAdL_length n (i + 1) (c / 2)
    simp only [CircA1.vAdL, List.length_append]
    rw [show i + 1 + n = i + (n + 1) by omega] at ih
    have : (if c % 2 = 1 then (List.range (2 ^ i)).map (fun j => lA i + 3 * j) else []).length ≤ 2 ^ i := by
      split_ifs <;> simp
    rw [pow_succ] at ih
    omega
theorem vA_length (p : RPar w) (lv xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) :
    (CircA1.vA p lv xB cD nEo c).length + 1 ≤ 2 ^ lv + nEo c := by
  simp only [CircA1.vA, CircA1.vAd, List.length_map, List.length_append, List.length_range]
  have := vAdL_length lv 0 (cD c)
  rw [Nat.zero_add, pow_zero] at this
  omega
theorem nEs_le (due : ℕ → Bool) (E : ℕ) : ∀ c, nEs due (fun _ => E) c ≤ E
  | 0 => Nat.zero_le _
  | c + 1 => by
    simp only [nEs]; split_ifs
    · exact le_rfl
    · exact nEs_le due E c
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
structure RHy : Prop where
  hw : 1 ≤ w
  hn2 : I.K * (m₁ + m₂) ≤ n2
  hT : ∀ i, 3 * nT i ≤ I.cSp i
  hxn : I.bB + 3 * (n2 + m₁ + m₂) ≤ I.nX
  hnV : 2 * nV I (n2 + m₁ + m₂) + 1 < 2 ^ w
  hBA : nBA I nT (n2 + m₁ + m₂) < 2 ^ w
  hK : 0 < I.K
  hQ : 4 * qQ I n2 m₁ m₂ ≤ 2 ^ w
variable (hC : AccC)
theorem zone_end : (mkI I nT n2 m₁ m₂ hC).zb + (mkI I nT n2 m₁ m₂ hC).Z =
    aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) := by
  show I.zb + zsz I nT n2 m₁ m₂ = _
  unfold zsz aQb aWb aD1 aW1 aD2; ring
theorem cbase_ge (i : ℕ) : aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤
    (mkI I nT n2 m₁ m₂ hC).toA.cbase i := by
  rw [← zone_end I nT n2 m₁ m₂ hC]
  have := (mkI I nT n2 m₁ m₂ hC).cOff_ge i
  show _ ≤ (mkI I nT n2 m₁ m₂ hC).cOff i + 990
  omega
theorem nEo_le (c : ℕ) : nEo I n2 m₁ m₂ c ≤ n2 + m₁ + m₂ := nEs_le _ _ _
theorem n1_le (c : ℕ) : n1 I nT n2 m₁ m₂ c + 1 ≤ nV I (n2 + m₁ + m₂) := by
  have h := vA_length (mkZ I nT n2 m₁ m₂).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c
  have := nEo_le I n2 m₁ m₂ c
  unfold n1 vAI nV; omega
theorem sum_range_list (f : ℕ → ℕ) : ∀ K, ((List.range K).map f).sum = ∑ i ∈ Finset.range K, f i
  | 0 => by simp
  | K + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range_list f K,
      Finset.sum_range_succ]; simp
variable {I nT n2 m₁ m₂}
theorem idx_le (K : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ i ∈ l, i < K) →
    ∀ j (hj : j < l.length), l[j] + (l.length - j) ≤ K
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | a :: t, hp, hb, 0, _ => by
    simp only [List.getElem_cons_zero, List.length_cons, Nat.sub_zero]
    rcases t with _ | ⟨b, t⟩
    · have := hb a List.mem_cons_self; simp only [List.length_nil]; omega
    · have ih := idx_le K (b :: t) (List.pairwise_cons.1 hp).2 (fun i hi => hb i (List.mem_cons_of_mem _ hi)) 0
        (by simp)
      have hab : a < b := (List.pairwise_cons.1 hp).1 b List.mem_cons_self
      simp only [List.getElem_cons_zero, Nat.sub_zero] at ih
      omega
  | a :: t, hp, hb, j + 1, hj => by
    simp only [List.getElem_cons_succ, List.length_cons]
    have := idx_le K t (List.pairwise_cons.1 hp).2 (fun i hi => hb i (List.mem_cons_of_mem _ hi)) j
      (by simp at hj; omega)
    omega
variable (I nT n2 m₁ m₂) in
noncomputable abbrev xsI (c : ℕ) : List ℕ := CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c
theorem xs_lt (c : ℕ) : ∀ i ∈ xsI I nT n2 m₁ m₂ hC c, i < I.K := by
  intro i hi
  simp only [xsI, CircBS.xsF, List.mem_filter, List.mem_range] at hi
  exact hi.1
theorem xs_pw (c : ℕ) : (xsI I nT n2 m₁ m₂ hC c).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _
theorem xs_len (c : ℕ) : (xsI I nT n2 m₁ m₂ hC c).length ≤ I.K := by
  have := List.length_filter_le (fun i => (mkI I nT n2 m₁ m₂ hC).toR.xl c i) (List.range I.K)
  rw [List.length_range] at this
  exact this
theorem xs_sum (f : ℕ → ℕ) (c : ℕ) :
    ((xsI I nT n2 m₁ m₂ hC c).map f).sum ≤ ∑ i ∈ Finset.range I.K, f i := by
  rw [← sum_range_list]
  exact (List.filter_sublist.map f).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem sz_le (c : ℕ) :
    CircBS.Sz (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤ nBA I nT (n2 + m₁ + m₂) := by
  show ∑ i, _ ≤ _
  rw [CircBS.sum_blk]
  have := n1_le I nT n2 m₁ m₂ c; have := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) nT c
  unfold nBA; omega
theorem bm_le (c : ℕ) :
    CircBS.Bm (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1003 * 3 * ((I.K + 1) * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range I.K, (I.K - i) * nT i) := by
  unfold CircBS.Bm
  refine Nat.mul_le_mul_left _ ?_
  rw [Fin.sum_univ_succ]
  simp only [CircBS.blk_zero, CircBS.blk_succ, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  have h1 : ((xsI I nT n2 m₁ m₂ hC c).length + 1) * n1 I nT n2 m₁ m₂ c ≤ (I.K + 1) * nV I (n2 + m₁ + m₂) :=
    Nat.mul_le_mul (by have := xs_len hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c; omega)
      (by have := n1_le I nT n2 m₁ m₂ c; omega)
  have h2 : ∑ j : Fin (xsI I nT n2 m₁ m₂ hC c).length,
      ((xsI I nT n2 m₁ m₂ hC c).length + 1 - ((j : ℕ) + 1)) * nT ((xsI I nT n2 m₁ m₂ hC c).get j) ≤
      ∑ j : Fin (xsI I nT n2 m₁ m₂ hC c).length,
        (fun i => (I.K - i) * nT i) ((xsI I nT n2 m₁ m₂ hC c).get j) := by
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
    have := idx_le I.K _ (xs_pw hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c) (xs_lt hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c) j j.2
    simp only [List.get_eq_getElem]; omega
  have h2' := h2.trans (le_of_eq (Fin.sum_univ_fun_getElem (xsI I nT n2 m₁ m₂ hC c) (fun i => (I.K - i) * nT i)))
  have h3 := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) (fun i => (I.K - i) * nT i) c
  omega
theorem tj_lt (h : RHy I nT n2 m₁ m₂) (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.tj c < I.K := tgt_lt h.hK _
theorem nT_le_BA (i : ℕ) (hi : i < I.K) : nT i ≤ nBA I nT (n2 + m₁ + m₂) := by
  have := Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  unfold nBA; omega
theorem bq_le (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    CircBS.Bq (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ≤
      qS I nT (n2 + m₁ + m₂) := by
  unfold CircBS.Bq qS
  have hn := n1_le I nT n2 m₁ m₂ c
  have ho : CircBS.Bo (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1003 * 3 * nV I (n2 + m₁ + m₂) * (Nat.clog 2 (nV I (n2 + m₁ + m₂)) + 1) := by
    unfold CircBS.Bo
    simp only [CircBS.blk_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
  have hm := bm_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hc : CircBS.Bc (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c)) ≤
      2 ^ 1000 * 3 * nBA I nT (n2 + m₁ + m₂) := by
    unfold CircBS.Bc; exact Nat.mul_le_mul_left _ (sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c)
  have hr : CircBS.Br (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ≤ 2 ^ 1002 * 3 * nBA I nT (n2 + m₁ + m₂) := by
    unfold CircBS.Br; exact Nat.mul_le_mul_left _ (nT_le_BA _ (tj_lt hC h c))
  omega
theorem cb_lt (i j : ℕ) (hij : i < j) :
    (mkI I nT n2 m₁ m₂ hC).toA.cbase i + I.cSp i ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase j := by
  have := (mkI I nT n2 m₁ m₂ hC).cOff_mono hij
  show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 + I.cSp i ≤ (mkI I nT n2 m₁ m₂ hC).cOff j + 990
  have e : (mkI I nT n2 m₁ m₂ hC).cSp i = I.cSp i := rfl
  omega
theorem bsl (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    CircBS.BSL (w := w) (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (xsI I nT n2 m₁ m₂ hC c))
      (CircBS.blk (aD1 I n2 m₁ m₂) (mkI I nT n2 m₁ m₂ hC).toA.cbase (xsI I nT n2 m₁ m₂ hC c))
      (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c))
      (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
      ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c))
      ((mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) := by
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hcb : ∀ i, aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase i :=
    cbase_ge I nT n2 m₁ m₂ hC
  have hn := n1_le I nT n2 m₁ m₂ c
  have hW : aWb I n2 m₁ m₂ = aD1 I n2 m₁ m₂ + 3 * nV I (n2 + m₁ + m₂) := rfl
  have hQ : aQb I nT n2 m₁ m₂ = aWb I n2 m₁ m₂ + 3 * nBA I nT (n2 + m₁ + m₂) := rfl
  have ht := tj_lt hC h c
  refine ⟨h.hw, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_, Or.inl (by omega),
    Or.inl (by have := hcb ((mkI I nT n2 m₁ m₂ hC).toR.tj c); omega),
    Or.inl (by have := hcb ((mkI I nT n2 m₁ m₂ hC).toR.tj c); omega), h.hT _,
    lt_of_le_of_lt hz h.hBA, lt_of_le_of_lt (nT_le_BA _ ht) h.hBA⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [CircBS.blk_zero]; omega
    · simp only [CircBS.blk_succ]; exact h.hT _
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => left; simp only [CircBS.blk_zero, CircBS.blk_succ]; have := hcb ((xsI I nT n2 m₁ m₂ hC c).get j); omega
    | succ i =>
      induction j using Fin.cases with
      | zero => right; simp only [CircBS.blk_zero, CircBS.blk_succ]; have := hcb ((xsI I nT n2 m₁ m₂ hC c).get i); omega
      | succ j =>
        simp only [CircBS.blk_succ]
        have hne : i ≠ j := fun e => hij (by rw [e])
        rcases lt_or_gt_of_ne hne with hl | hl
        · left; exact cb_lt hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) _ _ (List.pairwise_iff_get.1 (xs_pw hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c) i j hl)
        · right; exact cb_lt hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) _ _ (List.pairwise_iff_get.1 (xs_pw hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c) j i hl)
  · refine Fin.cases ?_ (fun j => ?_) i
    · left; simp only [CircBS.blk_zero]; omega
    · right; simp only [CircBS.blk_succ]; have := hcb ((xsI I nT n2 m₁ m₂ hC c).get j); omega
  · refine Fin.cases ?_ (fun j => ?_) i
    · left; simp only [CircBS.blk_zero]; omega
    · right; simp only [CircBS.blk_succ]; have := hcb ((xsI I nT n2 m₁ m₂ hC c).get j); omega
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.Lazy
open OblivRAM OblivHT OblivHT2 OblivRAMLib
open scoped ENNReal
variable {w K n : ℕ}
noncomputable def tapeLaw {U : Type} (ν : ℕ → PMF U) (j : ℕ) : (T : ℕ) → PMF (Fin T → U)
  | 0 => PMF.pure Fin.elim0
  | T + 1 => (ν j).bind fun u => (tapeLaw ν (j + 1) T).map fun ρ => (Fin.cons u ρ : Fin (T + 1) → U)
def ext {U : Type} (d : U) {T : ℕ} (ρ : Fin T → U) : ℕ → U :=
  fun i => if h : i < T then ρ ⟨i, h⟩ else d
theorem ext_cons_zero {U : Type} (d : U) {T : ℕ} (u : U) (ρ : Fin T → U) :
    ext d (Fin.cons u ρ : Fin (T + 1) → U) 0 = u := by
  simp [ext]
theorem ext_cons_succ {U : Type} (d : U) {T : ℕ} (u : U) (ρ : Fin T → U) :
    (fun i => ext d (Fin.cons u ρ : Fin (T + 1) → U) (i + 1)) = ext d ρ := by
  funext i
  by_cases h : i < T
  · have h' : i + 1 < T + 1 := by omega
    simp only [ext, h, h', dif_pos]
    exact Fin.cons_succ (α := fun _ => U) u ρ ⟨i, h⟩
  · have h' : ¬ i + 1 < T + 1 := by omega
    simp only [ext, h, h', dif_neg, not_false_eq_true]
variable {S U : Type}
def envNext (E : Env w S U) : ℕ → S → (ℕ → U) → LHist w → Option (Word w)
  | j, s, ρ, [] => E.q (E.g j s (ρ 0))
  | j, s, ρ, x :: h => envNext E (j + 1) (E.rc (E.g j s (ρ 0)) x) (fun i => ρ (i + 1)) h
def envFin (E : Env w S U) : ℕ → S → (ℕ → U) → LHist w → S
  | _, s, _, [] => s
  | j, s, ρ, x :: h => envFin E (j + 1) (E.rc (E.g j s (ρ 0)) x) (fun i => ρ (i + 1)) h
def envAdv (E : Env w S U) (I : Fin n → Elem w) (j : ℕ) (s : S) {T : ℕ} (ρ : Fin T → U) :
    OblivHT.Adversary w n :=
  ⟨I, envNext E j s (ext E.d ρ)⟩
theorem lazyLookupsX_tape {m₁ m₂ : ℕ} (E : Env w S U) (M : Machine w K) (fuel : ℕ)
    (O : Oracle w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ∀ (T j : ℕ) (s : S) (r : Regs w K) (mem : Mem w) (h₀ : LHist w)
      (a : (Fin T → U) → OblivHT.Adversary w n) (Φ : (Fin T → U) → LHist w → S),
      (∀ ρ h', (a ρ).next (h₀ ++ h') = envNext E j s (ext E.d ρ) h') →
      (∀ ρ h', Φ ρ (h₀ ++ h') = envFin E j s (ext E.d ρ) h') →
      lazyLookupsX E M fuel O S₁ S₂ j T s r mem h₀ =
        (tapeLaw E.ν j T).bind fun ρ =>
          (realLookupsX M fuel O (a ρ) S₁ S₂ T r mem h₀).map (attach (Φ ρ)) := by
  intro T
  induction T with
  | zero =>
    intro j s r mem h₀ a Φ _ hΦ
    simp only [lazyLookupsX, tapeLaw, PMF.pure_bind, realLookupsX, PMF.pure_map, attach]
    have := hΦ Fin.elim0 []
    rw [List.append_nil] at this
    rw [this]; rfl
  | succ T ih =>
    intro j s r mem h₀ a Φ ha hΦ
    have hq : ∀ u (ρ' : Fin T → U), (a (Fin.cons u ρ' : Fin (T + 1) → U)).next h₀ =
        E.q (E.g j s u) := by
      intro u ρ'
      have := ha (Fin.cons u ρ' : Fin (T + 1) → U) []
      rw [List.append_nil] at this
      rw [this]; simp only [envNext, ext_cons_zero]
    simp only [lazyLookupsX, tapeLaw, PMF.bind_bind, PMF.bind_map]
    congr 1; funext u
    simp only [Function.comp_def]
    simp only [realLookupsX, hq, PMF.map_bind]
    rw [PMF.bind_comm]
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · simp only [PMF.pure_map, attach]; exact (PMF.bind_const _ _).symm
    · simp only
      set x : Option (Word w) × Trace := (combAnswer S₁ S₂ (E.q (E.g j s u)) (answer r'), tr)
      refine ih (j + 1) (E.rc (E.g j s u) x) r' mem' (h₀ ++ [x])
        (fun ρ' => a (Fin.cons u ρ')) (fun ρ' => Φ (Fin.cons u ρ')) ?_ ?_
      · intro ρ' h'
        rw [List.append_assoc, List.singleton_append, ha]
        simp only [envNext, ext_cons_zero, ext_cons_succ]
      · intro ρ' h'
        rw [List.append_assoc, List.singleton_append, hΦ]
        simp only [envFin, ext_cons_zero, ext_cons_succ]
theorem queried_append (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  simp only [queried, List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length hi.le]
  · simp
noncomputable def lazyIdeal (E : Env w S U) (I : Fin n → Elem w) (S' : ℕ → Trace) :
    ℕ → ℕ → S → LHist w → List (Option (Word w)) → PMF (S × LHist w × List (Option (Word w)))
  | _, 0, s, h, Q => PMF.pure (s, h, Q)
  | j, T + 1, s, h, Q => (E.ν j).bind fun u =>
      lazyIdeal E I S' (j + 1) T
        (E.rc (E.g j s u) (idealAnswer I (E.q (E.g j s u)), S' (h.length + 1)))
        (h ++ [(idealAnswer I (E.q (E.g j s u)), S' (h.length + 1))]) (Q ++ [E.q (E.g j s u)])
theorem lazyIdeal_tape (E : Env w S U) (I : Fin n → Elem w) (S' : ℕ → Trace) :
    ∀ (T j : ℕ) (s : S) (h₀ : LHist w) (Q₀ : List (Option (Word w)))
      (a : (Fin T → U) → OblivHT.Adversary w n) (Φ : (Fin T → U) → LHist w → S),
      (∀ ρ, (a ρ).input = I) → (∀ ρ, queried (a ρ) h₀ = Q₀) →
      (∀ ρ h', (a ρ).next (h₀ ++ h') = envNext E j s (ext E.d ρ) h') →
      (∀ ρ h', Φ ρ (h₀ ++ h') = envFin E j s (ext E.d ρ) h') →
      lazyIdeal E I S' j T s h₀ Q₀ =
        (tapeLaw E.ν j T).map fun ρ =>
          (Φ ρ (idealLookups (a ρ) S' T h₀), idealLookups (a ρ) S' T h₀,
            queried (a ρ) (idealLookups (a ρ) S' T h₀)) := by
  intro T
  induction T with
  | zero =>
    intro j s h₀ Q₀ a Φ _ hQ _ hΦ
    simp only [lazyIdeal, tapeLaw, PMF.pure_map, idealLookups]
    have := hΦ Fin.elim0 []
    rw [List.append_nil] at this
    rw [this, hQ]; rfl
  | succ T ih =>
    intro j s h₀ Q₀ a Φ hI hQ ha hΦ
    have hq : ∀ u (ρ' : Fin T → U), (a (Fin.cons u ρ' : Fin (T + 1) → U)).next h₀ =
        E.q (E.g j s u) := by
      intro u ρ'
      have := ha (Fin.cons u ρ' : Fin (T + 1) → U) []
      rw [List.append_nil] at this
      rw [this]; simp only [envNext, ext_cons_zero]
    simp only [lazyIdeal, tapeLaw, PMF.map_bind, PMF.map_comp]
    congr 1; funext u
    set x : Option (Word w) × Trace := (idealAnswer I (E.q (E.g j s u)), S' (h₀.length + 1))
    rw [ih (j + 1) (E.rc (E.g j s u) x) (h₀ ++ [x]) (Q₀ ++ [E.q (E.g j s u)])
      (fun ρ' => a (Fin.cons u ρ')) (fun ρ' => Φ (Fin.cons u ρ')) (fun ρ' => hI _)
      (fun ρ' => by rw [queried_append, hQ, hq])
      (fun ρ' h' => by
        rw [List.append_assoc, List.singleton_append, ha]
        simp only [envNext, ext_cons_zero, ext_cons_succ])
      (fun ρ' h' => by
        rw [List.append_assoc, List.singleton_append, hΦ]
        simp only [envFin, ext_cons_zero, ext_cons_succ])]
    congr 1; funext ρ'
    simp only [Function.comp_def, idealLookups, hq, hI, x]
def attachX {m₁ m₂ : ℕ} (E : Env w S U) (s0 : Trace → S) {T : ℕ} (ρ : Fin T → U) :
    Option (OutcomeX w n m₁ m₂) → Option (OutcomeX w n m₁ m₂ × S)
  | none => none
  | some x => some (x, envFin E 0 (s0 x.1) (ext E.d ρ) x.2.2.2.1)
noncomputable def lazyWithX (m₁ m₂ : ℕ) (E : Env w S U) (s0 : Trace → S) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (I : Fin n → Elem w) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    PMF (Option (OutcomeX w n m₁ m₂ × S)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).bind fun
    | none => PMF.pure none
    | some (r1, mem1, tb) =>
      (lazyLookupsX E M fuel O (readArrAt (3 * n) m₁ mem1) (readArrAt (3 * n + 3 * m₁) m₂ mem1)
          0 T (s0 tb) r1 mem1 []).bind fun
        | none => PMF.pure none
        | some (s, r2, mem2, h) =>
          (M.run O fuel (setIn r2 extractCmd) mem2).map fun
            | none => none
            | some (_, mem3, te) => some ((tb, readArrAt (3 * n) m₁ mem1,
                readArrAt (3 * n + 3 * m₁) m₂ mem1, h, readArr n mem3, te), s)
theorem lazyWithX_tape (m₁ m₂ : ℕ) (E : Env w S U) (s0 : Trace → S) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (I : Fin n → Elem w) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    lazyWithX m₁ m₂ E s0 M fuel O I T π =
      (tapeLaw E.ν 0 T).bind fun ρ =>
        (realWithXA m₁ m₂ M fuel O I (fun t => envAdv E I 0 (s0 t) ρ) T π).map
          (attachX E s0 ρ) := by
  unfold lazyWithX realWithXA
  simp only [PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1; funext o
  rcases o with _ | ⟨r1, mem1, tb⟩
  · simp only [PMF.pure_map, attachX]; exact (PMF.bind_const _ _).symm
  · simp only
    rw [lazyLookupsX_tape E M fuel O _ _ T 0 (s0 tb) r1 mem1 []
      (fun ρ => envAdv E I 0 (s0 tb) ρ) (fun ρ => envFin E 0 (s0 tb) (ext E.d ρ))
      (fun ρ h' => by rw [List.nil_append]; rfl) (fun ρ h' => by rw [List.nil_append])]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
    congr 1; funext ρ
    congr 1; funext o
    rcases o with _ | ⟨r2, mem2, h⟩
    · simp only [Function.comp, attach, PMF.pure_map, attachX]
    · simp only [Function.comp, attach, PMF.map_comp]
      congr 1; funext o'
      rcases o' with _ | ⟨_, mem3, te⟩ <;> rfl
noncomputable def lazyIdealX (m₁ m₂ : ℕ) (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (E : Env w S U) (s0 : Trace → S) (I : Fin n → Elem w) (T : ℕ) :
    PMF (Option (OutcomeX w n m₁ m₂ × S)) :=
  (Sim T).bind fun L =>
    (lazyIdeal E I (fun i => L.getD i []) 0 T (s0 (L.getD 0 [])) [] []).bind fun z =>
    (κ I z.2.2 (L.getD 0 []) z.2.1).bind fun f =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
        some ((L.getD 0 [], placeArr I f.1 ∘ ⇑σ₁, placeArr I f.2 ∘ ⇑σ₂, z.2.1,
          tableOf I f z.2.2 ∘ ⇑σ, L.getD (T + 1) []), z.1)
theorem lazyIdealX_tape (m₁ m₂ : ℕ) (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂)
    (E : Env w S U) (s0 : Trace → S) (I : Fin n → Elem w) (T : ℕ) :
    lazyIdealX m₁ m₂ Sim κ E s0 I T =
      (tapeLaw E.ν 0 T).bind fun ρ =>
        (idealExpXA m₁ m₂ Sim κ I (fun t => envAdv E I 0 (s0 t) ρ) T).map (attachX E s0 ρ) := by
  unfold lazyIdealX idealExpXA
  simp only [PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1; funext L
  rw [lazyIdeal_tape E I _ T 0 (s0 (L.getD 0 [])) [] []
    (fun ρ => envAdv E I 0 (s0 (L.getD 0 [])) ρ) (fun ρ => envFin E 0 (s0 (L.getD 0 [])) (ext E.d ρ))
    (fun ρ => rfl) (fun ρ => rfl) (fun ρ h' => by rw [List.nil_append]; rfl)
    (fun ρ h' => by rw [List.nil_append])]
  rw [PMF.bind_map]
  congr 1; funext ρ
  simp only [Function.comp, PMF.map_comp]
  rfl
theorem realWithXA_congr {m₁ m₂ : ℕ} {M : Machine w K} {τ b c : ℕ}
    (hQ : QueriesWithin M τ b c) {O O' : Oracle w} (hO : ∀ x, (x 2 : ℕ) = τ → O x = O' x)
    (fuel : ℕ) (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ)
    (π : Equiv.Perm (Fin n)) :
    realWithXA m₁ m₂ M fuel O I ab T π = realWithXA m₁ m₂ M fuel O' I ab T π := by
  simp only [realWithXA, RandAdv.run_congr hQ hO, RandAdv.realLookupsX_congr hQ hO]
theorem ht_rand_sharedA {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {ε : ℝ} {τ b c : ℕ}
    (hQ : QueriesWithin M τ b c) (hsec : HTSecureXA n m₁ m₂ M fuel ε) :
    ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
      ∀ {R β : Type} (μ : Oracle w → PMF R) (I : Oracle w → R → Fin n → Elem w)
        (ab : Oracle w → R → Trace → OblivHT.Adversary w n)
        (k : Oracle w → R → Option (OutcomeX w n m₁ m₂) → PMF β) (T : ℕ),
        (∀ O O', (∀ x, (x 2 : ℕ) ≠ τ → O x = O' x) →
          μ O = μ O' ∧ I O = I O' ∧ ab O = ab O' ∧ k O = k O') →
        (∀ O, ∀ ρ ∈ (μ O).support, (∀ t, (ab O ρ t).input = I O ρ) ∧ ∀ t, Valid (ab O ρ t)) →
        Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => (μ O).bind fun ρ =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
              (realWithXA m₁ m₂ M fuel O (I O ρ) (ab O ρ) T π).bind (k O ρ))
          ((PMF.uniformOfFintype (Oracle w)).bind fun O => (μ O).bind fun ρ =>
            (idealExpXA m₁ m₂ Sim κ (I O ρ) (ab O ρ) T).bind (k O ρ)) ε := by
  obtain ⟨Sim, κ, hκ, hS⟩ := hsec
  refine ⟨Sim, κ, hκ, fun {R β} μ I ab k T hoff hV => ?_⟩
  classical
  let p : (Fin 3 → Word w) → Prop := fun x => (x 2 : ℕ) = τ
  let G : Oracle w → Oracle w → PMF β := fun O₁ O₂ => (μ O₂).bind fun ρ =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
      (realWithXA m₁ m₂ M fuel O₁ (I O₂ ρ) (ab O₂ ρ) T π).bind (k O₂ ρ)
  have hsplit := RandAdv.unif_bind_split p G
    (fun O O' O₂ h => by simp only [G, realWithXA_congr hQ h])
    (fun O₁ O O' h => by
      obtain ⟨e1, e2, e3, e4⟩ := hoff O O' h
      simp only [G, e1, e2, e3, e4])
  change Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => G O O) _ ε
  rw [hsplit, PMF.bind_comm]
  apply RandAdv.close_mixture
  intro O₂ _
  simp only [G]
  rw [PMF.bind_comm]
  apply RandAdv.close_mixture
  intro ρ hρ
  have e : ((PMF.uniformOfFintype (Oracle w)).bind fun O₁ =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
        (realWithXA m₁ m₂ M fuel O₁ (I O₂ ρ) (ab O₂ ρ) T π).bind (k O₂ ρ)) =
      (realExpXA m₁ m₂ M fuel (I O₂ ρ) (ab O₂ ρ) T).bind (k O₂ ρ) := by
    simp only [realExpXA, PMF.bind_bind]
  rw [e]
  obtain ⟨hI, hv⟩ := hV O₂ ρ hρ
  exact WrapS.close_bind (k O₂ ρ) (hS (I O₂ ρ) (ab O₂ ρ) T hI hv)
theorem mem_support_pair {P R : Type} {μ : PMF P} {ν : P → PMF R} {z : P × R}
    (hz : z ∈ (μ.bind fun p => (ν p).map fun ρ => (p, ρ)).support) : z.1 ∈ μ.support := by
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  rw [PMF.support_map] at hz
  obtain ⟨ρ, _, rfl⟩ := hz
  exact hp
theorem lazy_real_eq {P β : Type} {m₁ m₂ : ℕ} (M : Machine w K) (fuel T : ℕ) (pre : Oracle w → PMF P)
    (E : Oracle w → P → Env w S U) (s0 : Oracle w → P → Trace → S)
    (I : Oracle w → P → Fin n → Elem w)
    (post : Oracle w → P → Option (OutcomeX w n m₁ m₂ × S) → PMF β) :
    ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (lazyWithX m₁ m₂ (E O p) (s0 O p) M fuel O (I O p) T π).bind (post O p)) =
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        ((pre O).bind fun p => (tapeLaw (E O p).ν 0 T).map fun ρ => (p, ρ)).bind fun z =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
            (realWithXA m₁ m₂ M fuel O (I O z.1)
              (fun t => envAdv (E O z.1) (I O z.1) 0 (s0 O z.1 t) z.2) T π).bind
              fun o => post O z.1 (attachX (E O z.1) (s0 O z.1) z.2 o)) := by
  congr 1; funext O
  rw [PMF.bind_bind]
  congr 1; funext p
  rw [PMF.bind_map]
  simp only [lazyWithX_tape, PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  rfl
theorem lazy_ideal_eq {P β : Type} {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (T : ℕ) (pre : Oracle w → PMF P)
    (E : Oracle w → P → Env w S U) (s0 : Oracle w → P → Trace → S)
    (I : Oracle w → P → Fin n → Elem w)
    (post : Oracle w → P → Option (OutcomeX w n m₁ m₂ × S) → PMF β) :
    ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
        (lazyIdealX m₁ m₂ Sim κ (E O p) (s0 O p) (I O p) T).bind (post O p)) =
      ((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        ((pre O).bind fun p => (tapeLaw (E O p).ν 0 T).map fun ρ => (p, ρ)).bind fun z =>
          (idealExpXA m₁ m₂ Sim κ (I O z.1)
              (fun t => envAdv (E O z.1) (I O z.1) 0 (s0 O z.1 t) z.2) T).bind
              fun o => post O z.1 (attachX (E O z.1) (s0 O z.1) z.2 o)) := by
  congr 1; funext O
  rw [PMF.bind_bind]
  congr 1; funext p
  rw [PMF.bind_map]
  simp only [lazyIdealX_tape, PMF.bind_bind, PMF.bind_map]
  rfl
theorem hyb_step {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {ε : ℝ} {τ b c : ℕ}
    (hQ : QueriesWithin M τ b c) (hsec : HTSecureXA n m₁ m₂ M fuel ε) :
    ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
      ∀ {P S U β : Type} (pre : Oracle w → PMF P) (E : Oracle w → P → Env w S U)
        (s0 : Oracle w → P → Trace → S) (I : Oracle w → P → Fin n → Elem w)
        (post : Oracle w → P → Option (OutcomeX w n m₁ m₂ × S) → PMF β) (T : ℕ),
        (∀ O O', (∀ x, (x 2 : ℕ) ≠ τ → O x = O' x) →
          pre O = pre O' ∧ E O = E O' ∧ s0 O = s0 O' ∧ I O = I O' ∧ post O = post O') →
        (∀ O, ∀ p ∈ (pre O).support, ∀ (ρ : Fin T → U) t,
          Valid (envAdv (E O p) (I O p) 0 (s0 O p t) ρ)) →
        Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
              (lazyWithX m₁ m₂ (E O p) (s0 O p) M fuel O (I O p) T π).bind (post O p))
          ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
            (lazyIdealX m₁ m₂ Sim κ (E O p) (s0 O p) (I O p) T).bind (post O p)) ε := by
  obtain ⟨Sim, κ, hκ, H⟩ := ht_rand_sharedA hQ hsec
  refine ⟨Sim, κ, hκ, fun {P S U β} pre E s0 I post T hoff hV => ?_⟩
  rw [lazy_real_eq, lazy_ideal_eq]
  refine H (R := P × (Fin T → U)) (fun O => (pre O).bind fun p => (tapeLaw (E O p).ν 0 T).map
      fun ρ => (p, ρ)) (fun O z => I O z.1)
    (fun O z t => envAdv (E O z.1) (I O z.1) 0 (s0 O z.1 t) z.2)
    (fun O z o => post O z.1 (attachX (E O z.1) (s0 O z.1) z.2 o)) T ?_ ?_
  · intro O O' h
    obtain ⟨e1, e2, e3, e4, e5⟩ := hoff O O' h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, e2]
    · funext z; rw [e4]
    · funext z t; rw [e2, e3, e4]
    · funext z o; rw [e2, e3, e5]
  · intro O z hz
    exact ⟨fun _ => rfl, fun t => hV O z.1 (mem_support_pair hz) z.2 t⟩
def guardQ (x : Option (Word w)) (L : List (Option (Word w))) : Option (Word w) :=
  match x with
  | none => none
  | some k => if some k ∈ L then none else some k
end Headline.Lazy
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
theorem geom (c : ℕ) : ∀ m, ∑ i ∈ Finset.range m, 2 ^ (c + i) + 2 ^ c = 2 ^ (c + m)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, show c + (m + 1) = c + m + 1 by omega, pow_succ]
    have := geom c m; omega
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem w_ge : 10 ^ 4 ≤ w := by
  have := h.hw
  exact le_trans (Nat.pow_le_pow_left (by omega) 4) this
theorem Q_le : 4 * ((2 ^ (l0 lam + 1) + EE N lam + n2v N lam) * (8 * (KK N lam + 1))) ≤ 2 ^ w := by
  have hL := L_ge h
  have hN := N_gt h
  have hw := h.hNw
  have he := ell1_le h
  have hx : l0 lam ≤ 11 * 2 ^ 16 + 11 := by have := h.hx; unfold l0 xx ell at *; omega
  set s := LL N / 4 with hsd
  have hs : LL N + 1 ≤ 2 ^ s := by
    have h2 := two_mul_le_pow (s - 3)
    have h8 : 2 ^ s = 2 ^ 3 * 2 ^ (s - 3) := by rw [← pow_add]; congr 1; omega
    omega
  have hK : KK N lam + 1 ≤ LL N + 1 := by unfold KK; omega
  have hn2 : n2v N lam ≤ EE N lam := by unfold EE; omega
  have hE : EE N lam = (KK N lam + 1) * (8 * (ell lam + 1)) := by unfold EE n2v mS; ring
  have p1 : (KK N lam + 1) * 2 ^ (l0 lam + 1) ≤ 2 ^ (LL N - 3) := by
    calc (KK N lam + 1) * 2 ^ (l0 lam + 1) ≤ 2 ^ s * 2 ^ (l0 lam + 1) := Nat.mul_le_mul_right _ (hK.trans hs)
      _ = 2 ^ (s + (l0 lam + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ (LL N - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : (KK N lam + 1) * EE N lam * 2 ^ 6 ≤ 2 ^ (LL N - 3) := by
    rw [hE]
    calc (KK N lam + 1) * ((KK N lam + 1) * (8 * (ell lam + 1))) * 2 ^ 6 =
          (KK N lam + 1) * (KK N lam + 1) * ((ell lam + 1) * 2 ^ 9) := by ring
      _ ≤ 2 ^ s * 2 ^ s * (2 ^ (2 ^ 16 + 1) * 2 ^ 9) :=
          Nat.mul_le_mul (Nat.mul_le_mul (hK.trans hs) (hK.trans hs)) (Nat.mul_le_mul_right _ he)
      _ = 2 ^ (s + s + (2 ^ 16 + 1 + 9)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (LL N - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (LL N - 1) = 2 ^ 2 * 2 ^ (LL N - 3) := by rw [← pow_add]; congr 1; omega
  have e1 : 4 * ((2 ^ (l0 lam + 1) + EE N lam + n2v N lam) * (8 * (KK N lam + 1))) ≤
      32 * ((KK N lam + 1) * 2 ^ (l0 lam + 1)) + (KK N lam + 1) * EE N lam * 2 ^ 6 := by
    have : 4 * ((2 ^ (l0 lam + 1) + EE N lam + n2v N lam) * (8 * (KK N lam + 1))) =
        32 * ((KK N lam + 1) * 2 ^ (l0 lam + 1)) + 32 * ((KK N lam + 1) * EE N lam) +
          32 * ((KK N lam + 1) * n2v N lam) := by ring
    have h3 : (KK N lam + 1) * n2v N lam ≤ (KK N lam + 1) * EE N lam := Nat.mul_le_mul_left _ hn2
    rw [this]; norm_num; omega
  omega
theorem K_pos : 0 < KK N lam := by have := l0_le h; unfold KK; omega
theorem sum_nT : ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ 3 * N := by
  obtain ⟨K', hK'⟩ : ∃ K', KK N lam = K' + 1 := ⟨KK N lam - 1, by have := K_pos h; omega⟩
  rw [hK', Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range K', nTv N lam i ≤ ∑ i ∈ Finset.range K', 2 ^ (l0 lam + 1 + i) :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  have h2 := geom (l0 lam + 1) K'
  have h3 : l0 lam + 1 + K' = LL N := by have := l0_le h; unfold KK at hK'; omega
  have h4 : nTv N lam K' ≤ N := min_le_right _ _
  have h5 := N_gt h
  have h6 : 2 ^ LL N = 2 * 2 ^ (LL N - 1) := by
    rw [← pow_succ']; congr 1; have := L_ge h; omega
  rw [h3] at h2
  have h7 := Nat.two_pow_pos (l0 lam + 1)
  omega
end num
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
noncomputable def fCv (i : ℕ) : ℕ := Classical.choose (Classical.choose_spec (hX w (nTv N lam i) lam h.hlam (nT_ge h i) (nT_le h i) h.hw))
theorem rhy : RHy (baseI hX hC h CP CX CB cCL cCE cCB) (nTv N lam) (n2v N lam) (mS lam) (mS lam) := by
  have hE := E_small h; have hN := N_gt h; have hl := pl0_lt h; have hw := h.hNw
  have hs := sum_nT h
  refine ⟨by have := w_ge h; omega, le_refl _, fun i => ?_, le_refl _, ?_, ?_, K_pos h, ?_⟩
  · show 3 * nTv N lam i ≤ cSpv N lam i; unfold cSpv; omega
  · show 2 * (2 ^ (l0 lam + 1) + (n2v N lam + mS lam + mS lam)) + 1 < 2 ^ w
    rw [pow_succ]; unfold EE at hE; omega
  · show 2 ^ (l0 lam + 1) + (n2v N lam + mS lam + mS lam) + ∑ i ∈ Finset.range (KK N lam), nTv N lam i < 2 ^ w
    rw [pow_succ]; unfold EE at hE; omega
  · show 4 * ((2 ^ (l0 lam + 1) + (n2v N lam + mS lam + mS lam) + n2v N lam) * (8 * (KK N lam + 1))) ≤ 2 ^ w
    exact Q_le h
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def bI : IPar w :=
  baseI hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)
include h
end inst
end Headline.HBud
end
section
set_option autoImplicit false
namespace Headline.WSys
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy
variable {w K n : ℕ}
abbrev Step (Ω : Type) := Ω → PMF (Option Ω)
structure XSt (w K m₁ m₂ : ℕ) where
  tb : Trace
  S₁ : Fin m₁ → Elem w
  S₂ : Fin m₂ → Elem w
  r : Regs w K
  mem : Mem w
  h : LHist w
structure ISt (w n : ℕ) where
  I : Fin n → Elem w
  L : List Trace
  h : LHist w
  Q : List (Option (Word w))
end Headline.WSys
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
def extA {n : ℕ} (I : Fin n → Elem w) : ℕ → Elem w := fun j => if h : j < n then I ⟨j, h⟩ else none
def rsA (n : ℕ) (I : ℕ → Elem w) : Fin n → Elem w := fun j => I j
inductive Slot (w K m₁ m₂ : ℕ) where
  | emp : Slot w K m₁ m₂
  | real (x : XSt w K m₁ m₂) : Slot w K m₁ m₂
  | ideal (I : ℕ → Elem w) (L : List Trace) (h : LHist w) (Q : List (Option (Word w))) :
      Slot w K m₁ m₂
structure WPar (w K m₁ m₂ : ℕ) where
  R : Type
  Lab : Type
  n : ℕ → ℕ
  M : ℕ → Machine w K
  fu : ℕ → ℕ
  Tl : ℕ → ℕ
  Sim : ℕ → ℕ → PMF (List Trace)
  κ : (i : ℕ) → StashKernel w (n i) m₁ m₂
  eU : Lab → Type
  eν : (l : Lab) → PMF (eU l)
  eg : (l : Lab) → R → eU l → R
  mU : ℕ → Type
  mν : (i : ℕ) → PMF (mU i)
  mG : (i : ℕ) → R → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w
  qry : ℕ → R → Option (Word w)
  rcv : ℕ → R → Option (Word w) × Trace → R
  rcvB : ℕ → R → Trace → R
  absorb : ℕ → R → Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace → R
structure WS (w K m₁ m₂ : ℕ) (R : Type) where
  r : R
  sl : ℕ → Slot w K m₁ m₂
  gl : ℕ → List (Option (Word w))
  inp : ℕ → ℕ → Elem w
  out : ℕ → ℕ → Elem w
  flag : Bool
  dead : Bool
abbrev WPar.St (P : WPar w K m₁ m₂) : Type := WS w K m₁ m₂ P.R
inductive Ev (Lab : Type) where
  | env (l : Lab)
  | mrg (i : ℕ)
  | bld (i : ℕ)
  | lk (i : ℕ)
  | ext (i : ℕ)
def rep (L : List (Option (Word w))) : Bool := !(L.filter Option.isSome).Nodup
def KF {m : ℕ} (S : Fin m → Elem w) : Prop :=
  ∀ p q (k v v' : Word w), S p = some (k, v) → S q = some (k, v') → v = v'
noncomputable def badX {m₁ m₂ : ℕ} (L : List (Option (Word w))) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) : Bool := by
  classical exact rep L || !decide (KF S₁) || !decide (KF S₂)
noncomputable def gIn {n : ℕ} (a : Fin n → Elem w) : Fin n → Elem w := by
  classical exact if DistinctKeys a then a else fun _ => none
noncomputable def badIn {n : ℕ} (a : Fin n → Elem w) : Bool := by
  classical exact !decide (DistinctKeys a)
def zArr : ℕ → Elem w := fun _ => none
section upd
variable (P : WPar w K m₁ m₂)
def kill (ω : P.St) : P.St := { ω with dead := true }
def mkX (X : ℕ) (ω : P.St) (L : List (Option (Word w))) (s : Slot w K m₁ m₂) : P.St :=
  { ω with
    sl := Function.update ω.sl X s
    gl := Function.update ω.gl X L }
noncomputable def setInp (i : ℕ) (ω : P.St) (a : Fin (P.n i) → Elem w) : P.St :=
  { ω with
    inp := Function.update ω.inp i (extA (gIn a))
    out := fun _ => zArr
    flag := ω.flag || badIn a }
def bldR (i : ℕ) (ω : P.St) (r1 : Regs w K) (mem1 : Mem w) (tb : Trace) : P.St :=
  { ω with
    r := P.rcvB i ω.r tb
    sl := Function.update ω.sl i (.real ⟨tb, readArrAt (3 * P.n i) m₁ mem1,
      readArrAt (3 * P.n i + 3 * m₁) m₂ mem1, r1, mem1, []⟩)
    gl := Function.update ω.gl i []
    inp := Function.update ω.inp i zArr }
def bldI (i : ℕ) (ω : P.St) (L : List Trace) : P.St :=
  { ω with
    r := P.rcvB i ω.r (L.getD 0 [])
    sl := Function.update ω.sl i (.ideal (extA (rsA (P.n i) (ω.inp i))) L [] [])
    gl := Function.update ω.gl i []
    inp := Function.update ω.inp i zArr }
def gq (i : ℕ) (ω : P.St) : Option (Word w) := guardQ (P.qry i ω.r) (ω.gl i)
noncomputable def lkR (i : ℕ) (ω : P.St) (x : XSt w K m₁ m₂) (r' : Regs w K) (mem' : Mem w)
    (tr : Trace) : P.St :=
  { ω with
    r := P.rcv i ω.r (combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)
    sl := Function.update ω.sl i (.real ⟨x.tb, x.S₁, x.S₂, r', mem',
      x.h ++ [(combAnswer x.S₁ x.S₂ (gq P i ω) (answer r'), tr)]⟩)
    gl := Function.update ω.gl i (ω.gl i ++ [P.qry i ω.r]) }
noncomputable def lkI (i : ℕ) (ω : P.St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) : P.St :=
  { ω with
    r := P.rcv i ω.r (idealAnswer (rsA (P.n i) I) (gq P i ω), L.getD (h.length + 1) [])
    sl := Function.update ω.sl i (.ideal I L
      (h ++ [(idealAnswer (rsA (P.n i) I) (gq P i ω), L.getD (h.length + 1) [])]) (Q ++ [gq P i ω]))
    gl := Function.update ω.gl i (ω.gl i ++ [P.qry i ω.r]) }
noncomputable def finW (i : ℕ) (ω : P.St) (z : OutcomeX w (P.n i) m₁ m₂) : P.St :=
  { ω with
    r := P.absorb i ω.r (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.2)
    sl := Function.update ω.sl i .emp
    out := Function.update ω.out i (extA z.2.2.2.2.1)
    flag := ω.flag || badX (ω.gl i) z.2.1 z.2.2.1 }
end upd
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
noncomputable def bldS (i : ℕ) (ω : P.St) : PMF (Option P.St) :=
  if i ≤ k then (P.Sim i (P.Tl i)).map fun L => some (bldI P i ω L)
  else ((P.M i).run O (P.fu i) (setIn (fun _ => Word.zero w) buildCmd)
      (loadArr (rsA (P.n i) (ω.inp i)))).map fun
    | none => none
    | some (r1, mem1, tb) => some (bldR P i ω r1 mem1 tb)
noncomputable def lkS (i : ℕ) (ω : P.St) : PMF (Option P.St) :=
  if i ≤ k then
    match ω.sl i with
    | .ideal I L h Q => PMF.pure (some (lkI P i ω I L h Q))
    | _ => PMF.pure (some ω)
  else
    match ω.sl i with
    | .real x => ((P.M i).run O (P.fu i) (setIn x.r (lookupCmdX x.S₁ x.S₂ (gq P i ω))) x.mem).map
        fun
        | none => none
        | some (r', mem', tr) => some (lkR P i ω x r' mem' tr)
    | _ => PMF.pure (some ω)
noncomputable def extI (i : ℕ) (ω : P.St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) : PMF (Option P.St) :=
  (P.κ i (rsA (P.n i) I) Q (L.getD 0 []) h).bind fun f =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (P.n i)))).map fun (σ : Equiv.Perm (Fin (P.n i))) =>
      some (finW P i ω (L.getD 0 [], placeArr (rsA (P.n i) I) f.1 ∘ ⇑σ₁,
        placeArr (rsA (P.n i) I) f.2 ∘ ⇑σ₂, h, tableOf (rsA (P.n i) I) f Q ∘ ⇑σ,
        L.getD (P.Tl i + 1) []))
noncomputable def extS (i : ℕ) (ω : P.St) : PMF (Option P.St) :=
  if i ≤ k then
    match ω.sl i with
    | .ideal I L h Q => extI P i ω I L h Q
    | _ => PMF.pure (some ω)
  else
    match ω.sl i with
    | .real x => ((P.M i).run O (P.fu i) (setIn x.r extractCmd) x.mem).map fun
        | none => none
        | some (_, mem3, te) => some (finW P i ω (x.tb, x.S₁, x.S₂, x.h, readArr (P.n i) mem3, te))
    | _ => PMF.pure (some ω)
noncomputable def stepN : Ev P.Lab → Step P.St
  | .env l => fun ω => (P.eν l).map fun u => some { ω with r := P.eg l ω.r u }
  | .mrg i => fun ω => (P.mν i).map fun u => some (setInp P i ω (P.mG i ω.r ω.out u))
  | .bld i => bldS P k O i
  | .lk i => lkS P k O i
  | .ext i => extS P k O i
noncomputable def stepF (e : Ev P.Lab) (ω : P.St) : PMF P.St :=
  (stepN P k O e ω).map fun o => o.getD (kill P ω)
noncomputable def runF : List (Ev P.Lab) → P.St → PMF P.St
  | [], ω => PMF.pure ω
  | e :: l, ω => (stepF P k O e ω).bind (runF l)
noncomputable def outW {β : Type} (F : P.R → β) (ω : P.St) : PMF (Option (β × Bool)) :=
  PMF.pure (if ω.dead then none else some (F ω.r, ω.flag))
noncomputable def world {β : Type} (evs : List (Ev P.Lab)) (ω₀ : P.St) (F : P.R → β) :
    PMF (Option (β × Bool)) :=
  (runF P k O evs ω₀).bind (outW P F)
end steps
section tape
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
@[reducible] def evU : Ev P.Lab → Type
  | .env l => P.eU l
  | .mrg i => P.mU i
  | .bld i => List Trace × (Fin (P.fu i) → Tape.Coin (P.M i))
  | .lk i => Fin (P.fu i) → Tape.Coin (P.M i)
  | .ext i => Fin (P.fu i) → Tape.Coin (P.M i)
noncomputable def evν : (e : Ev P.Lab) → PMF (evU P e)
  | .env l => P.eν l
  | .mrg i => P.mν i
  | .bld i => (P.Sim i (P.Tl i)).bind fun L =>
      (PMF.uniformOfFintype (Fin (P.fu i) → Tape.Coin (P.M i))).map fun t => (L, t)
  | .lk i => PMF.uniformOfFintype (Fin (P.fu i) → Tape.Coin (P.M i))
  | .ext i => PMF.uniformOfFintype (Fin (P.fu i) → Tape.Coin (P.M i))
noncomputable def evg : (e : Ev P.Lab) → P.St → evU P e → P.St
  | .env l => fun ω u => { ω with r := P.eg l ω.r u }
  | .mrg i => fun ω u => setInp P i ω (P.mG i ω.r ω.out u)
  | .bld i => fun ω u => if i ≤ k then bldI P i ω u.1 else
      match Tape.detRun (P.M i) O (P.fu i) u.2 (setIn (fun _ => Word.zero w) buildCmd)
          (loadArr (rsA (P.n i) (ω.inp i))) with
      | none => kill P ω
      | some (r1, mem1, tb) => bldR P i ω r1 mem1 tb
  | .lk i => fun ω u => if i ≤ k then
        (match ω.sl i with
        | .ideal I L h Q => lkI P i ω I L h Q
        | _ => ω)
      else
        (match ω.sl i with
        | .real x =>
          (match Tape.detRun (P.M i) O (P.fu i) u (setIn x.r (lookupCmdX x.S₁ x.S₂ (gq P i ω))) x.mem
            with
          | none => kill P ω
          | some (r', mem', tr) => lkR P i ω x r' mem' tr)
        | _ => ω)
  | .ext i => fun ω u =>
      match ω.sl i with
      | .real x =>
        (match Tape.detRun (P.M i) O (P.fu i) u (setIn x.r extractCmd) x.mem with
        | none => kill P ω
        | some (_, mem3, te) => finW P i ω (x.tb, x.S₁, x.S₂, x.h, readArr (P.n i) mem3, te))
      | _ => ω
end tape
section life
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
def mkR (X : ℕ) (s : P.St × List (Option (Word w))) (x : XSt w K m₁ m₂) : P.St :=
  mkX P X s.1 s.2 (.real x)
def mkI (X : ℕ) (s : P.St × List (Option (Word w))) (y : ISt w (P.n X)) : P.St :=
  mkX P X s.1 s.2 (.ideal (extA y.I) y.L y.h y.Q)
end life
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WHyb
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys Headline.WOram
variable {w K m₁ m₂ : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
def HybOK (n : ℕ) (M : Machine w K) (fuel : ℕ) (Sim : ℕ → PMF (List Trace))
    (κ : StashKernel w n m₁ m₂) (τ : ℕ) (ε : ℝ) : Prop :=
  ∀ {Pt S U β : Type} (pre : Oracle w → PMF Pt) (E : Oracle w → Pt → Env w S U)
    (s0 : Oracle w → Pt → Trace → S) (I : Oracle w → Pt → Fin n → Elem w)
    (post : Oracle w → Pt → Option (OutcomeX w n m₁ m₂ × S) → PMF β) (T : ℕ),
    (∀ O O', (∀ x, (x 2 : ℕ) ≠ τ → O x = O' x) →
      pre O = pre O' ∧ E O = E O' ∧ s0 O = s0 O' ∧ I O = I O' ∧ post O = post O') →
    (∀ O, ∀ p ∈ (pre O).support, ∀ (ρ : Fin T → U) t,
      Valid (envAdv (E O p) (I O p) 0 (s0 O p t) ρ)) →
    Close ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          (lazyWithX m₁ m₂ (E O p) (s0 O p) M fuel O (I O p) T π).bind (post O p))
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => (pre O).bind fun p =>
        (lazyIdealX m₁ m₂ Sim κ (E O p) (s0 O p) (I O p) T).bind (post O p)) ε
theorem hybOK_of {n : ℕ} {M : Machine w K} {fuel : ℕ} {ε : ℝ} {τ b c : ℕ}
    (hQ : QueriesWithin M τ b c) (hsec : HTSecureXA n m₁ m₂ M fuel ε) :
    ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂), KernelOK κ ∧
      HybOK n M fuel Sim κ τ ε :=
  hyb_step hQ hsec
section nonvac
def haltM : Machine w K := ⟨fun _ => .halt⟩
end nonvac
end Headline.WHyb
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
def aliveB (b r : ℕ) : Bool := fullR K r (tgt K b) && decide (bt K r (tgt K b) = b)
end alive
structure Glue (Lab : Type) where
  ga : ℕ → List Lab
  gl : ℕ → ℕ → List Lab
  gb : ℕ → List Lab
  gc : ℕ → List Lab
  gd : ℕ → List Lab
section sched
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
def envs (l : List Lab) : List (Ev Lab) := l.map Ev.env
def extIf (c b : ℕ) : List (Ev Lab) :=
  if c + 1 = T ∨ aliveB K b ((c + 1) / P0) = false then [Ev.ext b] else []
def lvl (c i : ℕ) : List (Ev Lab) :=
  envs (G.gl c i) ++ (if fullR K (c / P0) i = true then
    Ev.lk (bt K (c / P0) i) :: extIf P0 K T c (bt K (c / P0) i) else [])
def lks (c : ℕ) : List (Ev Lab) := (List.range K).flatMap (lvl P0 K G T c)
def rbd (c : ℕ) : List (Ev Lab) :=
  if due P0 (c + 1) = true then envs (G.gc c) ++ Ev.mrg ((c + 1) / P0) :: Ev.bld ((c + 1) / P0) ::
    ((if c + 1 = T then [Ev.ext ((c + 1) / P0)] else []) ++ envs (G.gd c)) else []
def acc (c : ℕ) : List (Ev Lab) := envs (G.ga c) ++ lks P0 K G T c ++ envs (G.gb c) ++ rbd P0 G T c
def schedE : List (Ev Lab) := (List.range T).flatMap (acc P0 K G T)
def TlS (X : ℕ) : ℕ := ((List.range' (X * P0) (T - X * P0)).filter fun c => aliveB K X (c / P0)).length
end sched
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.WMerge
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit OptCompactLib Equiv
open Headline.WOram
variable {w : ℕ}
def nsB {m : ℕ} (n0 : ℕ) (ns : Fin m → ℕ) : Fin (m + 1) → ℕ := Fin.cons n0 ns
def yB {m n0 : ℕ} {ns : Fin m → ℕ} (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    (i : Fin (m + 1)) → Fin (nsB n0 ns i) → Rec w 3 :=
  Fin.cons (α := fun i => Fin (nsB n0 ns i) → Rec w 3) (fun j => encElem (d j))
    (fun t j => encElem (tabs t j))
structure Lay (w m n0 nT : ℕ) (ns : Fin m → ℕ) where
  bs : Fin (m + 1) → ℕ
  rz : Fin (m + 1) → ℕ
  W : ℕ
  Q : ℕ
  tb : ℕ
  tSp : ℕ
  hL : BSL (w := w) (nsB n0 ns) bs rz W Q tb tSp nT
def cst (nT : ℕ) : Fin nT → Elem w := fun _ => some (OblivRAM.Word.zero w, OblivRAM.Word.zero w)
def rdT (tb nT : ℕ) (mem : Mem w) : Fin nT → Elem w := fun j => decElem (readRecs w 3 nT tb mem j)
def okR {m n0 : ℕ} {ns : Fin m → ℕ} (nT : ℕ) (y : (i : Fin (m + 1)) → Fin (nsB n0 ns i) → Rec w 3) : Prop :=
  Exch.nR mkR (cat (nsB n0 ns) (fun i r => nrm (y i r))) ≤ nT
section merge
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
noncomputable def circ : Circuit (OblivRAM.Word w) :=
  cBs hA.orp hA.multi hA.cmp hA.rd (nsB n0 ns) L.bs L.rz L.W L.Q L.tb L.tSp nT
open Classical in
noncomputable def mOut (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (u : Circuit.Tape (circ hA L)) : Fin nT → Elem w :=
    if okR nT (yB d tabs) then rdT L.tb nT (Circuit.run (circ hA L) u (wB (nsB n0 ns) L.bs base (yB d tabs)))
    else cst nT
@[irreducible] def MT : Type := Circuit.Tape (circ hA L)
theorem MT_eq : MT hA L = Circuit.Tape (circ hA L) := by unfold MT; rfl
noncomputable def MT.e : MT hA L ≃ Circuit.Tape (circ hA L) := Equiv.cast (MT_eq hA L)
noncomputable instance instFintypeMT : Fintype (MT hA L) := Fintype.ofEquiv _ (MT.e hA L).symm
instance instNonemptyMT : Nonempty (MT hA L) := (MT.e hA L).nonempty
noncomputable def mOutT (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (u : MT hA L) : Fin nT → Elem w :=
  mOut hA L base d tabs (MT.e hA L u)
end merge
def tabsOf (n : ℕ → ℕ) {m : ℕ} (s : Fin m → ℕ) (out : ℕ → ℕ → Elem w) : (t : Fin m) → Fin (n (s t)) → Elem w :=
  fun t j => out (s t) j
end Headline.WMerge
end
section
set_option autoImplicit false
namespace Headline.WNoOv
open Headline.HSched Headline.WSched
variable (K : ℕ)
def xs (X : ℕ) : List ℕ := (List.range K).filter fun i => xlR K X i
def src (X : ℕ) (t : Fin (xs K X).length) : ℕ := bt K (X - 1) ((xs K X).get t)
theorem xs_mem {X i : ℕ} : i ∈ xs K X ↔ i < K ∧ xlR K X i = true := by
  simp [xs]
theorem xs_get_mem (X : ℕ) (t : Fin (xs K X).length) : (xs K X).get t ∈ xs K X := List.get_mem _ _
theorem src_full {X : ℕ} (t : Fin (xs K X).length) : fullR K (X - 1) ((xs K X).get t) = true :=
  xlR_full K X _ ((xs_mem K).1 (xs_get_mem K X t)).2
theorem src_tgt {X : ℕ} (t : Fin (xs K X).length) : tgt K (src K X t) = (xs K X).get t :=
  (fullR_bt K _ _ (src_full K t)).2.1
end Headline.WNoOv
end
section
namespace Headline
open OblivRAM OblivRAMLib
variable {w K N : ℕ}
def haltM (w : ℕ) : Machine w 1021 := ⟨fun _ => .halt⟩
end Headline
end
section
set_option autoImplicit false
namespace Headline.HErr
open OblivRAM OblivRAMLib Headline.Inst Headline.RInst Headline.HInst Headline.HBud Headline.HSched
open scoped ENNReal
section budget
variable {w N lam : ℕ} (h : Hard w N lam)
noncomputable def dl (lam : ℕ) : ℝ := ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
end budget
end Headline.HErr
end
section
set_option autoImplicit false
namespace Headline.WBud
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WHyb
open Headline.HSched Headline.WSched Headline.HInst Headline.HErr
noncomputable def epsX (N lam X : ℕ) : ℝ := (nTv N lam (tgt (KK N lam) X) : ℝ) ^ 2 * dl lam
end Headline.WBud
end
section
set_option autoImplicit false
namespace Headline.WInst
set_option linter.constructorNameAsVariable false
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Lazy Headline.WOram
open Headline.WHyb Headline.WMerge Headline.HSched Headline.WSched Headline.HInst Headline.RInst
open Headline.HBud Headline.WNoOv Headline.WBud Headline.HErr Equiv
def nW (N lam i : ℕ) : ℕ := nTv N lam (tgt (KK N lam) i)
theorem src_tgtL (K X : ℕ) (l : List ℕ) (hl : l = xs K X) (t : Fin l.length) :
    tgt K (bt K (X - 1) (l.get t)) = l.get t := by
  subst hl; exact src_tgt K t
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def xsW (X : ℕ) : List ℕ :=
  xsI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC (X * 2 ^ l0 lam)
noncomputable def n1W (X : ℕ) : ℕ :=
  n1 (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) (X * 2 ^ l0 lam)
noncomputable def srcW (X : ℕ) (t : Fin (xsW hX hC h X).length) : ℕ :=
  bt (KK N lam) (X - 1) ((xsW hX hC h X).get t)
theorem xsW_eq (X : ℕ) : xsW hX hC h X = xs (KK N lam) X := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  unfold xsW
  show (List.range (KK N lam)).filter (fun i => xlR (KK N lam) (X * 2 ^ l0 lam / 2 ^ l0 lam) i) = _
  rw [Nat.mul_div_cancel _ hP]; rfl
theorem srcW_tgt (X : ℕ) (t : Fin (xsW hX hC h X).length) :
    tgt (KK N lam) (srcW hX hC h X t) = (xsW hX hC h X).get t :=
  src_tgtL _ X _ (xsW_eq hX hC h X) t
theorem blk_eq (X : ℕ) : CircBS.blk (n1W hX hC h X) (nTv N lam) (xsW hX hC h X) =
    nsB (n1W hX hC h X) (fun t => nW N lam (srcW hX hC h X t)) := by
  funext i
  refine Fin.cases rfl (fun t => ?_) i
  show nTv N lam ((xsW hX hC h X).get t) = nTv N lam (tgt (KK N lam) (srcW hX hC h X t))
  rw [srcW_tgt]
theorem tj_eq (X : ℕ) :
    (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.tj (X * 2 ^ l0 lam) =
      tgt (KK N lam) X := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  show tgt (KK N lam) (X * 2 ^ l0 lam / 2 ^ l0 lam) = _
  rw [Nat.mul_div_cancel _ hP]
theorem rhyB : RHy (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) :=
  rhy hX hC h _ _ _ _ _ _
noncomputable def layX (X : ℕ) :
    Lay w (xsW hX hC h X).length (n1W hX hC h X) (nW N lam X) (fun t => nW N lam (srcW hX hC h X t)) where
  bs := CircBS.blk (aD1 (bI hX hC h) (n2v N lam) (mS lam) (mS lam))
    (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cbase (xsW hX hC h X)
  rz := CircBS.blk (3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) (bI hX hC h).cSp (xsW hX hC h X)
  W := aWb (bI hX hC h) (n2v N lam) (mS lam) (mS lam)
  Q := aQb (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam)
  tb := (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cbase (tgt (KK N lam) X)
  tSp := (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cSp (tgt (KK N lam) X)
  hL := by
    have hb : CircBS.BSL (w := w) (CircBS.blk (n1W hX hC h X) (nTv N lam) (xsW hX hC h X))
        (CircBS.blk (aD1 (bI hX hC h) (n2v N lam) (mS lam) (mS lam))
          (mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cbase (xsW hX hC h X))
        (CircBS.blk (3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) (bI hX hC h).cSp (xsW hX hC h X))
        (aWb (bI hX hC h) (n2v N lam) (mS lam) (mS lam)) (aQb (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam))
        ((mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cbase
          ((mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.tj (X * 2 ^ l0 lam)))
        ((mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toA.cSp
          ((mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.tj (X * 2 ^ l0 lam)))
        (nTv N lam ((mkI (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.tj (X * 2 ^ l0 lam))) :=
      bsl hC (rhyB hX hC h) (X * 2 ^ l0 lam)
    rw [tj_eq, blk_eq] at hb
    exact hb
noncomputable def MW (i : ℕ) : Machine w 990 :=
  if i < 2 ^ w then Mlv hX h (tgt (KK N lam) i) i else Headline.WHyb.haltM
noncomputable def fW (i : ℕ) : ℕ := fCv hX h (tgt (KK N lam) i)
theorem mlv_spec (l τ : ℕ) (hτ : τ < 2 ^ w) :
    QueriesWithin (Mlv hX h l τ) τ 0 (2 ^ w) ∧
      HTSecureXA (nTv N lam l) (mS lam) (mS lam) (Mlv hX h l τ) (fCv hX h l)
        ((nTv N lam l : ℝ) ^ 2 * dl lam) := by
  have := (Classical.choose_spec (Classical.choose_spec
    (hX w (nTv N lam l) lam h.hlam (nT_ge h l) (nT_le h l) h.hw))) τ hτ
  exact ⟨this.1, this.2.2⟩
theorem hyb_ex (X : ℕ) : ∃ (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w (nW N lam X) (mS lam) (mS lam)),
    X < 2 ^ w → HybOK (nW N lam X) (MW hX h X) (fW hX h X) Sim κ X (epsX N lam X) := by
  by_cases hXw : X < 2 ^ w
  · obtain ⟨hQ, hS⟩ := mlv_spec hX h (tgt (KK N lam) X) X hXw
    obtain ⟨Sim, κ, -, hH⟩ := hybOK_of hQ hS
    refine ⟨Sim, κ, fun _ => ?_⟩
    simp only [MW, if_pos hXw]
    exact hH
  · exact ⟨fun _ => PMF.pure [], fun _ _ _ _ => PMF.pure (fun _ => none, fun _ => none),
      fun h' => absurd h' hXw⟩
structure OL (w m₁ m₂ : ℕ) (n0 : ℕ → ℕ) where
  R : Type
  Lab : Type
  eU : Lab → Type
  eν : (l : Lab) → PMF (eU l)
  eg : (l : Lab) → R → eU l → R
  qry : ℕ → R → Option (Word w)
  rcv : ℕ → R → Option (Word w) × Trace → R
  rcvB : ℕ → R → Trace → R
  absorb : ℕ → R → Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace → R
  d1 : (X : ℕ) → R → Fin (n0 X) → Elem w
  base : ℕ → R → Mem w
noncomputable def mGW (L : OL w (mS lam) (mS lam) (n1W hX hC h)) (X : ℕ) (r : L.R) (out : ℕ → ℕ → Elem w)
    (u : MT hC (layX hX hC h X)) : Fin (nW N lam X) → Elem w :=
  mOutT hC (layX hX hC h X) (L.base X r) (L.d1 X r) (tabsOf (nW N lam) (srcW hX hC h X) out) u
noncomputable def wpar (T : ℕ) (L : OL w (mS lam) (mS lam) (n1W hX hC h)) : WPar w 990 (mS lam) (mS lam) where
  R := L.R
  Lab := L.Lab
  n := nW N lam
  M := MW hX h
  fu := fW hX h
  Tl := TlS (2 ^ l0 lam) (KK N lam) T
  Sim := fun X => Classical.choose (hyb_ex hX h X)
  κ := fun X => Classical.choose (Classical.choose_spec (hyb_ex hX h X))
  eU := L.eU
  eν := L.eν
  eg := L.eg
  mU := fun X => MT hC (layX hX hC h X)
  mν := fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X))
  mG := mGW hX hC h L
  qry := L.qry
  rcv := L.rcv
  rcvB := L.rcvB
  absorb := L.absorb
end inst
end Headline.WInst
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
structure Pub (w : ℕ) where
  baseP : ℕ
  sbP : ℕ
  nL : ℕ → ℕ
  nI : ℕ → ℕ
  csb : ℕ → ℕ
  cbase : ℕ → ℕ
  lvl : ℕ → ℕ
  due : ℕ → Bool
  nA : ℕ → ℕ
  nB : ℕ → ℕ
  trA : ℕ → (ℕ → Trace) → List Trace → Trace
  trD : ℕ → (ℕ → Trace) → Trace
  srcs : ℕ → List ℕ
  bpre : ℕ → Trace
  bpost : ℕ → Trace
  p0 : ℕ
structure WR (w : ℕ) where
  h : Hist w
  c : ℕ
  L : List Trace
  ip : ℕ
  V : List (Ent w)
  rq : Fin 3 → Word w
  fnd : Bool
  an : Word w
  tr : Trace
  wt : List (Ent w)
  pend : ℕ → Trace
  lg : List (ℕ × ℕ)
inductive WLab where
  | ga (c : ℕ)
  | gl (c i : ℕ)
  | gb (c : ℕ)
  | gc (c : ℕ)
  | gd (c : ℕ)
def glue : Glue WLab where
  ga := fun c => [WLab.ga c]
  gl := fun c i => [WLab.gl c i]
  gb := fun c => [WLab.gb c]
  gc := fun c => [WLab.gc c]
  gd := fun c => [WLab.gd c]
def simSeg (L : List Trace) (i k : ℕ) : Trace :=
  ((List.range k).map fun j => L.getD (i + j) []).flatten
def lkV (V : List (Ent w)) (a : Word w) : Option (Ent w) := V.find? (fk a.val)
variable (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
def stA (c : ℕ) (r : WR w) : WR w :=
  { r with
    rq := (A r.h).encode
    fnd := ((lkV r.V ((A r.h).encode 1)).isSome)
    an := ((lkV r.V ((A r.h).encode 1)).map fun e => e 2).getD (Word.zero w)
    ip := r.ip + P.nL c
    tr := relT P.baseP (simSeg r.L r.ip (P.nL c)) ++ svTr P.sbP 990
    lg := r.lg ++ [(c, ((A r.h).encode 1).val)] }
def neW (r : WR w) : Ent w := ![r.rq 1, Word.zero w, if (r.rq 0).val = 1 then r.rq 2 else r.an]
def stB (c : ℕ) (r : WR w) : WR w :=
  let r1 : WR w :=
    { r with
      V := neW r :: r.V
      ip := r.ip + P.nI c
      c := c + 1
      tr := r.tr ++ ldTr P.sbP 990 ++ relT P.baseP (simSeg r.L r.ip (P.nI c)) }
  if P.due (c + 1) then r1 else { r1 with h := r1.h ++ [(r1.an, r1.tr)], tr := [] }
def stC (c : ℕ) (r : WR w) : WR w :=
  { r with
    ip := r.ip + P.nA c
    tr := r.tr ++ P.trA c (fun j => r.L.getD (r.ip + j) []) ((P.srcs c).map r.pend) }
def stD (c : ℕ) (r : WR w) : WR w :=
  { r with
    V := []
    wt := []
    ip := r.ip + P.nB c
    h := r.h ++ [(r.an, r.tr ++ P.trD c (fun j => r.L.getD (r.ip + j) []))]
    tr := [] }
def eg : WLab → WR w → Unit → WR w
  | .ga c, r, _ => stA P A c r
  | .gl _ _, r, _ => r
  | .gb c, r, _ => stB P c r
  | .gc c, r, _ => stC P c r
  | .gd c, r, _ => stD P c r
def qry (_X : ℕ) (r : WR w) : Option (Word w) := if r.fnd then none else some (r.rq 1)
def rcv (X : ℕ) (r : WR w) (z : Option (Word w) × Trace) : WR w :=
  { r with
    tr := r.tr ++ (ldTr (P.csb (P.lvl X)) 990 ++ (relT (P.cbase (P.lvl X)) z.2 ++ svTr (P.csb (P.lvl X)) 990))
    fnd := r.fnd || z.1.isSome
    an := if r.fnd then r.an else z.1.getD r.an }
def rcvB (X : ℕ) (r : WR w) (tb : Trace) : WR w :=
  { r with tr := r.tr ++ (P.bpre X ++ (relT (P.cbase (P.lvl X)) tb ++ P.bpost X)) }
def accSince (lg : List (ℕ × ℕ)) (t k : ℕ) : Bool := lg.any fun q => decide (t ≤ q.1 ∧ q.2 = k)
def staleW (X : ℕ) (r : WR w) (e : Ent w) : Bool := accSince r.lg (X * P.p0) (key e)
def freshSt {m₁ m₂ : ℕ} (X : ℕ) (r : WR w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    List (Ent w) :=
  (lvE (P.lvl X) S₁ S₂).filter fun e => !staleW P X r e
def absorb {m₁ m₂ : ℕ} (X : ℕ) (r : WR w)
    (z : Trace × (Fin m₁ → Elem w) × (Fin m₂ → Elem w) × LHist w × Trace) : WR w :=
  { r with
    wt := r.wt ++ (if X ∈ P.srcs r.c then freshSt P X r z.2.1 z.2.2.1 else [])
    pend := Function.update r.pend X z.2.2.2.2 }
def dedup : List (Ent w) → List (Ent w)
  | [] => []
  | e :: l => e :: (dedup l).filter fun e' => key e' ≠ key e
def tagLe (e e' : Ent w) : Bool := decide (key e < key e' ∨ (key e = key e' ∧ (e 1).val ≤ (e' 1).val))
def d1L (V wt : List (Ent w)) : List (Ent w) :=
  (dedup (V ++ wt.mergeSort tagLe)).filter realE
def toElem (e : Ent w) : Elem w := some (e 0, e 2)
def d1A (n : ℕ) (l : List (Ent w)) : Fin n → Elem w := fun i =>
  ((l.mergeSort fun e e' => decide (key e ≤ key e')).map toElem).getD i none
noncomputable def wol {m₁ m₂ : ℕ} (n0 : ℕ → ℕ) : OL w m₁ m₂ n0 where
  R := WR w
  Lab := WLab
  eU := fun _ => Unit
  eν := fun _ => PMF.pure ()
  eg := eg P A
  qry := qry
  rcv := rcv P
  rcvB := rcvB P
  absorb := absorb P
  d1 := fun X r => d1A (n0 X) (d1L r.V r.wt)
  base := fun _ _ _ => Word.zero w
def r₀ (L : List Trace) : WR w :=
  { h := [], c := 0, L := L, ip := 0, V := [], rq := fun _ => Word.zero w, fnd := false,
    an := Word.zero w, tr := [], wt := [], pend := fun _ => [], lg := [] }
def ω₀ {K m₁ m₂ : ℕ} (R : Type) (r : R) : WS w K m₁ m₂ R :=
  { r := r, sl := fun _ => .emp, gl := fun _ => [], inp := fun _ => zArr, out := fun _ => zArr,
    flag := false, dead := false }
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section gen
variable {w : ℕ} (I : Inst.IPar w)
def PbG (Q : WOL.Pub w) (srcs : ℕ → List ℕ) : WOL.Pub w :=
  { Q with
    baseP := I.toA.baseP
    sbP := I.toA.sbP
    nL := fun c => Dict.cnt (I.toA.pL c)
    nI := fun c => Dict.cnt (I.toA.pI c)
    csb := I.toA.csb
    cbase := I.toA.cbase
    lvl := tgt I.K
    due := due I.P0
    srcs := srcs
    p0 := I.P0 }
end gen
section data
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev aJ : APar w := (hJ hX hC h).toA
noncomputable abbrev pJ : RPar w := (hJ hX hC h).toR
noncomputable def ipI (c : ℕ) : ℕ := ∑ i ∈ Finset.range c, nR (aJ hX hC h) (pJ hX hC h) i
noncomputable def srcsI (c : ℕ) : List ℕ :=
  if due (2 ^ l0 lam) (c + 1) = true then List.ofFn (WInst.srcW hX hC h ((c + 1) / 2 ^ l0 lam)) else []
noncomputable abbrev PbI (Q : WOL.Pub w) : WOL.Pub w := PbG (hJ hX hC h) Q (srcsI hX hC h)
end data
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.WIPub
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call
section pub
variable {w : ℕ}
structure PS where
  ip : ℕ
  tr : Trace
  pend : ℕ → Trace
  htr : List Trace
  cnt : ℕ → ℕ
def ps₀ : PS := { ip := 0, tr := [], pend := fun _ => [], htr := [], cnt := fun _ => 0 }
variable (P : Pub w) (L : List Trace) (Tl : ℕ → ℕ)
def psStep (Ls : ℕ → List Trace) : Ev WLab → PS → PS
  | .env (.ga c), s => { s with ip := s.ip + P.nL c, tr := relT P.baseP (simSeg L s.ip (P.nL c)) ++ svTr P.sbP 990 }
  | .env (.gl _ _), s => s
  | .env (.gb c), s =>
    let t' : Trace := s.tr ++ ldTr P.sbP 990 ++ relT P.baseP (simSeg L s.ip (P.nI c))
    if P.due (c + 1) then { s with ip := s.ip + P.nI c, tr := t' }
    else { s with ip := s.ip + P.nI c, htr := s.htr ++ [t'], tr := [] }
  | .env (.gc c), s =>
    { s with ip := s.ip + P.nA c, tr := s.tr ++ P.trA c (fun j => L.getD (s.ip + j) []) ((P.srcs c).map s.pend) }
  | .env (.gd c), s =>
    { s with ip := s.ip + P.nB c, htr := s.htr ++ [s.tr ++ P.trD c (fun j => L.getD (s.ip + j) [])], tr := [] }
  | .mrg _, s => s
  | .bld i, s =>
    let t' : Trace := s.tr ++ (P.bpre i ++ (relT (P.cbase (P.lvl i)) ((Ls i).getD 0 []) ++ P.bpost i))
    { s with tr := t', cnt := Function.update s.cnt i 0 }
  | .lk i, s =>
    let ti : Trace := (Ls i).getD (s.cnt i + 1) []
    let t' : Trace := s.tr ++ (ldTr (P.csb (P.lvl i)) 990 ++ (relT (P.cbase (P.lvl i)) ti ++ svTr (P.csb (P.lvl i)) 990))
    { s with tr := t', cnt := Function.update s.cnt i (s.cnt i + 1) }
  | .ext i, s => { s with pend := Function.update s.pend i ((Ls i).getD (Tl i + 1) []) }
def psRun (Ls : ℕ → List Trace) : List (Ev WLab) → PS → PS
  | [], s => s
  | e :: l, s => psRun Ls l (psStep P L Tl Ls e s)
variable (Sim : ℕ → ℕ → PMF (List Trace))
noncomputable def drawsL : List (Ev WLab) → (ℕ → List Trace) → PMF (ℕ → List Trace)
  | [], Ls => PMF.pure Ls
  | .bld i :: l, Ls => (Sim i (Tl i)).bind fun Li => drawsL l (Function.update Ls i Li)
  | .env _ :: l, Ls => drawsL l Ls
  | .mrg _ :: l, Ls => drawsL l Ls
  | .lk _ :: l, Ls => drawsL l Ls
  | .ext _ :: l, Ls => drawsL l Ls
end pub
section final
variable {w N : ℕ}
noncomputable def SimO (SimP : ℕ → PMF (List Trace)) (nP : ℕ → ℕ) (Pb : Pub w)
    (Tl : ℕ → ℕ → ℕ) (Sim : ℕ → ℕ → ℕ → PMF (List Trace)) (sch : ℕ → List (Ev WLab)) (T : ℕ) :
    PMF (List Trace) :=
  (SimP (nP T)).bind fun L =>
    (drawsL (Tl T) (Sim T) (sch T) (fun _ => [])).map fun Ls => (psRun Pb L (Tl T) Ls (sch T) ps₀).htr
def gI {β : Type} : Option β → Option (β × Bool)
  | none => none
  | some h => some (h, false)
end final
end Headline.WIPub
end
section
set_option autoImplicit false
namespace Headline.WRelR
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section counts
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
def nAI (_c : ℕ) : ℕ := NPv N lam
def nBI (_c : ℕ) : ℕ := 3 * EE N lam
end counts
end Headline.WRelR
end
section
set_option autoImplicit false
namespace Headline.WRelQ
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.WRelR Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict Headline.CCall CombX.Call
section gen
variable {w : ℕ} (a : APar w) (p : RPar w)
def trXL (S : ℕ → Trace) : Trace :=
  ((List.range p.nX).map fun j => relT a.baseP (S j) ++ [(true, p.xout + j)]).flatten
def xlv (c' : ℕ) : List ℕ := (List.range a.L).filter fun j => p.xl c' j
def trXC (c' : ℕ) (pends : List Trace) : Trace :=
  ((xlv a p c').zip pends).flatMap fun q => ldTr (a.csb q.1) 990 ++ relT (a.cbase q.1) q.2
def trAg (c : ℕ) (S : ℕ → Trace) (pends : List Trace) : Trace :=
  trXL a p S ++ (svTr a.sbP 990 ++ (PerfORAM.EmbedR.circTrace (p.cA (c + 1)) ++
    (trXC a p (c + 1) pends ++ PerfORAM.EmbedR.circTrace (p.cB (c + 1)))))
def trBL (c' : ℕ) (S : ℕ → Trace) : Trace :=
  ((List.range (p.nB c' + 1)).map fun j =>
    (if j = 0 then [] else relT a.baseP (S (j - 1))) ++ [(false, p.src + j)]).flatten
def trDg (c : ℕ) (S : ℕ → Trace) : Trace :=
  PerfORAM.EmbedR.circTrace (p.cC (c + 1)) ++ (ldTr a.sbP 990 ++ trBL a p (c + 1) S)
end gen
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def QI : WOL.Pub w where
  baseP := (aJ hX hC h).baseP
  sbP := (aJ hX hC h).sbP
  nL := fun c => Dict.cnt ((aJ hX hC h).pL c)
  nI := fun c => Dict.cnt ((aJ hX hC h).pI c)
  csb := (aJ hX hC h).csb
  cbase := (aJ hX hC h).cbase
  lvl := tgt (hJ hX hC h).K
  due := due (hJ hX hC h).P0
  nA := nAI (N := N) (lam := lam)
  nB := nBI (N := N) (lam := lam)
  trA := trAg (aJ hX hC h) (pJ hX hC h)
  trD := trDg (aJ hX hC h) (pJ hX hC h)
  srcs := srcsI hX hC h
  bpre := fun _ => []
  bpost := fun X => svTr ((aJ hX hC h).csb (tgt (hJ hX hC h).K X)) 990
  p0 := (hJ hX hC h).P0
end inst
end Headline.WRelQ
end
section
set_option autoImplicit false
namespace Headline.HFinal
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def SimF (Q : WOL.Pub w) (Sim0 : ℕ → PMF (List Trace)) : ℕ → PMF (List Trace) :=
  WIPub.SimO Sim0 (ipI hX hC h) (PbI hX hC h Q) (fun T => TlS (2 ^ l0 lam) (KK N lam) T)
    (fun _ X => Classical.choose (WInst.hyb_ex hX h X)) (fun T => schedE (2 ^ l0 lam) (KK N lam) WOL.glue T)
end inst
end Headline.HFinal
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev WI (A : Adversary w N) (T : ℕ) : WPar w 990 (mS lam) (mS lam) :=
  WInst.wpar hX hC h T (WOL.wol (PbI hX hC h (WRelQ.QI hX hC h)) A (WInst.n1W hX hC h))
noncomputable abbrev worldI (A : Adversary w N) (T X : ℕ) (O : Oracle w) (L : List Trace) :
    PMF (Option (Hist w × Bool)) :=
  world (WI hX hC h A T) X O (schedE (2 ^ l0 lam) (KK N lam) WOL.glue T) (WOL.ω₀ (WOL.WR w) (WOL.r₀ L)) WOL.WR.h
end Headline.Pub
end


