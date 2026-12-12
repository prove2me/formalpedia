-- Prove2me | solution 1 for OptORAM.optorama_main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T20:39:26.405089+00:00
-- url     : https://prove2.me/submissions/b34a0a11-67de-4240-a2b1-f1fb16a96f6f

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_41.hex_43.Def_OptORAMBounds
import Theorems.hex_58.hex_3e.Thm_OptORAM_perfect_oram
import Theorems.hex_b3.hex_d1.Thm_OptORAM_optorama_hard

set_option autoImplicit false


/-! # OblivRAMLib.Basic — PMF/support lemmas for `Machine.run`, `realRun`, experiments, `Close`. -/

namespace OblivRAMLib

open OblivRAM

variable {w K N : ℕ}

/-! ## `Close` -/

theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this

theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε

theorem close_of_eq {α : Type*} {p q : PMF α} (h : p = q) {ε : ℝ} (hε : 0 ≤ ε) : Close p q ε :=
  h ▸ close_refl p hε

theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε

theorem close_symm {α : Type*} {p q : PMF α} {ε : ℝ} (h : Close p q ε) : Close q p ε := by
  intro E; rw [abs_sub_comm]; exact h E

theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)

/-! ## `Machine.run` equations -/

namespace Machine

theorem run_zero (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) :
    M.run O 0 r m = PMF.pure none := rfl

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

/-- A one-way skip (`sample 1`) is a deterministic register update that costs fuel but no trace. -/
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]

/-- Halting states: every completed run ends in a register file whose step is `halt`. -/
theorem halt_of_mem_support (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → M.step r' = .halt := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · next hs => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hs
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi
    · exact ih _ _ _ _ _ h

/-- The trace of a completed run is shorter than the fuel. -/
theorem trace_length_lt (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → t.length < f := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      have := ih _ _ _ _ _ hi; omega
    · have := ih _ _ _ _ _ h; omega

/-- Fuel monotonicity: once a run surely halts within `f` operations, more fuel changes nothing. -/
theorem run_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w), none ∉ (M.run O f r m).support →
      ∀ f', f ≤ f' → M.run O f' r m = M.run O f r m := by
  intro f
  induction f with
  | zero => intro r m h; simp [Machine.run] at h
  | succ f ih =>
    intro r m h f' hf'
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O _ r m hs, run_succ_halt M O _ r m hs]
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      rw [run_succ_read M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      rw [run_succ_write M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      rw [run_succ_sample M O _ r m hs]
      congr 1; funext i
      exact ih _ _ (by
        intro hn; apply h
        simp only [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, hn⟩) g hfg
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      rw [run_succ_query M O _ r m hs]
      exact ih _ _ h g hfg

end Machine

/-! ## `realRun` and the experiments -/

theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl

theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩

theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]

/-- Histories only grow: every completed history extends the starting one. -/
theorem prefix_of_mem_support_realRun (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M fuel O A T r m h).support → h <+: h' ∧ h'.length = h.length + T := by
  intro T
  induction T with
  | zero => intro r m h h' hh; rw [mem_support_realRun_zero] at hh; cases hh; simp
  | succ T ih =>
    intro r m h h' hh
    obtain ⟨r', m', tr, -, hh⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hh
    refine ⟨(List.prefix_append _ _).trans h1, ?_⟩
    simp at h2; omega

theorem mem_support_realExp (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (realExp M fuel A T).support ↔
      ∃ O, x ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  simp [realExp]

theorem mem_support_idealExp (Sim : ℕ → PMF (List Trace)) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (idealExp Sim A T).support ↔
      ∃ S ∈ (Sim T).support,
        x = some (idealRun A (fun i => S.getD i []) T (fun _ => Word.zero w) []) := by
  simp only [idealExp, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩

/-- `idealRun` only reads the simulated traces at indices `h.length, …, h.length + T - 1`. -/
theorem idealRun_congr (A : Adversary w N) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (D : Fin N → Word w) (h : Hist w),
      (∀ i, h.length ≤ i → i < h.length + T → S i = S' i) →
        idealRun A S T D h = idealRun A S' T D h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' D h hS
    simp only [idealRun]
    rw [hS h.length le_rfl (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)

theorem idealRun_length (A : Adversary w N) (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N → Word w) (h : Hist w), (idealRun A S T D h).length = h.length + T := by
  intro T; induction T with
  | zero => intros; rfl
  | succ T ih => intro D h; simp only [idealRun]; rw [ih]; simp; omega

/-! ## Monotonicity of the cost predicate -/

theorem costBound_mono {M : Machine w K} {fuel : ℕ} {C C' : ℕ → ℝ} {S S' : ℕ}
    (h : CostBound N M fuel C S) (hC : ∀ T, C T ≤ C' T) (hS : S ≤ S') :
    CostBound N M fuel C' S' := by
  intro O A T hh hm
  obtain ⟨h1, h2⟩ := h O A T hh hm
  exact ⟨h1.trans (hC T), fun x hx e he => (h2 x hx e he).trans_le hS⟩

theorem statSecure_mono {M : Machine w K} {fuel : ℕ} {ε ε' : ℕ → ℝ}
    (h : StatSecure N M fuel ε) (hε : ∀ T, ε T ≤ ε' T) : StatSecure N M fuel ε' := by
  obtain ⟨Sim, hS⟩ := h
  exact ⟨Sim, fun A T => close_mono (hS A T) (hε T)⟩

end OblivRAMLib



/-! # Headline, milestone 1: regime reduction and the PRF conjunct

`optorama_of_hard` proves the published `OptORAM.optorama` conclusion from
* `PerfectOramStmt` (the accepted `OptORAM.perfect_oram`, verbatim), and
* `HardStmt` (cost + random-oracle security, only in the hard regime
  `(N+1)^4 < ℓ^ℓ`, `(10(x+1))^4 ≤ w`, `2^50 < L+1`, and only for `1 ≤ T ≤ 2^w`).

Regimes: `ℓ^ℓ ≤ (N+1)^4` — halting machine (error ≥ 1 for `T ≥ 1`); `w < (10(x+1))^4` or
`L+1 ≤ 2^50` — `perfect_oram`; `T = 0` and `T > 2^w` — trivial; the PRF conjunct follows from
the random-oracle conjunct for every machine (`prf_of_close`). -/

namespace Headline

open OblivRAM OblivRAMLib

/-- Verbatim copy of `OptORAM.err`. -/
noncomputable def err (w N lam T : ℕ) : ℝ :=
  if T ≤ 2 ^ w then
    (T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
  else 1

/-- Verbatim copy of `OptORAM.costBound`. -/
noncomputable def costBound (N lam T : ℕ) : ℝ :=
  let L : ℝ := Nat.clog 2 N
  let l : ℝ := Nat.log 2 lam
  2 ^ 1200 * (T : ℝ) * (L + L ^ 2 / l ^ 2 + (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1)

/-- The accepted `OptORAM.perfect_oram`, as a proposition. -/
def PerfectOramStmt : Prop :=
  ∀ (w N : ℕ), 1 ≤ N → N < 2 ^ w →
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0)

/-- **Hard regime of OptORAMa.** With `ℓ = ⌊log₂ λ⌋`, `x = ⌊log₂ ℓ⌋`, `L = ⌈log₂ N⌉`:
if `(N+1)^4 < ℓ^ℓ`, `(10(x+1))^4 ≤ w` and `2^50 < L + 1`, there is a 1024-register machine
meeting the cost/space bound of `optorama` and, for `1 ≤ T ≤ 2^w`, the security bound
`T (N+1)² ℓ^(-ℓ/2)`. -/
def HardStmt : Prop :=
  ∀ (w N lam : ℕ), 1 ≤ N → 32 * N ≤ 2 ^ w → 2 ^ 16 ≤ lam →
    Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16 →
    (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam →
    (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w →
    2 ^ 50 < Nat.clog 2 N + 1 →
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (costBound N lam) (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) ∧
      ∀ (A : Adversary w N) (T : ℕ), 1 ≤ T → T ≤ 2 ^ w →
        Close (realExp M fuel A T) (idealExp Sim A T)
          ((T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹)

/-! ## Generic facts -/

theorem toOuterMeasure_le_one {α : Type*} (p : PMF α) (E : Set α) : p.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self E p a

theorem close_of_one_le {α : Type*} (p q : PMF α) {ε : ℝ} (h : 1 ≤ ε) : Close p q ε := by
  intro E
  have hp := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p E)
  have hq := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one q E)
  have hp0 := ENNReal.toReal_nonneg (a := p.toOuterMeasure E)
  have hq0 := ENNReal.toReal_nonneg (a := q.toOuterMeasure E)
  simp only [ENNReal.toReal_one] at hp hq
  rw [abs_le]; constructor <;> linarith

theorem map_decide_true {α : Type*} (p : PMF α) (E : Set α) (d : ∀ a, Decidable (a ∈ E)) :
    (p.map fun a => @decide (a ∈ E) (d a)) true = p.toOuterMeasure E := by
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  congr 1; funext a
  by_cases ha : a ∈ E <;> simp [ha]

variable {w K N : ℕ}

theorem realExp_zero (M : Machine w K) (fuel : ℕ) (A : Adversary w N) :
    realExp M fuel A 0 = PMF.pure (some []) := by
  simp only [realExp, realRun, PMF.bind_const]

theorem idealExp_zero (Sim : ℕ → PMF (List Trace)) (A : Adversary w N) :
    idealExp Sim A 0 = PMF.pure (some []) := by
  simp only [idealExp, idealRun]
  exact PMF.map_const _ _

/-- PRF conjunct from the random-oracle conjunct, for any machine (O8). -/
theorem prf_of_close (M : Machine w K) (fuel : ℕ) (Sim : ℕ → PMF (List Trace))
    (A : Adversary w N) (T : ℕ) {e : ℝ} (h : Close (realExp M fuel A T) (idealExp Sim A T) e)
    (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
    (E : Set (Option (Hist w))) :
    |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
        - ((idealExp Sim A T).toOuterMeasure E).toReal|
      ≤ e + prfAdv F (red M fuel A T E) := by
  classical
  have hF : accept ((PMF.uniformOfFintype Key).bind fun k => red M fuel A T E (F k)) =
      ((realExpPRF F M fuel A T).toOuterMeasure E).toReal := by
    simp only [accept, red, realExpPRF, ← PMF.map_bind]
    rw [map_decide_true]
  have hO : accept ((PMF.uniformOfFintype (Oracle w)).bind (red M fuel A T E)) =
      ((realExp M fuel A T).toOuterMeasure E).toReal := by
    have hred : red M fuel A T E = fun O => red M fuel A T E O := rfl
    rw [hred]
    simp only [accept, red, realExp, ← PMF.map_bind]
    rw [map_decide_true]
  have hadv : prfAdv F (red M fuel A T E) =
      |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
        - ((realExp M fuel A T).toOuterMeasure E).toReal| := by
    simp only [prfAdv]; rw [hF, hO]
  rw [hadv]
  have h1 := h E
  calc _ = |(((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((realExp M fuel A T).toOuterMeasure E).toReal)
          + (((realExp M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem err_nonneg (w N lam T : ℕ) : 0 ≤ err w N lam T := by
  unfold err; split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · norm_num

theorem costBound_nonneg (N lam T : ℕ) : 0 ≤ costBound N lam T := by
  unfold costBound; dsimp only
  have := div_nonneg (sq_nonneg (Nat.clog 2 N : ℝ)) (sq_nonneg (Nat.log 2 lam : ℝ))
  have := pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.log 2 lam))) 9
  have := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N)
  have := Nat.cast_nonneg (α := ℝ) T
  positivity

/-- The full published conclusion from cost + security for `1 ≤ T ≤ 2^w`. -/
theorem finish (lam : ℕ) (M : Machine w K) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)) {S : ℕ}
    (hc : CostBound N M fuel (costBound N lam) S)
    (hs : ∀ (A : Adversary w N) (T : ℕ), 1 ≤ T → T ≤ 2 ^ w →
      Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T)) :
    CostBound N M fuel (costBound N lam) S ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ err w N lam T + prfAdv F (red M fuel A T E)) := by
  have hall : ∀ (A : Adversary w N) (T : ℕ),
      Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T) := by
    intro A T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · rw [realExp_zero, idealExp_zero]; exact close_refl _ (err_nonneg _ _ _ _)
    by_cases hTw : T ≤ 2 ^ w
    · exact hs A T hT hTw
    · apply close_of_one_le; simp [err, hTw]
  refine ⟨hc, hall, fun Key _ _ F A T E => prf_of_close M fuel Sim A T (hall A T) Key F E⟩

/-! ## Arithmetic of the regimes -/

theorem log_ge (lam : ℕ) (hlam : 2 ^ 16 ≤ lam) : 16 ≤ Nat.log 2 lam := by
  have := Nat.log_mono_right (b := 2) hlam
  rwa [Nat.log_pow (by norm_num)] at this

theorem loglog_ge (lam : ℕ) (hlam : 2 ^ 16 ≤ lam) : 4 ≤ Nat.log 2 (Nat.log 2 lam) := by
  have := Nat.log_mono_right (b := 2) (log_ge lam hlam)
  rwa [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.log_pow (by norm_num)] at this

theorem clog_add_five_le (N w : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) :
    Nat.clog 2 N + 5 ≤ w := by
  have hw : 5 ≤ w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : N ≤ 2 ^ (w - 5) := by
    have : 2 ^ w = 32 * 2 ^ (w - 5) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    omega
  have := Nat.clog_le_of_le_pow this
  omega

/-- `(L+1)^3 ≤ 2^100 x^9` when `L + 1 ≤ (10(x+1))^4`, `1 ≤ x ≤ 2^16`. -/
theorem cube_le_pw (L x : ℕ) (hL : L + 1 ≤ (10 * (x + 1)) ^ 4) (hx1 : 1 ≤ x) (hx : x ≤ 2 ^ 16) :
    (L + 1) ^ 3 ≤ 2 ^ 100 * x ^ 9 := by
  calc (L + 1) ^ 3 ≤ ((10 * (x + 1)) ^ 4) ^ 3 := Nat.pow_le_pow_left hL 3
    _ = 10 ^ 12 * (x + 1) ^ 12 := by ring
    _ ≤ 10 ^ 12 * (2 * x) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12)
    _ = 10 ^ 12 * 2 ^ 12 * x ^ 3 * x ^ 9 := by ring
    _ ≤ 10 ^ 12 * 2 ^ 12 * (2 ^ 16) ^ 3 * x ^ 9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3))
    _ ≤ 2 ^ 100 * x ^ 9 := Nat.mul_le_mul_right _ (by norm_num)

theorem cube_le_smallL (L : ℕ) (hL : L + 1 ≤ 2 ^ 50) : (L + 1) ^ 3 ≤ 2 ^ 100 * (L + 1) := by
  calc (L + 1) ^ 3 = (L + 1) ^ 2 * (L + 1) := by ring
    _ ≤ (2 ^ 50) ^ 2 * (L + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 2)
    _ = 2 ^ 100 * (L + 1) := by norm_num

/-- perfect_oram's cost is within `costBound` once `(L+1)^3 ≤ 2^100 (x^9 + L + 1)`. -/
theorem perfect_cost_le (N lam T : ℕ)
    (h : (Nat.clog 2 N + 1) ^ 3 ≤ 2 ^ 100 * (Nat.log 2 (Nat.log 2 lam) ^ 9 + Nat.clog 2 N + 1)) :
    2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3 ≤ costBound N lam T := by
  unfold costBound; dsimp only
  have hR : ((Nat.clog 2 N : ℝ) + 1) ^ 3 ≤
      2 ^ 100 * ((Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + Nat.clog 2 N + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    exact this
  have hq := div_nonneg (sq_nonneg (Nat.clog 2 N : ℝ)) (sq_nonneg (Nat.log 2 lam : ℝ))
  have hT := Nat.cast_nonneg (α := ℝ) T
  have hR' : ((Nat.clog 2 N : ℝ) + 1) ^ 3 ≤ 2 ^ 100 * ((Nat.clog 2 N : ℝ) +
      (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
      (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1) := by nlinarith
  calc 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3
      ≤ 2 ^ 1100 * (T : ℝ) * (2 ^ 100 * ((Nat.clog 2 N : ℝ) +
        (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
        (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1)) :=
        mul_le_mul_of_nonneg_left hR' (mul_nonneg (pow_nonneg (by norm_num) _) hT)
    _ = _ := by
      rw [show (2 : ℝ) ^ 1200 = 2 ^ 1100 * 2 ^ 100 by rw [← pow_add]]
      generalize (2 : ℝ) ^ 100 = c
      generalize (2 : ℝ) ^ 1100 = d
      ring

/-- In the regime `ℓ^ℓ ≤ (N+1)^4`, `ℓ^(ℓ/2) ≤ (N+1)^2`. -/
theorem rpow_le_of_triv (N l : ℕ) (h : l ^ l ≤ (N + 1) ^ 4) :
    (l : ℝ) ^ ((l : ℝ) / 2) ≤ ((N : ℝ) + 1) ^ 2 := by
  set a := (l : ℝ) ^ ((l : ℝ) / 2) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : a ^ 2 = (l : ℝ) ^ l := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hR : (l : ℝ) ^ l ≤ ((N : ℝ) + 1) ^ 4 := by exact_mod_cast h
  have hb : 0 ≤ ((N : ℝ) + 1) ^ 2 := sq_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_lt_mul'' hc hc hb hb]

/-! ## The halting machine -/

/-- Halts at once on every register file. -/
def haltM (w : ℕ) : Machine w 1021 := ⟨fun _ => .halt⟩

theorem haltM_traces (O : Oracle w) (A : Adversary w N) :
    ∀ (T : ℕ) (r : Regs w 1021) (mem : Mem w) (h h' : Hist w),
      some h' ∈ (realRun (haltM w) 1 O A T r mem h).support →
      (∀ x ∈ h, x.2 = []) → ∀ x ∈ h', x.2 = [] := by
  intro T
  induction T with
  | zero =>
    intro r mem h h' hs hh
    simp only [realRun, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hs
    subst hs; exact hh
  | succ T ih =>
    intro r mem h h' hs hh
    rw [realRun, Machine.run_succ_halt _ _ _ _ _ rfl, PMF.pure_bind] at hs
    refine ih _ _ _ h' hs ?_
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hh x hx
    · simp only [List.mem_singleton] at hx; subst hx; rfl

theorem haltM_cost (lam : ℕ) (S : ℕ) :
    CostBound N (haltM w) 1 (costBound N lam) S := by
  intro O A T h hs
  have ht := haltM_traces O A T _ _ [] h hs (by simp)
  refine ⟨?_, fun x hx e he => by rw [ht x hx] at he; simp at he⟩
  have : (h.map fun x => ((x.2.length : ℕ) : ℝ)) = h.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun x hx => by simp [ht x hx]
  rw [this]; simp only [List.map_const', List.sum_replicate, smul_zero]
  exact costBound_nonneg N lam T

/-! ## The reduction -/

/-- **Milestone 1.** The published `optorama` conclusion from `perfect_oram` and `HardStmt`. -/
theorem optorama_of_hard (hP : PerfectOramStmt) (hH : HardStmt) (w N lam : ℕ) (hN : 1 ≤ N)
    (hNw : 32 * N ≤ 2 ^ w) (hlam : 2 ^ 16 ≤ lam)
    (hlam' : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (costBound N lam) (2 ^ 1200 * (N + (Nat.log 2 lam) ^ 12)) ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ err w N lam T + prfAdv F (red M fuel A T E)) := by
  have hl := log_ge lam hlam
  have hx := loglog_ge lam hlam
  have hLw := clog_add_five_le N w hN hNw
  -- R-triv
  by_cases htriv : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam
  swap
  · refine ⟨haltM w, 1, fun _ => PMF.pure [], ?_⟩
    apply finish lam _ _ _ (haltM_cost lam _)
    intro A T hT hTw
    apply close_of_one_le
    have hr := rpow_le_of_triv N (Nat.log 2 lam) (by omega)
    have hpos : 0 < (Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Nat.log 2 lam by omega)) _
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    simp only [err, hTw, if_true]
    rw [← div_eq_mul_inv, one_le_div hpos]
    nlinarith [sq_nonneg ((N : ℝ) + 1)]
  -- perfect_oram regimes
  have hperf : (Nat.clog 2 N + 1) ^ 3 ≤
      2 ^ 100 * (Nat.log 2 (Nat.log 2 lam) ^ 9 + Nat.clog 2 N + 1) →
      ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (costBound N lam) (2 ^ 1200 * (N + (Nat.log 2 lam) ^ 12)) ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T) (err w N lam T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ err w N lam T + prfAdv F (red M fuel A T E)) := by
    intro hc3
    obtain ⟨M, fuel, hc, Sim, hs⟩ := hP w N hN (by omega)
    refine ⟨M, fuel, Sim, ?_⟩
    apply finish lam M fuel Sim
    · refine costBound_mono hc (fun T => perfect_cost_le N lam T hc3) ?_
      have : N + 1 ≤ N + Nat.log 2 lam ^ 12 :=
        Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) this
    · intro A T _ _
      exact close_mono (hs A T) (err_nonneg _ _ _ _)
  by_cases hpw : w < (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4
  · apply hperf
    have := cube_le_pw (Nat.clog 2 N) _ (by omega) (by omega) hlam'
    exact this.trans (Nat.mul_le_mul_left _ (by omega))
  by_cases hsL : Nat.clog 2 N + 1 ≤ 2 ^ 50
  · apply hperf
    exact (cube_le_smallL _ hsL).trans (Nat.mul_le_mul_left _ (by omega))
  -- R-hard
  obtain ⟨M, fuel, Sim, hc, hs⟩ := hH w N lam hN hNw hlam hlam' htriv (by omega) (by omega)
  refine ⟨M, fuel, Sim, finish lam M fuel Sim hc fun A T hT hTw => ?_⟩
  simp only [err, hTw, if_true]
  exact hs A T hT hTw

end Headline



open OblivRAM

theorem solution (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) (hlam : 2 ^ 16 ≤ lam)
    (hlam' : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel (OptORAM.costBound N lam) (2 ^ 1200 * (N + (Nat.log 2 lam) ^ 12)) ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T) (OptORAM.err w N lam T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ OptORAM.err w N lam T + prfAdv F (red M fuel A T E)) :=
  Headline.optorama_of_hard (fun w N hN hNw => OptORAM.perfect_oram w N hN hNw)
    (fun w N lam hN hNw hlam hlam' htriv hw hL => OptORAM.optorama_hard w N lam hN hNw hlam hlam' htriv hw hL)
    w N lam hN hNw hlam hlam'
