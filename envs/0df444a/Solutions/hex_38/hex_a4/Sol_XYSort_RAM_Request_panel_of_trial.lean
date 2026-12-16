-- Prove2me | solution 1 for XYSort.RAM.Request.panel_of_trial
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:04:47.986079+00:00
-- url     : https://prove2.me/submissions/c3370bbc-aaa1-4b14-91f6-5eda8f421759

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_f5.hex_03.Thm_XYSort_RAM_Request_Post_afterBlocks

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
theorem off_zero (n : ℕ) (F : Family M) : off n F 0=0 := by simp [off]

theorem off_next (n : ℕ) (F : Family M) (i : Fin F.ℓ) :
    off n F (i.val+1)=off n F i.val+count n F i := by
  have eq : (univ.filter fun j : Fin F.ℓ => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin F.ℓ => j.val < i.val) := by
    ext j; simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff];omega
  unfold off; rw [eq,sum_insert (by simp),add_comm]

theorem off_le (n : ℕ) (F : Family M) (i : ℕ) : off n F i ≤ ∑ j, count n F j :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem Bounds.endpos (b : Bounds n F) (i : Fin F.ℓ) :
    off n F i.val + count n F i ≤ capacity n := by
  rw [← off_next]; exact (off_le _ _ _).trans b.fits

end XYSort.RAM.BlockDraw
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.ActiveRows
section
namespace XYSort
open Module Finset
namespace VertexRows
variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
/-- A linear functional separates a row outside the span of the tight rows.
Follow its negative until the first new constraint becomes tight. -/
private theorem extend (A : I → E) (S : Finset I) (φ : E →ₗ[ℝ] ℝ)
    (feasible : ∀ i, 1 ≤ φ (A i)) (tight : ∀ i ∈ S, φ (A i) = 1)
    {i : I} (outside : A i ∉ Submodule.span ℝ (A '' (S : Set I))) :
    ∃ (T : Finset I) (ψ : E →ₗ[ℝ] ℝ), S.card < T.card ∧
      (∀ i, 1 ≤ ψ (A i)) ∧ ∀ i ∈ T, ψ (A i) = 1 := by
  classical
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem outside
  let g := (f (A i))⁻¹ • f
  have vanishes (j : I) (hj : j ∈ S) : g (A j) = 0 := by
    have mem : A j ∈ Submodule.span ℝ (A '' (S : Set I)) :=
      Submodule.subset_span ⟨j,hj,rfl⟩
    have hzero := LinearMap.mem_ker.mp (ker mem)
    simp [g,hzero]
  let D := univ.filter fun j => 0 < g (A j)
  have hn : D.Nonempty := by
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [g,hf]
  let ratio := fun j => (φ (A j) - 1) / g (A j)
  obtain ⟨j,hj,hmin⟩ := D.exists_min_image ratio hn
  have hpos : 0 < g (A j) := (mem_filter.mp hj).2
  have hnew : j ∉ S := fun h => hpos.ne' (vanishes j h)
  have ht : 0 ≤ ratio j := div_nonneg (sub_nonneg.mpr (feasible j)) hpos.le
  refine ⟨insert j S,φ - ratio j • g,by rw [card_insert_of_notMem hnew]; exact Nat.lt_succ_self _,
    ?_,?_⟩
  · intro k
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases hk : 0 < g (A k)
    · have h : ratio j ≤ (φ (A k) - 1) / g (A k) :=
        hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      exact le_sub_comm.mpr ((le_div_iff₀ hk).mp h)
    · linarith only [feasible k,mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hk)]
  · intro k hk
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hk with rfl | hk
    · rw [show ratio k * g (A k) = φ (A k) - 1 from div_mul_cancel₀ _ hpos.ne',
        sub_sub_cancel]
    · rw [vanishes k hk,mul_zero,sub_zero,tight k hk]

/-- Maximize the number of simultaneous equalities. All constraint rows
then lie in the span of these tight rows. -/
theorem spanning (A : I → E) (x : E →ₗ[ℝ] ℝ) (feasible : ∀ i, 1 ≤ x (A i)) :
    ∃ (S : Finset I) (φ : E →ₗ[ℝ] ℝ), (∀ i, 1 ≤ φ (A i)) ∧
      (∀ i ∈ S, φ (A i) = 1) ∧ ∀ i, A i ∈ Submodule.span ℝ (A '' (S : Set I)) := by
  classical
  let C := (univ : Finset I).powerset.filter fun S =>
    ∃ φ : E →ₗ[ℝ] ℝ, (∀ i, 1 ≤ φ (A i)) ∧ ∀ i ∈ S, φ (A i) = 1
  have hn : C.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),x,feasible,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := C.exists_max_image Finset.card hn
  obtain ⟨φ,hφ,tight⟩ := (mem_filter.mp hS).2
  refine ⟨S,φ,hφ,tight,?_⟩
  intro i
  by_contra outside
  obtain ⟨T,ψ,hbig,hψ,htight⟩ := extend A S φ hφ tight outside
  exact hbig.not_ge (hmax T (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),ψ,hψ,htight⟩))

variable {V : Type} [Fintype V]
omit [Fintype I] in
theorem select (R : I → V → ℝ) (S : Finset I)
    (span : Submodule.span ℝ (R '' (S : Set I)) = ⊤) :
    ∃ f : V → I, (∀ j, f j ∈ S) ∧ LinearIndependent ℝ (R ∘ f) := by
  classical
  obtain ⟨b,hb,_,li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (R '' (S : Set I))
  let e := Fintype.equivFinOfCardEq (show Fintype.card V =
      finrank ℝ (Submodule.span ℝ (R '' (S : Set I))) by rw [span,finrank_top,finrank_pi])
  have chooseRow (j : V) : ∃ i ∈ S, R i = b (e j) := hb (e j)
  choose f hf eq using chooseRow
  refine ⟨f,hf,?_⟩
  rw [show R ∘ f = b ∘ e from funext eq]
  exact li.comp _ e.injective

end VertexRows
end XYSort
end

-- Solutions.CofactorBound
section
namespace XYSort
open Matrix Finset
/-- D bounds the ratio of any absolute minor to any nonzero absolute
minor. Injective index maps allow arbitrary orderings of rows and columns. -/
def MinorBound {m q : ℕ} (F : Fin m → Fin q → ℝ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
    (g : Fin t → Fin m) (b : Fin t → Fin q),
    Function.Injective f → Function.Injective c →
    Function.Injective g → Function.Injective b →
    (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 →
    |(Matrix.of (fun i j => F (f i) (c j))).det| ≤
      D * |(Matrix.of (fun i j => F (g i) (b j))).det|

theorem MinorBound.entry {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
    (h : MinorBound F D) (i : Fin m) (j : Fin q) : |F i j| ≤ D := by
  have ht := h.2 1 0 (fun _ => i) (fun _ => j) (fun _ => i) (fun _ => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (by rw [det_isEmpty]; exact one_ne_zero)
  simpa only [det_fin_one,of_apply,det_isEmpty,abs_one,mul_one] using ht

/-- If an invertible minor has unit right hand side, each coordinate of
its solution is a sum of signed cofactors divided by that minor. -/
theorem cofactor_bound {m q r : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
    (bound : MinorBound F D) (f : Fin r → Fin m) (c : Fin r → Fin q)
    (hf : Function.Injective f) (hc : Function.Injective c)
    (det : (Matrix.of (fun i j => F (f i) (c j))).det ≠ 0)
    (u : Fin r → ℝ) (hu : ∀ i, ∑ j, F (f i) (c j) * u j = 1) :
    ∀ j, |u j| ≤ (r:ℝ)*D := by
  cases r with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    intro j
    let A := Matrix.of fun i k => F (f i) (c k)
    have ha : A *ᵥ u = (fun _ => 1) := funext hu
    have hco (i : Fin (n+1)) : |A.adjugate j i| ≤ D * |A.det| := by
      rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_neg_one_pow,one_mul]
      exact bound.2 n (n+1) (f ∘ i.succAbove) (c ∘ j.succAbove) f c
        (hf.comp Fin.succAbove_right_injective) (hc.comp Fin.succAbove_right_injective)
        hf hc det
    have he : A.det * u j = ∑ i, A.adjugate j i := by
      have eq : A.adjugate *ᵥ (fun _ => 1) = A.det • u := by
        rw [← ha,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
      simpa only [mulVec,dotProduct,mul_one,Pi.smul_apply,smul_eq_mul] using congrFun eq.symm j
    apply le_of_mul_le_mul_left _ (abs_pos.mpr (show A.det ≠ 0 from det))
    rw [← abs_mul,he]
    calc
      _ ≤ ∑ i, |A.adjugate j i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n+1), D * |A.det| := sum_le_sum (fun i _ => hco i)
      _ = |A.det| * ((↑(n+1) : ℝ)*D) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring

end XYSort
end

-- Solutions.MinorRatio
section
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)
theorem minMinor_mem : minMinor F ∈ minorValues F := min'_mem _ _

theorem minMinor_pos : 0 < minMinor F := ((mem_minorValues F _).mp (minMinor_mem F)).1

theorem minMinor_le_one : minMinor F ≤ 1 := min'_le _ _ (empty_minor F)

theorem one_le_maxMinor : 1 ≤ maxMinor F := le_max' _ _ (empty_minor F)

theorem one_le_minorRatio : 1 ≤ minorRatio F := by
  rw [minorRatio,le_div_iff₀ (minMinor_pos F),one_mul]
  exact (minMinor_le_one F).trans (one_le_maxMinor F)

theorem minorRatio_pos : 0 < minorRatio F := zero_lt_one.trans_le (one_le_minorRatio F)

/-- D(F) controls every minor ratio, with a zero numerator allowed. -/
theorem minorRatio_bound : MinorBound F (minorRatio F) := by
  refine ⟨one_le_minorRatio F,?_⟩
  intro r t f c g b hf hc hg hb ne
  let x := |(Matrix.of (fun i j => F (f i) (c j))).det|
  let y := |(Matrix.of (fun i j => F (g i) (b j))).det|
  have my : y ∈ minorValues F :=
    (mem_minorValues F _).mpr ⟨abs_pos.mpr ne,t,g,b,hg,hb,rfl⟩
  have low : minMinor F ≤ y := min'_le _ _ my
  have high : x ≤ maxMinor F := by
    rcases (abs_nonneg (Matrix.of (fun i j => F (f i) (c j))).det).eq_or_lt with h|h
    · exact (show x = 0 from h.symm).le.trans (zero_le_one.trans (one_le_maxMinor F))
    · exact le_max' _ _ ((mem_minorValues F x).mpr ⟨h,r,f,c,hf,hc,rfl⟩)
  calc
    x ≤ maxMinor F := high
    _ = minorRatio F * minMinor F := (div_mul_cancel₀ _ (minMinor_pos F).ne').symm
    _ ≤ minorRatio F * y := mul_le_mul_of_nonneg_left low (minorRatio_pos F).le

end
end XYSort
end

-- Solutions.IndependentColumns
section
namespace XYSort
open Module
/-- Restrict the system to a basis of columns. The feasible row values
are unchanged, and the restricted rows span all remaining coordinates. -/
theorem independent_columns {m q : ℕ} (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ)
    (hv : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ (r : ℕ) (c : Fin r → Fin q), r ≤ q ∧ Function.Injective c ∧
      (∃ u : Fin r → ℝ, ∀ i, 1 ≤ ∑ j, F i (c j) * u j) ∧
      Submodule.span ℝ (Set.range (fun i j => F i (c j))) = ⊤ := by
  classical
  let A := Matrix.of F
  let r := finrank ℝ (Submodule.span ℝ (Set.range A.col))
  obtain ⟨b,mem,span,li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
  choose c hc using mem
  let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j => F i (c j)
  have col : B.col = b := funext hc
  have same : Submodule.span ℝ (Set.range B.col) =
      Submodule.span ℝ (Set.range A.col) := by rw [col,span]
  refine ⟨r,c,?_,?_,?_,?_⟩
  · exact A.rank_eq_finrank_span_cols.symm.le.trans A.rank_le_width
  · intro i j h
    exact li.injective ((hc i).symm.trans ((congrArg A.col h).trans (hc j)))
  · have inRange : A.mulVecLin v ∈ LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin,same,← Matrix.range_mulVecLin]
      exact ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := inRange
    exact ⟨u, fun i => (hv i).trans_eq (congrFun hu.symm i)⟩
  · change Submodule.span ℝ (Set.range B.row) = ⊤
    apply Submodule.eq_top_of_finrank_eq
    rw [← B.rank_eq_finrank_span_row, B.rank_eq_finrank_span_cols, same, finrank_pi,
      Fintype.card_fin]

end XYSort
end

-- Solutions.TightRows
section
namespace XYSort
open Finset Matrix
/-- Full column rank suffices for the tight-row argument on p.12.
No coordinate sign constraints are needed. -/
theorem tight_rows {m q : ℕ} (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ)
    (feas : ∀ i, 1 ≤ ∑ j, F i j * v j)
    (full : Submodule.span ℝ (Set.range F) = ⊤) :
    ∃ (u : Fin q → ℝ) (f : Fin q → Fin m), Function.Injective f ∧
      (∀ i, 1 ≤ ∑ j, F i j * u j) ∧ (∀ i, ∑ j, F (f i) j * u j = 1) ∧
      (Matrix.of (fun i j => F (f i) j)).det ≠ 0 := by
  let X : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, v j • (LinearMap.proj j : (Fin q → ℝ) →ₗ[ℝ] ℝ)
  have hX (i : Fin m) : 1 ≤ X (F i) := by
    simpa only [X,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply,mul_comm] using feas i
  obtain ⟨S,φ,hφ,tight,all⟩ := VertexRows.spanning F X hX
  have span : Submodule.span ℝ (F '' (S : Set (Fin m))) = ⊤ := by
    apply top_unique
    rw [← full]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact all i)
  obtain ⟨f,hf,li⟩ := VertexRows.select F S span
  have inj : Function.Injective f := fun _ _ h => li.injective (congrArg F h)
  let b := Pi.basisFun ℝ (Fin q)
  let u := fun j => φ (b j)
  have eval (i : Fin m) : ∑ j, F i j * u j = φ (F i) := by
    have h := congrArg φ (b.sum_repr (F i))
    simpa only [b,u,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] using h
  have unit : IsUnit (Matrix.of (fun i j => F (f i) j)) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp li
  refine ⟨u,f,inj,?_,?_,(Matrix.isUnit_iff_isUnit_det _ |>.mp unit).ne_zero⟩
  · intro i; rw [eval]; exact hφ i
  · intro i; rw [eval]; exact tight _ (hf i)

/-- Reinsert the columns omitted by the rank reduction, with coefficient zero. -/
theorem pad_columns {m q r : ℕ} (F : Fin m → Fin q → ℝ)
    (c : Fin r → Fin q) (hc : Function.Injective c)
    (u : Fin r → ℝ) {R : ℝ} (hr : 0 ≤ R) (hu : ∀ j, |u j| ≤ R) :
    ∃ z : Fin q → ℝ, (∀ j, |z j| ≤ R) ∧
      ∀ i, (∑ j, F i j * z j) = ∑ k, F i (c k) * u k := by
  let z := fun j => ∑ k, if j = c k then u k else 0
  refine ⟨z,?_,?_⟩
  · intro j
    by_cases h : ∃ k, j = c k
    · obtain ⟨k,rfl⟩ := h
      simpa [z,hc.eq_iff] using hu k
    · push Not at h
      simpa [z,h] using hr
  · intro i
    simp only [z,mul_sum]
    rw [sum_comm]
    simp [mul_ite]

end XYSort
end

-- Solutions.ProjectionError
section
namespace XYSort.ProjectionError
open Ring
variable {R : Type*} [NormedRing R]
private theorem times {A B : R} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem sandwich {D X : R} {s x : ℝ} (hd : ‖D‖ ≤ s) (hx : ‖X‖ ≤ x) :
    ‖D*X*D‖ ≤ s^2*x := by
  exact (times (times hd hx) hd).trans_eq (by ring)

/-- If the outer factors change by at most ε, bound the change of the sandwich. -/
private theorem outer {P Q X : R} {ε x : ℝ}
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 2) (he : ‖Q-P‖ ≤ ε) (hx : ‖X‖ ≤ x) :
    ‖Q*X*Q - P*X*P‖ ≤ 3*x*ε := by
  rw [show Q*X*Q - P*X*P = (Q-P)*X*Q + P*X*(Q-P) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (times (times he hx) hq)
    (times (times hp hx) he)).trans_eq (by ring))

variable [HasSummableGeomSeries R]
/-- The inverse estimate follows already from the geometric-series criterion
and the resolvent identity. In particular, the perturbed inverse exists. -/
theorem inverse_error {A B : R} {s ε : ℝ} (hA : IsUnit A) (hi : ‖inverse A‖ ≤ s^2)
    (h : ‖B-A‖ ≤ 4*s^2*ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit B ∧ ‖inverse B‖ ≤ 2*s^2 ∧ ‖inverse B-inverse A‖ ≤ 8*s^6*ε := by
  let t := (A-B)*inverse A
  have ht : ‖t‖ ≤ 4*s^4*ε := by
    have h' : ‖A-B‖ ≤ 4*s^2*ε := (norm_sub_rev A B).le.trans h
    exact (times h' hi).trans_eq (by ring)
  have ht' : ‖t‖ ≤ 1/2 := by linarith
  have hB : IsUnit B := by
    have eq : (1-t)*A = B := by
      rw [show t = (A-B)*inverse A from rfl,sub_mul,one_mul,mul_assoc,
        inverse_mul_cancel _ hA,mul_one,sub_sub_cancel]
    exact eq ▸ (isUnit_one_sub_of_norm_lt_one (show ‖t‖ < 1 by linarith)).mul hA
  have eq : inverse B - inverse A = inverse B * t := by
    dsimp only [t]
    rw [← mul_assoc,mul_sub,inverse_mul_cancel _ hB,sub_mul,mul_assoc,
      mul_inverse_cancel _ hA,mul_one,one_mul]
  have bound : ‖inverse B‖ ≤ 2*s^2 := by
    have ht'' := norm_le_norm_sub_add (inverse B) (inverse A)
    rw [eq] at ht''
    linarith only [ht'',times (le_refl ‖inverse B‖) ht',hi]
  refine ⟨hB,bound,?_⟩
  rw [eq]
  exact (times bound ht).trans_eq (by ring)

def A (P D : R) := 1 - P + P * D^2 * P

def form (P D B : R) := D * P * B * P * D

noncomputable def step (P D : R) := form P D (inverse (A P D))

/-- Equation for the loss in updating a projection, p. 20. -/
theorem step_error {P Q D : R} {s ε : ℝ}
    (hs : 1 ≤ s) (hd : ‖D‖ ≤ s) (hp : ‖P‖ ≤ 1)
    (ha : IsUnit (A P D)) (hi : ‖inverse (A P D)‖ ≤ s^2)
    (he : ‖Q-P‖ ≤ ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit (A Q D) ∧ ‖inverse (A Q D)‖ ≤ 2*s^2 ∧
      ‖step Q D - step P D‖ ≤ 16*s^8*ε := by
  have he0 : 0 ≤ ε := (norm_nonneg _).trans he
  have h2 : 1 ≤ s^2 := one_le_pow₀ hs
  have he1 : ε ≤ 1 := by
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs
    nlinarith only [small, mul_le_mul_of_nonneg_right h4 he0, he0]
  have hq : ‖Q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add Q P,hp,he,he1]
  have hD2 : ‖D^2‖ ≤ s^2 := by simpa only [pow_two] using times hd hd
  have diff : ‖A Q D - A P D‖ ≤ 4*s^2*ε := by
    rw [show A Q D - A P D = (Q*D^2*Q - P*D^2*P) - (Q-P) by unfold A; abel]
    refine (norm_sub_le_of_le (outer hp hq he hD2) he).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h2 he0]
  obtain ⟨unit,upper,ie⟩ := inverse_error ha hi diff small
  refine ⟨unit,upper,?_⟩
  let X := inverse (A Q D)
  let Y := inverse (A P D)
  have mid : ‖Q*X*Q - P*Y*P‖ ≤ 16*s^6*ε := by
    rw [show Q*X*Q - P*Y*P = Q*X*Q - P*X*P + P*(X-Y)*P by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (outer hp hq he upper) (sandwich hp ie)).trans ?_)
    have hh : s^2 ≤ s^6 := pow_le_pow_right₀ hs (by decide)
    linarith only [mul_le_mul_of_nonneg_right hh he0, mul_nonneg (show 0 ≤ s^6 by positivity) he0]
  change ‖form Q D X - form P D Y‖ ≤ _
  rw [show form Q D X - form P D Y = D*(Q*X*Q - P*Y*P)*D by unfold form; noncomm_ring]
  exact (sandwich hd mid).trans_eq (by ring)

end XYSort.ProjectionError
namespace XYSort.ProjectionError
variable {R : Type*} [NormedRing R]
theorem form_error {Q D U V : R} {s δ : ℝ}
    (hd : ‖D‖ ≤ s) (hq : ‖Q‖ ≤ 2) (h : ‖U - V‖ ≤ δ) :
    ‖form Q D U - form Q D V‖ ≤ 4*s^2*δ := by
  rw [show form Q D U - form Q D V = D*(Q*(U-V)*Q)*D by unfold form; noncomm_ring]
  exact (sandwich hd (sandwich hq h)).trans_eq (by ring)

end XYSort.ProjectionError
end

-- Solutions.ProjectionFormula
section
namespace XYSort.Projection
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def update (P D : Matrix ι ι ℝ) := D * P * (aux P D)⁻¹ * P * D

variable {P D : Matrix ι ι ℝ}
theorem aux_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (aux P D)ᵀ = aux P D := by
  simp only [aux,transpose_add,transpose_sub,transpose_one,transpose_mul,transpose_pow,hP,hD,
    Matrix.mul_assoc]

theorem update_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (update P D)ᵀ = update P D := by
  simp only [update,transpose_mul,transpose_nonsing_inv,aux_symm hP hD,hP,hD,Matrix.mul_assoc]

/-- On the original subspace A acts by the compressed square D². -/
theorem aux_mul (D : Matrix ι ι ℝ) (hPP : P*P = P) : aux P D * P = P * D^2 * P := by
  rw [aux,add_mul,sub_mul,Matrix.one_mul,hPP,sub_self,zero_add,Matrix.mul_assoc,hPP]

/-- Q fixes the rescaled column space. -/
theorem update_mul (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * (D*P) = D*P := by
  have e : P * (D * (D * P)) = aux P D * P := by
    rw [aux_mul D hPP,pow_two]
    simp only [Matrix.mul_assoc]
  simp only [update,Matrix.mul_assoc]
  rw [e,nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hA),hPP]

theorem update_fixes (hPP : P*P = P) (hA : IsUnit (aux P D))
    {x : ι → ℝ} (hx : P *ᵥ x = x) :
    update P D *ᵥ D *ᵥ x = D *ᵥ x := by
  have he : (D*P) *ᵥ x = D *ᵥ x := by rw [← mulVec_mulVec,hx]
  rw [← he,mulVec_mulVec,update_mul hPP hA]

theorem update_idem (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * update P D = update P D := by
  conv_lhs => arg 2; unfold update
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,update_mul hPP hA]
  rfl

/-- Equality of the image with DE, where E is the original image. -/
theorem update_range (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    Set.range (update P D).mulVec = D.mulVec '' Set.range P.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    let y := (aux P D)⁻¹ *ᵥ P *ᵥ D *ᵥ b
    refine ⟨P *ᵥ y, ⟨y,rfl⟩,?_⟩
    simp only [y,update,mulVec_mulVec,Matrix.mul_assoc]
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨D *ᵥ P *ᵥ x,update_fixes hPP hA (by rw [mulVec_mulVec,hPP])⟩

end XYSort.Projection
end

-- Solutions.ProjectionNorm
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
theorem norm_projection_le (hP : Pᵀ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hPP] at eq
  nlinarith [sq_nonneg (‖P‖ - 1)]

theorem norm_diagonal_le (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (upper : ∀ i, d i ≤ s) : ‖diagonal d‖ ≤ s := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_pos.mpr sp).le.trans (lower i))]
  exact upper i

private theorem apply_norm_le (h : ‖D‖ ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖L₂ D x‖ ≤ s * ‖x‖ := by
  refine ((L₂ D).le_opNorm x).trans ?_
  rw [l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg x)

theorem diagonal_lower (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ s * ‖L₂ (diagonal d) x‖ := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  have dp (i) : 0 < d i := (one_div_pos.mpr sp).trans_le (lower i)
  let E := diagonal (fun i => 1 / d i)
  have hE : ‖E‖ ≤ s := by
    dsimp only [E]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dp i))]
    exact (one_div_le sp (dp i)).mp (lower i)
  have hED : E * diagonal d = 1 := by
    simp [E,diagonal_mul_diagonal,(dp _).ne']
  have h := apply_norm_le hE (L₂ (diagonal d) x)
  rwa [← mul_apply_eq_comp, ← map_mul, hED, map_one,
       one_apply_eq_self] at h

private theorem move_factor (hP : Pᵀ = P) (x y : EuclideanSpace ℝ ι) :
    ⟪x, L₂ P y⟫ = ⟪L₂ P x, y⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_right (L₂ P) x y
  rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hP] at h

theorem aux_inner (hP : Pᵀ = P) (hPP : P * P = P) (hD : Dᵀ = D)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux P D) x⟫ =
      ‖x‖ ^ 2 - ‖L₂ P x‖ ^ 2 +
        ‖L₂ D (L₂ P x)‖ ^ 2 := by
  have h : ⟪x, L₂ P x⟫ = ‖L₂ P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← move_factor hP, ← mul_apply_eq_comp,
      ← map_mul, hPP]
  simp only [aux, sq, map_add, map_sub, map_one, map_mul, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_add_right, inner_sub_right]
  rw [h,move_factor hP,move_factor hD,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sq, sq, sq]

private theorem scalar_lower {a b c : ℝ} (hs : 1 ≤ s)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : b ≤ s * c) :
    a ^ 2 ≤ s ^ 2 * (a ^ 2 - b ^ 2 + c ^ 2) := by
  have h₁ := (sq_le_sq₀ hb (hb.trans ha)).mpr ha
  have h₂ := (sq_le_sq₀ hb (hb.trans hc)).mpr hc
  have h₃ := (sq_le_sq₀ zero_le_one (zero_le_one.trans hs)).mpr hs
  rw [mul_pow] at h₂
  rw [one_pow] at h₃
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₁)]

theorem aux_lower (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have hPx := apply_norm_le (norm_projection_le hP hPP) x
  rw [one_mul] at hPx
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
    _ ≤ s ^ 2 * ⟪x, L₂ (aux P (diagonal d)) x⟫ := by
      rw [aux_inner hP hPP (show (diagonal d)ᵀ = diagonal d by simp)]
      exact scalar_lower hs (norm_nonneg _) hPx (diagonal_lower hs lower _)
    _ ≤ s ^ 2 * (‖x‖ * ‖L₂ (aux P (diagonal d)) x‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg s)
    _ = ‖x‖ * (s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖) := mul_left_comm _ _ _

private theorem inverse_bound (h : ∀ x, ‖x‖ ≤ s ^ 2 * ‖L₂ D x‖) :
    IsUnit D ∧ ‖D⁻¹‖ ≤ s ^ 2 := by
  have hu : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hxy := h (WithLp.toLp 2 (x - y))
    rw [toEuclideanCLM_toLp, mulVec_sub, he, sub_self, WithLp.toLp_zero, norm_zero,
      mul_zero] at hxy
    exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp hxy))
  refine ⟨hu, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s)
  intro x
  have hx := h (L₂ D⁻¹ x)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hu),
    map_one, one_apply_eq_self] at hx

/-- The auxiliary matrix is invertible, with inverse norm at most the square
of the reciprocal lower bound on diagonal entries. -/
theorem aux_bounds (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) :
    IsUnit (aux P (diagonal d)) ∧ ‖(aux P (diagonal d))⁻¹‖ ≤ s ^ 2 :=
  inverse_bound (aux_lower hP hPP hs lower)

end XYSort.Projection
end

-- Solutions.ProjectionRound
section
namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator
theorem roundDyadic_error (b : ℕ) (x : ℝ) :
    |roundDyadic b x - x| ≤ 1 / (2:ℝ)^b := by
  unfold roundDyadic
  have h : (0:ℝ) < 2^b := by positivity
  rw [abs_sub_comm,sub_div' h.ne',abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) h.le

variable {ι κ : Type}
theorem roundMatrix_symm (b : ℕ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (roundMatrix b A).IsSymm :=
  hA.map _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Cauchy-Schwarz applied to each row converts a uniform entry bound
into an operator norm bound, also for a rectangular block. -/
theorem opNorm_le_of_entries (A : Matrix ι κ ℝ) {k : ℕ} {δ : ℝ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k)
    (hδ : 0 ≤ δ) (hentry : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ k * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ k * δ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hrow' : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hrow
  have hcol' : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcol
  have row (i : ι) : ∑ j, (A i j)^2 ≤ k * δ^2 := by
    calc
      _ ≤ ∑ _j : κ, δ^2 := by
        apply sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((hentry i j).trans (le_abs_self _))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcol' (sq_nonneg _)
  have normx : (∑ j, (x.ofLp j)^2) = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : ι, k * δ^2 * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      simp only [Real.norm_eq_abs,sq_abs]
      exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans
        (mul_le_mul (row i) normx.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ ≤ k * (k * δ^2 * ‖x‖^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = _ := by ring

theorem roundMatrix_error (b : ℕ) (A : Matrix ι κ ℝ) {k : ℕ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k) :
    ‖roundMatrix b A - A‖ ≤ (k:ℝ) / 2^b := by
  rw [div_eq_mul_one_div]
  exact opNorm_le_of_entries _ hrow hcol (by positivity)
    (fun i j => roundDyadic_error b (A i j))

variable [DecidableEq ι]
/-- Appendix A.3. Rounding a symmetric matrix of order at most 2m with
the specified number of fractional bits uses at most one fourth of the
error budget for a bits of accuracy. -/
theorem round_projection (a m : ℕ) (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (hk : Fintype.card ι ≤ 2*m) :
    (roundMatrix (a + Nat.clog 2 (2*m) + 2) A).IsSymm ∧
    ‖roundMatrix (a + Nat.clog 2 (2*m) + 2) A - A‖ ≤ 1 / (2:ℝ)^a / 4 := by
  refine ⟨roundMatrix_symm _ hA,(roundMatrix_error _ _ hk hk).trans ?_⟩
  have bound : ((2*m : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  refine (div_le_div_of_nonneg_right bound (by positivity)).trans ?_
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

end XYSort.Projection
end

-- Solutions.ProjectionPrecision
section
namespace XYSort.Projection
noncomputable def tol (a : ℕ) : ℝ := 1 / (2:ℝ)^a

theorem tol_pos (a : ℕ) : 0 < tol a := by unfold tol; positivity

theorem tol_anti : Antitone tol := by
  intro a b h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem split_budget (a₀ b h : ℕ) (hb : 0 < b) (hh : h ≤ 2*b) :
    bits a₀ (2*b) - bits a₀ b = 32*(2*b) ∧ bits a₀ b + 8*h + 6 ≤ bits a₀ (2*b) := by
  unfold bits
  omega

theorem final_budget {B T : ℕ} (a₀ : ℕ) (ht : 0 < T) (hB : B ≤ T) :
    a₀ + 10*B + 8*T + 6 ≤ bits a₀ T := by unfold bits; omega

/-- Entrywise rounding of a matrix of order at most 2m. -/
theorem entry_budget (m a : ℕ) :
    2*(m:ℝ) * tol (entryBits m a) ≤ tol a / 4 := by
  have h : 2*(m:ℝ) ≤ (2:ℝ)^Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  apply (mul_le_mul_of_nonneg_right h (tol_pos _).le).trans
  unfold tol entryBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

/-- Re-rounding a saved projection for the first half includes both the
original approximation error and the new rounding error. -/
theorem first_budget {a₀ b m : ℕ} (hb : 0 < b) :
    2*(m:ℝ)*tol (entryBits m (bits a₀ b)) + tol (bits a₀ (2*b)) ≤ tol (bits a₀ b) := by
  have small := tol_anti (show bits a₀ b + 1 ≤ bits a₀ (2*b) by unfold bits; omega)
  have eq : tol (bits a₀ b + 1) = tol (bits a₀ b) / 2 := by
    unfold tol
    rw [pow_succ,div_mul_eq_div_div]
  linarith only [entry_budget m (bits a₀ b),small,eq,tol_pos (bits a₀ b)]

theorem admissible {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    ε ≤ 1/(8*((2:ℝ)^h)^4) := by
  have small := he.trans (tol_anti (show 3+h*4 ≤ a+8*h+6 by omega))
  rwa [tol,pow_add,pow_mul,show (2:ℝ)^3 = 8 by norm_num] at small

theorem old_error {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε ≤ tol a / 4 := by
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 8 h,pow_mul]
  exact le_of_eq (by field_simp; ring)

theorem inverse_error (a h : ℕ) :
    4*((2:ℝ)^h)^2 * tol (inverseBits a h) = tol a / 4 := by
  unfold tol inverseBits
  rw [pow_add,pow_add,Nat.mul_comm 2 h,pow_mul]
  field_simp
  ring

/-- The three contributions in A.3 fit even with a quarter of the target
tolerance unused. -/
theorem midpoint_budget {m a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε + 4*((2:ℝ)^h)^2 * tol (inverseBits a h) +
      2*(m:ℝ)*tol (entryBits m a) ≤ tol a := by
  linarith only [old_error he,inverse_error a h,entry_budget m a,tol_pos a]

end XYSort.Projection
end

-- Solutions.ProjectionCost
section
namespace XYSort.Projection
open Finset
theorem padded_bounds {T : ℕ} (ht : 0 < T) : T ≤ padded T ∧ padded T ≤ 2*T := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : 1 < T
  · have hp : 0 < Nat.clog 2 T := Nat.clog_pos (by decide) h
    have small := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    unfold padded
    conv_lhs => arg 2; rw [← Nat.succ_pred_eq_of_pos hp]
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ small.le
  · have eq : Nat.clog 2 T ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [padded,Nat.eq_zero_of_le_zero eq,pow_zero]
    omega

end XYSort.Projection
end

-- Solutions.ProjectionSchedule
section
namespace XYSort.Projection
variable {m : ℕ} {P S : Type}
def Bounded (h : ℕ) (D : Vec m) : Prop :=
  ∀ i, 1 / (2:ℝ)^h ≤ D i ∧ D i ≤ (2:ℝ)^h

def Positive (w : Vec m) : Prop := ∀ i, 0 < w i

theorem Bounded.positive {h : ℕ} {D : Vec m} (hD : Bounded h D) : Positive D :=
  fun i => lt_of_lt_of_le (by positivity) (hD i).1

theorem Positive.mul {w v : Vec m} (hw : Positive w) (hv : Positive v) :
    Positive (w*v) := fun i => mul_pos (hw i) (hv i)

theorem Bounded.mul {a b : ℕ} {D E : Vec m} (hd : Bounded a D) (he : Bounded b E) :
    Bounded (a+b) (D*E) := by
  intro i
  rw [Pi.mul_apply,pow_add,← one_div_mul_one_div]
  exact ⟨mul_le_mul (hd i).1 (he i).1 (by positivity) (hd.positive i).le,
    mul_le_mul (hd i).2 (he i).2 (he.positive i).le (by positivity)⟩

/-- Numerical obligations of A.3. In an application P can be the type of
symmetric matrices, exact the orthogonal projection for weights w, and err
the operator norm of a difference. No uniqueness of rounded decisions is
required across approximations of the same exact projection. -/
structure Model (K : Engine m P S) (a₀ : ℕ) where
  exactAt : Vec m → P
  err : P → P → ℝ
  triangle : ∀ p q r, err p r ≤ err p q + err q r
  truncate_error : ∀ p a, err (K.truncate a p) p ≤ 2*(m:ℝ)*tol a
  advance_error : ∀ w p h D a, Positive w → Bounded h D → 0 < a →
    err p (exactAt w) ≤ 1/(8*((2:ℝ)^h)^4) →
    err (K.advance (inverseBits a h) (entryBits m a) p D) (exactAt (w*D)) ≤
      16*((2:ℝ)^h)^8 * err p (exactAt w) +
      4*((2:ℝ)^h)^2 * tol (inverseBits a h) + 2*(m:ℝ)*tol (entryBits m a)
  step_bound : ∀ s p w, Positive w → err p (exactAt w) ≤ tol a₀ →
    Bounded 1 (K.step s p).2

variable {K : Engine m P S} {a₀ : ℕ}
theorem Model.advance_ok (M : Model K a₀) {w : Vec m} {p : P} {h a : ℕ} {D : Vec m}
    (hw : Positive w) (hd : Bounded h D) (ha : 0 < a)
    (close : M.err p (M.exactAt w) ≤ tol (a+8*h+6)) :
    M.err (K.advance (inverseBits a h) (entryBits m a) p D) (M.exactAt (w*D)) ≤ tol a :=
  (M.advance_error w p h D a hw hd ha (admissible close)).trans (midpoint_budget close)

/-- One legal iteration with its actual multiplier and input approximation. -/
def Legal (M : Model K a₀) (u v : S × Vec m) : Prop :=
  Positive u.2 ∧ ∃ p : P, M.err p (M.exactAt u.2) ≤ tol a₀ ∧
    Bounded 1 (K.step u.1 p).2 ∧ v = ((K.step u.1 p).1,u.2*(K.step u.1 p).2)

def Trace (M : Model K a₀) (n : ℕ) (u v : S × Vec m) : Prop :=
  ∃ f : ℕ → S × Vec m, f 0 = u ∧ f n = v ∧ ∀ i < n, Legal M (f i) (f (i+1))

theorem Trace.join {M : Model K a₀} {a b : ℕ} {u v z : S × Vec m}
    (h : Trace M a u v) (g : Trace M b v z) : Trace M (a+b) u z := by
  obtain ⟨f,h0,ha,hf⟩ := h
  obtain ⟨r,g0,gb,hr⟩ := g
  let F := fun t => if t < a then f t else r (t-a)
  have left (i : ℕ) (hi : i ≤ a) : F i = f i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [F,g0,ha]
    · exact if_pos h
  have right (i : ℕ) (hi : a ≤ i) : F i = r (i-a) := if_neg hi.not_gt
  refine ⟨F,(left 0 (Nat.zero_le _)).trans h0,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,gb]
  intro i hi
  by_cases h : i < a
  · rw [left _ h.le,left _ h]
    exact hf i h
  · rw [right _ (by omega),right _ (by omega),show i+1-a = i-a+1 by omega]
    exact hr _ (by omega)

theorem execute_ok (M : Model K a₀) (depth : ℕ) (s : S) (p : P) (w : Vec m)
    (hw : Positive w) (close : M.err p (M.exactAt w) ≤ tol (bits a₀ (2^depth))) :
    let result := execute K a₀ depth s p
    Bounded (2^depth) result.2 ∧ Trace M (2^depth) (s,w) (result.1,w*result.2) := by
  induction depth generalizing s p w with
  | zero =>
    have h := close.trans (tol_anti (Nat.le_add_right _ _))
    have hd := M.step_bound s p w hw h
    rw [pow_zero,execute]
    refine ⟨hd,fun i => if i=0 then (s,w) else ((K.step s p).1,w*(K.step s p).2),
      rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨hw,p,h,hd,rfl⟩
  | succ d ih =>
    let b := 2^d
    let a := bits a₀ b
    have hb : 0 < b := Nat.two_pow_pos _
    have ha : 0 < a := by unfold a bits; omega
    rw [pow_succ'] at close
    let p₁ := K.truncate (entryBits m a) p
    have c₁ : M.err p₁ (M.exactAt w) ≤ tol a :=
      (M.triangle _ p _).trans ((add_le_add (M.truncate_error _ _) close).trans
        (first_budget hb))
    let first := execute K a₀ d s p₁
    obtain ⟨D₁,T₁⟩ := ih s p₁ w hw c₁
    let mid := K.advance (inverseBits a b) (entryBits m a) p first.2
    have c₂ : M.err mid (M.exactAt (w*first.2)) ≤ tol a :=
      M.advance_ok hw D₁ ha (close.trans (tol_anti (split_budget a₀ b b hb (by omega)).2))
    let last := execute K a₀ d first.1 mid
    obtain ⟨D₂,T₂⟩ := ih first.1 mid (w*first.2) (hw.mul D₁.positive) c₂
    rw [pow_succ',two_mul]
    change Bounded (b+b) (first.2*last.2) ∧
      Trace M (b+b) (s,w) (last.1,w*(first.2*last.2))
    rw [← mul_assoc]
    exact ⟨D₁.mul D₂,T₁.join T₂⟩

end XYSort.Projection
end

-- Solutions.ProjectionAdvance
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : (Matrix ι ι ℝ)} {d : ι → ℝ} {s : ℝ}
theorem stable_update (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    IsUnit (aux Q (diagonal d)) ∧ ‖(aux Q (diagonal d))⁻¹‖ ≤ 2*s^2 ∧
    ‖(XYSort.Projection.update Q (diagonal d) : (Matrix ι ι ℝ)) - (XYSort.Projection.update P (diagonal d) : (Matrix ι ι ℝ))‖ ≤ 16*s^8*‖Q-P‖ := by
  obtain ⟨unit,inv⟩ := aux_bounds hP hPP hs lower
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have small : 8*s^4 * ‖Q-P‖ ≤ 1 := by
    have hs' : 0 < s := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*s^4)).mp he
  simp only [nonsing_inv_eq_ringInverse] at inv
  simp only [update,nonsing_inv_eq_ringInverse]
  exact ProjectionError.step_error hs hd hp unit inv le_rfl small

theorem advance_error {m i b : ℕ} (hk : Fintype.card ι ≤ 2*m)
    (inv : ℕ → (Matrix ι ι ℝ) → (Matrix ι ι ℝ))
    (acc : let X := aux Q (diagonal d); IsUnit X → ‖inv i X - X⁻¹‖ ≤ tol i)
    (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ j, 1 / s ≤ d j) (upper : ∀ j, d j ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    ‖advanceMatrix inv i b Q (diagonal d) - XYSort.Projection.update P (diagonal d)‖ ≤
      16*s^8 * ‖Q-P‖ + 4*s^2*tol i + 2*(m:ℝ)*tol b := by
  obtain ⟨unit,_,old⟩ := stable_update hP hPP hs lower upper he
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have hq : ‖Q‖ ≤ 2 := by
    have he1 : ‖Q-P‖ ≤ 1 := he.trans (div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs]))
    linarith only [norm_le_norm_sub_add Q P, hp, he1]
  let D := diagonal d
  let X := D * Q * inv i (aux Q D) * Q * D
  have approx : ‖X - XYSort.Projection.update Q D‖ ≤ 4*s^2*tol i :=
    ProjectionError.form_error hd hq (acc unit)
  have rnd : ‖roundMatrix b X - X‖ ≤ 2*(m:ℝ)*tol b := by
    simpa [tol,div_eq_mul_inv] using roundMatrix_error b X hk hk
  change ‖roundMatrix b X - XYSort.Projection.update P D‖ ≤ _
  have tr (Z Y W : (Matrix ι ι ℝ)) : ‖Z - W‖ ≤ ‖Z - Y‖ + ‖Y - W‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (Z-Y) (Y-W)
  linarith only [tr (roundMatrix b X) X (XYSort.Projection.update P D), tr X (XYSort.Projection.update Q D) (XYSort.Projection.update P D),
    rnd, approx, show ‖XYSort.Projection.update Q D - XYSort.Projection.update P D‖ ≤ 16*s^8*‖Q-P‖ from old]

end
end XYSort.Projection
end

-- Solutions.AuxPositive
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P W D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem quadratic_aux (hW : Wᵀ = W) (hD : Dᵀ = D) (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux W D) x⟫ = ‖x‖^2 - ⟪x, L₂ W x⟫ + ‖L₂ D (L₂ W x)‖^2 := by
  have move {A : Matrix ι ι ℝ} (ha : Aᵀ = A) (u v : EuclideanSpace ℝ ι) :
      ⟪u, L₂ A v⟫ = ⟪L₂ A u, v⟫ := by
    have h := ContinuousLinearMap.adjoint_inner_right (L₂ A) u v
    rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ha] at h
  simp only [aux, map_add, map_sub, map_one, map_mul, pow_two, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_add_right, inner_sub_right]
  rw [move hW x (L₂ D (L₂ D (L₂ W x))),move hD,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,pow_two,pow_two]

private theorem scalar_aux {a b c : ℝ} (hs : 1 ≤ s) (ha : 0 < a)
    (hb : b ≤ (1 + 1/(8*s^4))*a) (hc : b ≤ s*c) :
    0 < a^2 - a*b + c^2 := by
  rcases lt_or_ge b a with h|h
  · nlinarith only [mul_lt_mul_of_pos_left h ha,sq_nonneg c]
  have sp : 0 < s := by linarith only [hs]
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
  have h' := (sq_le_sq₀ ha.le (ha.le.trans (h.trans hc))).mpr (h.trans hc)
  rw [mul_pow] at h'
  have hδ : 1/(8*s^4) ≤ 1/(2*s^2) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hh : s^2 ≤ s^4 := pow_le_pow_right₀ hs (by decide)
      linarith only [hh,hs2])
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right hδ 1) ha.le)
  have hba := hb'
  field_simp at hba
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  linarith only [mul_le_mul_of_nonneg_left hba ha.le,h',sq_pos_of_pos ha]

/-- Even when W is no longer idempotent, symmetry and a sufficiently
small excess norm ensure that the auxiliary matrix is positive definite. -/
theorem aux_positive_of_norm (hs : 1 ≤ s) (lower : ∀ i, 1/s ≤ d i)
    (hW : Wᵀ = W) (hw : ‖W‖ ≤ 1 + 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef := by
  have hd : (diagonal d)ᵀ = diagonal d := by simp
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (aux_symm hW hd)) ?_
  intro v hv
  let x := WithLp.toLp 2 v
  have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
  have h := (L₂ W).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hq : 0 < ⟪x,L₂ (aux W (diagonal d)) x⟫ := by
    rw [quadratic_aux hW hd]
    linarith only [real_inner_le_norm x (L₂ W x),
      scalar_aux hs (norm_pos_iff.mpr hx) h' (diagonal_lower hs lower (L₂ W x))]
  rw [inner_toEuclideanCLM] at hq
  simpa only [star_trivial] using hq

/-- The three hypotheses needed to apply the Schur-complement routine
to an update of the approximate projection. -/
theorem aux_positive (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (hW : Wᵀ = W) (he : ‖W - P‖ ≤ 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef ∧ ‖aux W (diagonal d)‖ ≤ 8*s^2 ∧
      ‖(aux W (diagonal d))⁻¹‖ ≤ 2*s^2 := by
  have hw : ‖W‖ ≤ 1 + 1/(8*s^4) := by
    linarith only [norm_le_norm_sub_add W P,norm_projection_le hP hPP,he]
  refine ⟨aux_positive_of_norm hs lower hW hw, ?_, (stable_update hP hPP hs lower upper he).2.1⟩
  have hw2 : ‖W‖ ≤ 2 := by
    have ha : 1/(8*s^4) ≤ 1 := div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs])
    linarith only [hw,ha]
  have ho : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := norm_projection_le transpose_one (Matrix.one_mul _)
  have hd := norm_diagonal_le hs lower upper
  have times {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
      ‖A*B‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  rw [aux,pow_two]
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le_of_le ho hw2)
    (times (times hw2 (times hd hd)) hw2)).trans (by
      linarith only [show 1 ≤ s^2 from one_le_pow₀ hs]))

end XYSort.Projection
end

-- Solutions.NormalSolve
section
namespace XYSort.NormalSolve
open Matrix Finset
noncomputable section
section Generic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (M : Matrix I J ℝ)
def solve (b : I → ℝ) : J → ℝ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ b)

def projector : Matrix I I ℝ := M * (Mᵀ * M)⁻¹ * Mᵀ

omit [DecidableEq J] in
theorem gram_pos (hi : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self M hi

theorem gram_unit (hi : Function.Injective M.mulVec) : IsUnit (Mᵀ * M).det :=
  (isUnit_iff_isUnit_det _).mp (gram_pos M hi).isUnit

theorem solve_eq (hi : Function.Injective M.mulVec) (b : I → ℝ) :
    (Mᵀ * M) *ᵥ solve M b = Mᵀ *ᵥ b := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (gram_unit M hi),one_mulVec]

theorem projector_apply (b : I → ℝ) : projector M *ᵥ b = M *ᵥ solve M b := by
  rw [projector,solve,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem projector_symm : (projector M)ᵀ = projector M := by
  rw [projector,transpose_mul,transpose_mul,transpose_nonsing_inv,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

theorem projector_mul (hi : Function.Injective M.mulVec) : projector M * M = M := by
  rw [projector,Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ (gram_unit M hi),Matrix.mul_one]

theorem projector_idem (hi : Function.Injective M.mulVec) :
    projector M * projector M = projector M := by
  conv_lhs => arg 2; unfold projector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projector_mul M hi]
  rfl

theorem projector_range (hi : Function.Injective M.mulVec) :
    Set.range (projector M).mulVec = Set.range M.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨solve M b,(projector_apply M b).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨M *ᵥ z,by rw [mulVec_mulVec,projector_mul M hi]⟩

end Generic
variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
def solution := solve (matrix F w) (target m q)

def residual (i : Fin m) := 1 - w i * ∑ j, F i j * solution F w j

def projection := projector (matrix F w)

@[simp] theorem matrix_inl (i : Fin m) (j : Fin q) :
    matrix F w (.inl i) j = w i * F i j := rfl

@[simp] theorem matrix_inr (i j : Fin q) :
    matrix F w (.inr i) j = if i = j then 1 else 0 := Matrix.one_apply

theorem matrix_top (z : Fin q → ℝ) (i : Fin m) :
    (matrix F w *ᵥ z) (.inl i) = w i * ∑ j, F i j * z j := by
  simp [mulVec,dotProduct,mul_sum,mul_assoc]

theorem matrix_bottom (z : Fin q → ℝ) (j : Fin q) :
    (matrix F w *ᵥ z) (.inr j) = z j :=
  congrFun (one_mulVec z) j

theorem matrix_injective : Function.Injective (matrix F w).mulVec := by
  intro z v h
  funext j
  simpa only [matrix_bottom] using congrFun h (.inr j)

theorem normal_component (z : Fin q → ℝ) (j : Fin q) :
    (((matrix F w)ᵀ * matrix F w) *ᵥ z) j =
    z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
  rw [← mulVec_mulVec]
  conv_lhs => rw [mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [transpose_apply,matrix_top,matrix_bottom]
  simp only [matrix_inl,matrix_inr,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem rhs_component (j : Fin q) :
    ((matrix F w)ᵀ *ᵥ target m q) j = ∑ i, F i j * w i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,target,mul_comm]

theorem normal_iff (z : Fin q → ℝ) :
    ((matrix F w)ᵀ * matrix F w) *ᵥ z = (matrix F w)ᵀ *ᵥ target m q ↔
    ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i := by
  simp only [funext_iff,normal_component,rhs_component]

/-- Exactly the componentwise equations in XYSort.approximate_trial. -/
theorem equations :
    ∀ j, solution F w j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * solution F w k)) =
      ∑ i, F i j * w i :=
  (normal_iff F w _).mp (solve_eq _ (matrix_injective F w) _)

/-- The projected vector has top block 1-r and bottom block z. -/
theorem projection_target :
    projection F w *ᵥ target m q =
      Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  rw [projection,projector_apply]
  funext i
  cases i with
  | inl i =>
    rw [matrix_top,Sum.elim_inl,residual,sub_sub_cancel]
    rfl
  | inr j => exact matrix_bottom F w _ j

theorem projection_spec :
    (projection F w)ᵀ = projection F w ∧
    projection F w * projection F w = projection F w ∧
    projection F w * matrix F w = matrix F w ∧
    Set.range (projection F w).mulVec = Set.range (matrix F w).mulVec ∧
    projection F w *ᵥ target m q = Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  have hi := matrix_injective F w
  exact ⟨projector_symm _,projector_idem _ hi,projector_mul _ hi,projector_range _ hi,
    projection_target F w⟩

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionNormal
section
namespace XYSort.Projection
open Matrix NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q D : Matrix ι ι ℝ}
/-- Invertibility of A only needs injectivity of D on the image of P. -/
theorem aux_unit_of_kernel (hP : Pᵀ = P) (hPP : P*P = P) (hD : Dᵀ = D)
    (hinj : ∀ x ∈ Set.range P.mulVec, D *ᵥ x = 0 → x = 0) :
    IsUnit (aux P D) := by
  apply mulVec_injective_iff_isUnit.mp
  intro a b he
  let x := a - b
  have hz : aux P D *ᵥ x = 0 := by rw [show x = a-b from rfl,mulVec_sub,he,sub_self]
  have hprod : P * aux P D = P * D^2 * P := by
    rw [aux,mul_add,mul_sub,Matrix.mul_one,hPP,sub_self,zero_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hPP]
  have hzero : (P * D^2 * P) *ᵥ x = 0 := by
    rw [← hprod,← mulVec_mulVec,hz,mulVec_zero]
  have hfix : P *ᵥ x = x := by
    rw [aux,add_mulVec,hzero,add_zero,sub_mulVec,one_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  have gram : (D*P)ᵀ * (D*P) = P * D^2 * P := by
    simp only [transpose_mul,hD,hP,pow_two,Matrix.mul_assoc]
  have heq : (D*P) *ᵥ x = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,gram,hzero,zero_dotProduct]
  rw [← mulVec_mulVec,hfix] at heq
  exact sub_eq_zero.mp (hinj x ⟨x,hfix⟩ heq)

/-- Symmetric idempotents are determined by their ranges. -/
theorem unique_projector (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hPP : P*P = P) (hQQ : Q*Q = Q)
    (he : Set.range P.mulVec = Set.range Q.mulVec) : P = Q := by
  have mul {R S : Matrix ι ι ℝ} (hr : R*R = R)
      (h : Set.range S.mulVec = Set.range R.mulVec) : R*S = S := by
    apply ext_of_mulVec_single
    intro i
    have hs : S *ᵥ Pi.single i 1 ∈ Set.range R.mulVec :=
      h ▸ Set.mem_range_self (f := S.mulVec) _
    obtain ⟨x,hx⟩ := hs
    rw [← mulVec_mulVec,← hx,mulVec_mulVec,hr]
  have hqp := congrArg Matrix.transpose (mul hPP he.symm)
  rw [transpose_mul,hQ,hP,mul hQQ he] at hqp
  exact hqp

theorem update_projector (M : Matrix ι κ ℝ) (hD : Dᵀ = D)
    (hi : Function.Injective M.mulVec) (hi' : Function.Injective (D*M).mulVec) :
    update (projector M) D = projector (D*M) := by
  have hP := projector_symm M
  have hPP := projector_idem M hi
  have hA : IsUnit (aux (projector M) D) := by
    apply aux_unit_of_kernel hP hPP hD
    rw [projector_range M hi]
    rintro _ ⟨x,rfl⟩ hx
    rw [mulVec_mulVec] at hx
    have hz : x = 0 := hi' (hx.trans (mulVec_zero _).symm)
    rw [hz,mulVec_zero]
  apply unique_projector (update_symm hP hD) (projector_symm _)
    (update_idem hPP hA) (projector_idem _ hi')
  rw [update_range hPP hA,projector_range _ hi,projector_range _ hi',← Set.range_comp]
  congr 1
  funext x
  exact mulVec_mulVec _ _ _

variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w d : Fin m → ℝ)
theorem scale_matrix : rowScaling q d * matrix F w = matrix F (fun i => w i * d i) := by
  ext i j
  rw [rowScaling,diagonal_mul]
  cases i with
  | inl i => simp only [Sum.elim_inl,matrix_inl]; ring
  | inr i => simp

/-- Updating the projection of the old weighted matrix produces precisely
the orthogonal projection for the new weights. -/
theorem update_projection :
    update (projection F w) (rowScaling q d) = projection F (fun i => w i * d i) := by
  have hinj : Function.Injective (rowScaling q d * matrix F w).mulVec := by
    rw [scale_matrix]
    exact matrix_injective F _
  have hD : (rowScaling q d)ᵀ = rowScaling q d := diagonal_transpose _
  rw [projection,update_projector _ hD (matrix_injective F w) hinj,
    scale_matrix]
  rfl

end XYSort.Projection
end

-- Solutions.Energy
section
theorem XYSort.energy {m q : ℕ} (F : Fin m → Fin q → ℝ)
    (w : Fin m → ℝ) (z : Fin q → ℝ) (r : Fin m → ℝ)
    (hr : ∀ i, r i = 1 - w i * ∑ j, F i j * z j)
    (hn : ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i) :
    (∀ j, (∑ i, F i j * w i * r i) = z j) ∧
    (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m ∧
    (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ∧
    ∀ (u : Fin q → ℝ) (x b : Fin m → ℝ) (η R : ℝ),
      (∀ i, x i = ∑ j, F i j * u j) → (∀ i, 1 ≤ x i) →
      (∀ i, 0 ≤ w i) → (∀ i, b i ≤ r i) → 0 ≤ η →
      (∀ j, |u j| ≤ R) → (m : ℝ) * q ≤ R ^ 2 →
      (∑ i, w i * (1 + η * b i) * x i) ≤ (∑ i, w i * x i) + η * R ^ 2 := by
  have normal (j : Fin q) : (∑ i, F i j * w i * r i) = z j := by
    calc
      _ = ∑ i, (F i j * w i - F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← hn]; exact add_sub_cancel_right _ _
  have dot (u : Fin q → ℝ) :
      (∑ i, w i * r i * (∑ j, F i j * u j)) = ∑ j, z j * u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← normal j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ident : (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) := by
    calc
      _ = ∑ i, (r i ^ 2 + w i * r i * (∑ j, F i j * z j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, dot z]; simp_rw [sq]
  have nz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound : (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m := by
    have h : (∑ i, 2 * r i) ≤ ∑ i, (1 + r i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (1 - r i)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  refine ⟨normal, bound, ident, ?_⟩
  intro u x b η R hx hpos hw hb hη hu hsize
  have ub : (∑ j, u j ^ 2) ≤ (q : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin q, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (u j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu j) _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have db : (∑ j, z j * u j) ^ 2 ≤ (R ^ 2) ^ 2 := by
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z u
      _ ≤ (m : ℝ) * ((q : ℝ) * R ^ 2) := mul_le_mul (by linarith) ub
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc, sq (R ^ 2)]; exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
  have db' : (∑ j, z j * u j) ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  calc
    _ ≤ ∑ i, (w i * x i + η * (w i * r i * x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hb i)
        (mul_nonneg (mul_nonneg hη (hw i)) (show 0 ≤ x i by linarith [hpos i]))
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hη
      simp_rw [hx, dot u]
      exact db'

end

-- Solutions.Potential
section
namespace XYSort
open Finset
private lemma log_lower (a b d : ℝ) (ha : -(1/8) ≤ a) (hd : d ≤ 1/8)
    (h1 : 0 ≤ a - b) (h2 : a - b ≤ d) :
    a - 2*a^2 - 2*d ≤ Real.log (1+b) := by
  have hb : -(1/4) ≤ b := by linarith
  have hp : 0 < 1+b := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
  have h3 := mul_nonneg (sq_nonneg a) (show 0 ≤ 1 + 2*b by linarith)
  have h4 := mul_nonneg (show 0 ≤ a + 1/8 by linarith) h1
  have h5 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ b + 1/4 by linarith)
  linarith only [h1,h2,h3,h4,h5]

private lemma residual_lower {m : ℕ} (H : ℝ) (hH : 0 < H) (r u : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i - u i)
    (hu : (m : ℝ) / (2 * H) <
      ((univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    (m : ℝ) / (18*H) ≤ ∑ i, (r i)^2 := by
  let S := univ.filter (fun i => 1 / 3 < u i)
  calc
    _ = ((m : ℝ) / (2*H)) * (1/9) := by field_simp; ring
    _ ≤ (S.card : ℝ) * (1/9) := mul_le_mul_of_nonneg_right hu.le (by norm_num)
    _ = ∑ _i ∈ S, (1/9 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (r i)^2 := by
      apply sum_le_sum
      intro i hi
      have hi' : 1/3 < u i := (mem_filter.mp hi).2
      nlinarith [hr i, sq_nonneg (r i - 1/3)]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

theorem potential {m : ℕ} (hm : 0 < m) (H η : ℝ) (hH : 1 ≤ H)
    (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (r u : Fin m → ℝ)
    (h6 : ∑ i, (r i)^2 ≤ (m : ℝ))
    (h7 : ∑ i, (r i)^2 ≤ ∑ i, r i)
    (hround : ∀ i, 0 ≤ r i - u i ∧ r i - u i ≤ 1 / (1000 * H))
    (hupdate : (m : ℝ) / (2 * H) <
      ((Finset.univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    η * m / (32 * H) ≤ ∑ i, Real.log (1 + η * u i) := by
  have hH' : 0 < H := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hη' : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hm'), sq_nonneg (η - 1/8)]
  have hd : η / (1000*H) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : ∀ i, η * r i - 2*η^2 * (r i)^2 - 2*(η/(1000*H)) ≤
      Real.log (1 + η * u i) := by
    intro i
    have hi : (r i)^2 ≤ (m : ℝ) := le_trans
      (single_le_sum (f := fun j => (r j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h6
    have ha : -(1/8) ≤ η * r i := by
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg η), sq_nonneg (η * r i + 1/8)]
    rw [show 2*η^2*(r i)^2 = 2*(η*r i)^2 by ring]
    apply log_lower _ _ _ ha hd
    · rw [← mul_sub]
      exact mul_nonneg hη.le (hround i).1
    · rw [← mul_sub, ← mul_one_div η]
      exact mul_le_mul_of_nonneg_left (hround i).2 hη.le
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hp i))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hlo := residual_lower H hH' r u (fun i => (hround i).1) hupdate
  have hk : 0 ≤ η - 2*η^2 := by nlinarith [mul_le_mul_of_nonneg_left hη' hη.le]
  have hb : η * m / (32*H) ≤ (η - 2*η^2) * (m / (18*H)) - m * (2*(η/(1000*H))) := by
    field_simp
    nlinarith
  linarith only [hb, mul_le_mul_of_nonneg_left hlo hk, mul_le_mul_of_nonneg_left h7 hη.le]

end XYSort
end

-- Solutions.Rounding
section
namespace XYSort
theorem rounding {m q : ℕ} (F : Fin m → Fin q → ℝ) (z : Fin q → ℝ)
    (u : Fin q → ℤ) (R : ℝ) (hR : 2 ≤ R) (hq : (q : ℝ) ≤ R)
    (hF : ∀ i j, |F i j| ≤ R) (hu : ∀ j, |(u j : ℝ) - R^10 * z j| ≤ 1)
    (i : Fin m) (hi : 1 / (2*R^6) ≤ ∑ j, F i j * z j) :
    1 ≤ ∑ j, F i j * (u j : ℝ) := by
  have hpos : 0 < R := by linarith
  have hh : 4 ≤ R^2 := by nlinarith
  have he (j : Fin q) : R^10 * (F i j * z j) - F i j * (u j : ℝ) ≤ R := by
    have hn := (abs_le.mp (show |F i j * ((u j : ℝ) - R^10 * z j)| ≤ R from by
      rw [abs_mul]
      exact (mul_le_mul (hF i j) (hu j) (abs_nonneg _) hpos.le).trans (by simp))).1
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hl : R^4 / 2 ≤ R^10 * ∑ j, F i j * z j := by
    calc
      _ = R^10 * (1 / (2*R^6)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hqr := mul_le_mul_of_nonneg_right hq hpos.le
  nlinarith [sq_nonneg (R^2 - 2)]

end XYSort
end

-- Solutions.Trial
section
namespace XYSort
open Finset
theorem trial_stops {m q T : ℕ} (hm : 0 < m) (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R) (hstep : 64 * η^2 * m ≤ 1)
    (hsize : (m : ℝ) * q ≤ R^2)
    (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (htime : 6 * Real.log R * (32 * H) < T * η)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w r u : ℕ → Fin m → ℝ) (z : ℕ → Fin q → ℝ)
    (hw : ∀ i, w 0 i = 1)
    (hr : ∀ t < T, ∀ i, r t i = 1 - w t i * ∑ j, F i j * z t j)
    (hn : ∀ t < T, ∀ j, z t j + (∑ i, F i j * w t i ^ 2 *
      (∑ k, F i k * z t k)) = ∑ i, F i j * w t i)
    (hu : ∀ t < T, ∀ i, 0 ≤ r t i - u t i ∧ r t i - u t i ≤ 1 / (1000 * H))
    (update : ∀ t < T, ∀ i, w (t+1) i = w t i * (1 + η * u t i)) :
    ∃ t < T, ((univ.filter (fun i => 1/3 < u t i)).card : ℝ) ≤ m / (2*H) ∧
      ∀ i, u t i ≤ 1/3 → 1 / (2*R^6) ≤ ∑ j, F i j * z t j := by
  have hp : 0 < H := by linarith
  have rp : 0 < R := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hm'), sq_nonneg (η - 1/8)]
  have herr : 1 / (1000*H) ≤ (1:ℝ)/6 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have inv : ∀ t ≤ T, (∀ i, 0 < w t i) ∧
      (∑ i, w t i * x i) ≤ R^4 + t * (η * R^2) ∧
      (t : ℝ) * (η * m / (32*H)) ≤ ∑ i, Real.log (w t i) ∨
      ∃ s < t, ((univ.filter (fun i => 1/3 < u s i)).card : ℝ) ≤ m / (2*H) ∧
        ∀ i, u s i ≤ 1/3 → 1 / (2*R^6) ≤ ∑ j, F i j * z s j := by
    intro t ht
    induction t with
    | zero => left; simp [hw, hinit]
    | succ t ih =>
      have lt : t < T := ht
      rcases ih lt.le with ⟨pos,ub,lb⟩|⟨s,hs,rest⟩
      case inr => exact Or.inr ⟨s,by omega,rest⟩
      obtain ⟨_,bd,eq,grow⟩ := energy F (w t) (z t) (r t) (hr t lt) (hn t lt)
      have nz := sum_nonneg (s := univ) (fun j _ => sq_nonneg (z t j))
      have h6 : ∑ i, r t i ^ 2 ≤ (m:ℝ) := by linarith
      have h7 : ∑ i, r t i ^ 2 ≤ ∑ i, r t i := by linarith
      by_cases stop : ((univ.filter (fun i => 1/3 < u t i)).card : ℝ) ≤ m / (2*H)
      · right
        refine ⟨t,by omega,stop,?_⟩
        intro i hi
        have wi : w t i ≤ R^6 := by
          calc
            _ ≤ w t i * x i := le_mul_of_one_le_right (pos i).le (hfeas i)
            _ ≤ ∑ j, w t j * x j := single_le_sum (fun j _ =>
              mul_nonneg (pos j).le (by linarith [hfeas j])) (mem_univ i)
            _ ≤ _ := ub.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr lt.le) (by positivity))).trans hbudget)
        have hhalf : (1:ℝ)/2 ≤ w t i * ∑ j, F i j * z t j := by
          linarith [hr t lt i,(hu t lt i).2]
        apply le_trans _ ((div_le_iff₀ (pos i)).mpr (by rw [mul_comm]; exact hhalf) :
          1/2 / w t i ≤ ∑ j, F i j * z t j)
        have hwpos := pos i
        field_simp; linarith only [wi]
      have fac (i : Fin m) : 0 < 1 + η * u t i := by
        have hi : (r t i)^2 ≤ (m : ℝ) := le_trans
          (single_le_sum (f := fun j => (r t j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h6
        have ha : -(1/8) ≤ η * r t i := by
          nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg η), sq_nonneg (η * r t i + 1/8)]
        nlinarith [(hu t lt i).2]
      left
      refine ⟨fun i => by rw [update t lt]; exact mul_pos (pos i) (fac i), ?_, ?_⟩
      · simp_rw [update t lt]
        have g := grow v x (u t) η R hx hfeas (fun i => (pos i).le)
          (fun i => sub_nonneg.mp (hu t lt i).1) hη.le hv hsize
        push_cast
        linarith
      · have gain := potential hm H η hH hη hstep (r t) (u t) h6 h7 (hu t lt) (lt_of_not_ge stop)
        have splitting (i : Fin m) : Real.log (w (t+1) i) =
            Real.log (w t i) + Real.log (1 + η * u t i) := by
          rw [update t lt, Real.log_mul (pos i).ne' (fac i).ne']
        simp_rw [splitting, sum_add_distrib]
        push_cast
        linarith
  rcases inv T le_rfl with ⟨pos,ub,lb⟩|done
  · have hlog (i : Fin m) : Real.log (w T i) ≤ 6 * Real.log R := by
      have wi : w T i ≤ R^6 := calc
        _ ≤ w T i * x i := le_mul_of_one_le_right (pos i).le (hfeas i)
        _ ≤ ∑ j, w T j * x j := single_le_sum (fun j _ =>
          mul_nonneg (pos j).le (by linarith [hfeas j])) (mem_univ i)
        _ ≤ _ := ub.trans hbudget
      simpa [Real.log_pow] using Real.log_le_log (pos i) wi
    have h := lb.trans (sum_le_sum (s := univ) fun i _ => hlog i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity)] at h
    exfalso
    linarith [mul_lt_mul_of_pos_right htime (show (0:ℝ) < m by linarith)]
  · exact done

end XYSort
end

-- Solutions.Dyadic
section
namespace XYSort
theorem roundResidual_error (m a : ℕ) (r approx : ℝ)
    (ha : |approx - r| ≤ (m : ℝ) / 2^a) :
    0 ≤ r - roundResidual m a approx ∧
    r - roundResidual m a approx ≤ (2*(m:ℝ)+1) / 2^a := by
  have hp : (0:ℝ) < 2^a := by positivity
  have hlo := (le_div_iff₀ hp).mp (abs_le.mp ha).2
  have hhi := (le_div_iff₀ hp).mp (show r - approx ≤ (m:ℝ)/2^a by
    linarith [(abs_le.mp ha).1])
  unfold roundResidual
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [Int.floor_le ((2:ℝ)^a * approx - m)]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith [Int.lt_floor_add_one ((2:ℝ)^a * approx - m)]

theorem multiplier_range {m a : ℕ} (hm : 0 < m) (r approx η H : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64*η^2*m ≤ 1)
    (hr : r^2 ≤ (m:ℝ)) (ha : |approx - r| ≤ (m : ℝ)/2^a)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) :
    1/2 ≤ 1 + η * roundResidual m a approx ∧
    1 + η * roundResidual m a approx ≤ 2 := by
  have hpos : 0 < H := by linarith
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h1), sq_nonneg (η - 1/8)]
  have he : (2*(m:ℝ)+1)/2^a ≤ 1/(1000*H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; simpa
  have h2 := (roundResidual_error m a r approx ha).2.trans he
  have h3 : 1/(1000*H) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hlo := (roundResidual_error m a r approx ha).1
  have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg η)
  have hd := mul_le_mul_of_nonneg_left (h2.trans h3) hη.le
  constructor <;> nlinarith [sq_nonneg (η*r + 1/8), sq_nonneg (η*r - 1/8)]

end XYSort
end

-- Solutions.ProjectionRead
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q a B : ℕ}
theorem target_norm (m q : ℕ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (target m q)‖ = Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  simp [target,Fintype.sum_sum_type]

theorem target_entry_error (P Q : AugMatrix m q) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ ‖P-Q‖ * Real.sqrt m := by
  let v := (EuclideanSpace.equiv _ ℝ).symm (target m q)
  have err := Matrix.l2_opNorm_mulVec (P-Q) v
  have point := (PiLp.norm_apply_le _ i).trans err
  rw [show ‖v‖ = Real.sqrt m from target_norm _ _] at point
  rw [← Real.norm_eq_abs,← Pi.sub_apply,← Matrix.sub_mulVec]
  exact point

private theorem entry_error_bits (P Q : AugMatrix m q)
    (h : ‖P-Q‖ ≤ 1 / 2^a) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ (m:ℝ) / 2^a := by
  have hs : Real.sqrt m ≤ (m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show m ≤ m^2 by
      cases m with
      | zero => simp
      | succ k => exact Nat.le_self_pow (by decide) _)
  apply (target_entry_error P Q i).trans
  apply (mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)).trans
  rw [div_mul_eq_mul_div,one_mul]

variable (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
theorem readResidual_exact : readResidual (projection F w) = residual F w := by
  funext i
  rw [readResidual,projection_target,Sum.elim_inl,sub_sub_cancel]

theorem readSolution_exact : readSolution (projection F w) = solution F w := by
  funext j
  rw [readSolution,projection_target,Sum.elim_inr]

theorem readResidual_error {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a)
    (i : Fin m) : |readResidual P i - residual F w i| ≤ (m:ℝ) / 2^a := by
  rw [← readResidual_exact,readResidual,readResidual,sub_sub_sub_cancel_left,abs_sub_comm]
  exact entry_error_bits P _ h (.inl i)

theorem readSolution_error {P : AugMatrix m q}
    (h : ‖P - projection F w‖ ≤ 1 / 2^(a+10*B))
    (ha : 4*(m:ℝ) ≤ 2^a) (j : Fin q) :
    |readSolution P j - solution F w j| ≤ 1 / (4 * ((2:ℝ)^B)^10) := by
  rw [← readSolution_exact]
  apply (entry_error_bits P _ h (.inr j)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add,mul_comm 10 B,pow_mul,one_mul]
  rw [← mul_assoc,mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem iteration_bits {n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    {H : ℝ} (hH : H ≤ n) :
    (2*(m:ℝ)+1)*(1000*H) ≤ 2^(30*ell n) := by
  have ne : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hme : (m:ℝ) ≤ n := by exact_mod_cast hm
  have he := (parameter_bounds hn).1
  have hpow : 2*(n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show 2*n ≤ 2^(ell n) from Nat.le_pow_clog (by decide) _)
  calc
    _ ≤ (2*(m:ℝ)+1)*(1000*n) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)
    _ ≤ (2:ℝ)^10 * (2*(n:ℝ))^2 := by nlinarith [mul_le_mul_of_nonneg_right hme (Nat.cast_nonneg n)]
    _ ≤ (2:ℝ)^10 * (2^(ell n))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hpow _) (by positivity)
    _ = (2:ℝ)^(10+ell n*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem final_bits {H : ℝ} (hH : 1 ≤ H)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) :
    4*(m:ℝ) ≤ 2^a := by
  have h := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg m)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Downward rounding ensures that no multiplier uses an overestimate. -/
theorem rounded_residual_error {H : ℝ} (hH : 1 ≤ H)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a) (i : Fin m) :
    0 ≤ residual F w i - roundResidual m a (readResidual P i) ∧
    residual F w i - roundResidual m a (readResidual P i) ≤ 1/(1000*H) := by
  have hp : 0 < H := by linarith
  obtain ⟨lo,hi⟩ := roundResidual_error _ _ _ _ (readResidual_error F w h i)
  refine ⟨lo,hi.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hbits

theorem read_multiplier_range (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a) (i : Fin m) :
    1/2 ≤ 1 + η * roundResidual m a (readResidual P i) ∧
    1 + η * roundResidual m a (readResidual P i) ≤ 2 := by
  have henergy := (energy F w (solution F w) (residual F w)
    (fun _ => rfl) (equations F w)).2.1
  have hr : residual F w i ^ 2 ≤ (m:ℝ) := by
    apply (single_le_sum (s := univ) (f := fun j => residual F w j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    exact (le_add_of_nonneg_right (sum_nonneg (fun j _ => sq_nonneg (solution F w j)))).trans henergy
  exact multiplier_range hm _ _ η H hH hη hstep hr (readResidual_error F w h i) hbits

theorem read_bounded (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ Projection.tol a) :
    Projection.Bounded 1 (fun i => 1 + η * roundResidual m a (readResidual P i)) := by
  intro i
  simpa only [pow_one] using read_multiplier_range F w hm hH hη hstep hbits h i

theorem projection_stop {T : ℕ} (hm : 0 < m) (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R) (hstep : 64 * η^2 * m ≤ 1)
    (hsize : (m : ℝ) * q ≤ R^2) (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (htime : 6 * Real.log R * (32 * H) < T * η)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w : ℕ → Fin m → ℝ) (P : ℕ → AugMatrix m q)
    (hw : ∀ i, w 0 i = 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (hp : ∀ t < T, ‖P t - projection F (w t)‖ ≤ Projection.tol a)
    (update : ∀ t < T, ∀ i,
      w (t+1) i = w t i * (1 + η * roundResidual m a (readResidual (P t) i))) :
    ∃ t < T, Stop H a (P t) := by
  obtain ⟨t,ht,count,_⟩ := trial_stops hm H η R hH hη hR hstep hsize hbudget htime
    F v x hx hfeas hv hinit w (fun t => residual F (w t))
    (fun t i => roundResidual m a (readResidual (P t) i)) (fun t => solution F (w t))
    hw (fun _ _ _ => rfl) (fun _ _ => equations _ _)
    (fun t ht => rounded_residual_error F (w t) hH hbits (hp t ht)) update
  exact ⟨t,ht,count⟩

/-- Any successful stopping test works, so the high-precision solve is
needed only once. The final weight bound can be checked independently. -/
theorem final_output (H R : ℝ) (hH : 1 ≤ H) (hR : 2 ≤ R) (hB : R = (2:ℝ)^B)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) {P Q : AugMatrix m q}
    (hp : ‖P - projection F w‖ ≤ Projection.tol a) (stop : Stop H a P)
    (hw : Projection.Positive w) (bound : ∀ i, w i ≤ R^6)
    (hq' : ‖Q - projection F w‖ ≤ Projection.tol (a+10*B))
    (hq : (q:ℝ) ≤ R) (hF : ∀ i j, |F i j| ≤ R) (hmR : (m:ℝ) ≤ R^2) :
    ∃ y : Fin q → ℤ,
      (∀ j, y j = ⌊R^10 * readSolution Q j + 1/2⌋) ∧
      (∀ j, |(y j : ℝ)| ≤ R^11 + 1) ∧
      ((univ.filter (fun i => (∑ j, F i j * (y j : ℝ)) < 1)).card : ℝ) ≤ m / (2*H) := by
  have hpos : 0 < R := by linarith
  have hH' : 0 < H := by linarith
  have err (j : Fin q) : |readSolution Q j - solution F w j| ≤ 1 / (4*R^10) := by
    rw [hB]
    exact readSolution_error F w hq' (final_bits hH hbits) j
  let y (j : Fin q) := ⌊R^10 * readSolution Q j + 1/2⌋
  have close (j : Fin q) : |(y j:ℝ) - R^10 * solution F w j| ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 4*R^10)).mp (err j)
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (readSolution Q j - solution F w j))
      (by positivity : (0:ℝ) ≤ 4*R^10)
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (readSolution Q j - solution F w j))
      (by positivity : (0:ℝ) ≤ 4*R^10)
    dsimp [y]
    apply abs_le.mpr
    constructor <;> linarith only [h,h1,h2,Int.floor_le (R^10 * readSolution Q j + 1/2),
      Int.lt_floor_add_one (R^10 * readSolution Q j + 1/2)]
  refine ⟨y,fun _ => rfl,?_,?_⟩
  · intro j
    have hz := (energy F w (solution F w) (residual F w) (fun _ => rfl) (equations F w)).2.1
    have hsq : solution F w j ^ 2 ≤ R^2 := calc
      _ ≤ ∑ k, solution F w k ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
      _ ≤ _ := by linarith only [hz,hmR,sum_nonneg (s := univ) (fun i _ => sq_nonneg (residual F w i))]
    have hpoint : |solution F w j| ≤ R := by nlinarith [sq_abs (solution F w j)]
    have ht : |R^10 * solution F w j| ≤ R^11 := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hpos.le 10),pow_succ R 10]
      exact mul_le_mul_of_nonneg_left hpoint (pow_nonneg hpos.le 10)
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
      (abs_le.mp (close j)).1,(abs_le.mp (close j)).2])
  · unfold Stop at stop
    apply le_trans _ stop
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro small
    have tiny : 1/(1000*H) ≤ 1/6 := by rw [div_le_iff₀ (by positivity)]; linarith
    have up := (rounded_residual_error F w hH hbits hp i).2.trans tiny
    unfold residual at up
    have half : (1:ℝ)/2 ≤ w i * ∑ j, F i j * solution F w j := by linarith
    have margin : 1/(2*R^6) ≤ ∑ j, F i j * solution F w j := by
      rw [show (1:ℝ)/(2*R^6) = 1/2/R^6 by field_simp]
      apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2) (hw i) (bound i))
      rw [div_le_iff₀ (hw i),mul_comm]
      exact half
    exact (not_lt_of_ge (rounding F (solution F w) y R hR hq hF close i margin))
      (mem_filter.mp hi).2

/-- The weight cap is valid up to and including the padded final time.
Unchanged steps need no accurate matrix. -/
theorem weight_bound {T : ℕ} (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R)
    (hsize : (m : ℝ) * q ≤ R^2) (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w : ℕ → Fin m → ℝ) (P : ℕ → AugMatrix m q)
    (hw : ∀ i, w 0 i = 1) (pos : ∀ t ≤ T, Projection.Positive (w t))
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (step : ∀ t < T, w (t+1) = w t ∨
      (‖P t - projection F (w t)‖ ≤ Projection.tol a ∧
      ∀ i, w (t+1) i = w t i * (1 + η * roundResidual m a (readResidual (P t) i)))) :
    ∀ t ≤ T, ∀ i, w t i ≤ R^6 := by
  have hr : 0 < R := by linarith
  have mass (t : ℕ) (ht : t ≤ T) :
      ∑ i, w t i * x i ≤ R^4 + t * (η * R^2) := by
    induction t with
    | zero => simpa [hw] using hinit
    | succ t ih =>
      have ht' : t < T := ht
      have prev := ih ht'.le
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      rcases step t ht' with same|⟨hp,update⟩
      · rw [same]
        exact le_add_of_le_of_nonneg prev (by positivity)
      · have grow := (energy F (w t) (solution F (w t)) (residual F (w t))
          (fun _ => rfl) (equations F (w t))).2.2.2
        have gain := grow v x (fun i => roundResidual m a (readResidual (P t) i)) η R
          hx hfeas (fun i => (pos t ht'.le i).le)
          (fun i => sub_nonneg.mp (rounded_residual_error F (w t) hH hbits hp i).1) hη.le hv hsize
        simp_rw [update]
        exact gain.trans (add_le_add prev le_rfl)
  intro t ht i
  calc
    w t i ≤ w t i * x i := le_mul_of_one_le_right (pos t ht i).le (hfeas i)
    _ ≤ ∑ j, w t j * x j := single_le_sum
      (fun j _ => mul_nonneg (pos t ht j).le (by linarith [hfeas j])) (mem_univ i)
    _ ≤ R^4 + t * (η * R^2) := mass t ht
    _ ≤ R^4 + T * (η * R^2) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
    _ ≤ _ := hbudget

end
end XYSort.NormalSolve
end

-- Solutions.ApproxEngine
section
namespace XYSort.NormalSolve
open Projection Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q : ℕ}
def Inverts (inv : Inverter m q) : Prop :=
  ∀ (i : ℕ) (X : AugMatrix m q), X.PosDef → ‖X‖ ≤ (2:ℝ)^i →
    ‖X⁻¹‖ ≤ (2:ℝ)^i → ‖inv i X - X⁻¹‖ ≤ tol i

theorem balance_symm (Q : AugMatrix m q) : (balance Q)ᵀ = balance Q := by
  rw [balance,transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem balance_close (Q : AugMatrix m q) {P : AugMatrix m q} (sym : Pᵀ = P) :
    ‖balance Q - P‖ ≤ ‖Q - P‖ := by
  have eq : balance Q - P = (1/2:ℝ) • ((Q-P)+(Q-P)ᵀ) := by
    ext i j
    simp [balance,transpose_sub,sym]
    ring
  have tr : ‖(Q-P)ᵀ‖ = ‖Q-P‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [tr,norm_add_le (Q-P) (Q-P)ᵀ]

variable (F : Fin m → Fin q → ℝ) {a : ℕ} {H η : ℝ}
    {inv : Inverter m q}
def engineModel (hm : 0 < m) (hq : q ≤ m) (hH : 1 ≤ H) (hη : 0 < η)
    (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (acc : Inverts inv) : Model (engine a H η inv) a where
  exactAt := projection F
  err := fun U V => ‖U - V‖
  triangle := fun U V W => by
    simpa only [sub_add_sub_cancel] using norm_add_le (U-V) (V-W)
  truncate_error := by
    intro p b
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    simpa [engine,tol,div_eq_mul_inv] using roundMatrix_error b p size size
  advance_error := by
    intro w p h D b _ hd _ close
    have hs : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    let d : Fin m ⊕ Fin q → ℝ := Sum.elim D (fun _ => 1)
    have lo : ∀ j, 1 / (2:ℝ)^h ≤ d j := by
      rintro (i|j)
      · exact (hd i).1
      · exact div_le_self zero_le_one hs
    have up : ∀ j, d j ≤ (2:ℝ)^h := by
      rintro (i|j)
      · exact (hd i).2
      · exact hs
    obtain ⟨sym,idem,_⟩ := projection_spec F w
    have better := balance_close p sym
    have close' := better.trans close
    obtain ⟨pd,hn,hi⟩ := aux_positive sym idem hs lo up (balance_symm p) close'
    have room : 8*((2:ℝ)^h)^2 ≤ (2:ℝ)^(inverseBits b h) := by
      rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by unfold inverseBits; omega)
    have ok := acc (inverseBits b h) _ pd (hn.trans room)
      (hi.trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (sq_nonneg _)).trans room))
    have e := Projection.advance_error (i:=inverseBits b h) (b:=entryBits m b)
      size inv (fun _ => ok) sym idem hs lo up close'
    rw [show diagonal d = rowScaling q D by rfl, update_projection] at e
    exact e.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left better (by positivity)) _) _)
  step_bound := by
    intro s p w _ close
    have idle : Bounded 1 (1 : Vec m) := by intro i; simp; norm_num
    change Bounded 1 (decideStep a H η s p).2
    cases s with
    | some y => exact idle
    | none =>
      simp only [decideStep]
      split
      · exact idle
      · exact read_bounded F w hm hH hη hstep hbits close

end
end XYSort.NormalSolve
end

-- Solutions.StoppedTrace
section
namespace XYSort.NormalSolve
open Projection Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q T a : ℕ} {H η R : ℝ}
variable (F : Fin m → Fin q → ℝ)
structure TrialData (T a : ℕ) (H η R : ℝ) : Prop where
  rows : 0 < m
  dim : q ≤ m
  hH : 1 ≤ H
  eta : 0 < η
  radius : 2 ≤ R
  step : 64 * η^2 * m ≤ 1
  size : (m:ℝ) * q ≤ R^2
  budget : R^4 + T * (η * R^2) ≤ R^6
  time : 6 * Real.log R * (32 * H) < T * η
  bits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a
  feasible : ∃ v : Fin q → ℝ, ∃ x : Fin m → ℝ, (∀ i, x i = ∑ j, F i j * v j) ∧
    (∀ i, 1 ≤ x i) ∧ (∀ j, |v j| ≤ R) ∧ (∑ i, x i ≤ R^4)

variable {F}
theorem trace_stop {inv : Inverter m q} (acc : Inverts inv) (data : TrialData F T a H η R)
    {s : Option (AugMatrix m q)} {u : Vec m}
    (trace : Trace (engineModel F data.rows data.dim data.hH data.eta data.step data.bits acc)
      T (none,1) (s,u)) :
    Positive u ∧ (∀ i, u i ≤ R^6) ∧
      ∃ Z, s = some Z ∧ Stop H a Z ∧ ‖Z - projection F u‖ ≤ tol a := by
  obtain ⟨f,h0,ht,leg⟩ := trace
  let w := fun t => (f t).2
  let state := fun t => (f t).1
  have w0 : ∀ i, w 0 i = 1 := by simp [w,h0]
  have start : state 0 = none := by simp [state,h0]
  have pos : ∀ t ≤ T, Positive (w t) := by
    intro t h
    cases t with
    | zero => intro i; rw [w0]; norm_num
    | succ t =>
      obtain ⟨hp,p,_,hd,eq⟩ := leg t h
      unfold w
      rw [eq]
      exact hp.mul hd.positive
  have get : ∀ t : ℕ, ∃ p : AugMatrix m q, t < T →
      ‖p - projection F (w t)‖ ≤ tol a ∧
      state (t+1) = (decideStep a H η (state t) p).1 ∧
      w (t+1) = w t * (decideStep a H η (state t) p).2 := by
    intro t
    by_cases h : t < T
    · obtain ⟨_,p,close,_,eq⟩ := leg t h
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      exact ⟨p,fun _ => ⟨close,fst,snd⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose P hp using get
  obtain ⟨v,x,hx,feas,hv,init⟩ := data.feasible
  have cap := weight_bound H η R data.hH data.eta data.radius data.size data.budget
    F v x hx feas hv init w P w0 pos data.bits (by
      intro t hl
      obtain ⟨close,_,next⟩ := hp t hl
      rw [next]
      cases h : state t with
      | some y => exact Or.inl (mul_one _)
      | none =>
        simp only [decideStep]
        split
        · exact Or.inl (mul_one _)
        · exact Or.inr ⟨close,fun i => rfl⟩)
  have cert : ∀ t ≤ T, ∀ Z, state t = some Z → Stop H a Z ∧ ‖Z - projection F (w t)‖ ≤ tol a := by
    intro t hl
    induction t with
    | zero => simp [start]
    | succ t ih =>
      intro Z z
      obtain ⟨close,next,wt⟩ := hp t hl
      rw [next] at z
      cases h : state t with
      | some Y =>
        rw [h] at wt z
        simp only [decideStep,Option.some.injEq] at z
        subst Y
        rw [wt,decideStep,mul_one]
        exact ih (by omega) Z h
      | none =>
        rw [h] at wt z
        by_cases test : Stop H a (P t)
        · simp only [decideStep,if_pos test,Option.some.injEq] at z
          subst Z
          rw [wt,decideStep,if_pos test,mul_one]
          exact ⟨test,close⟩
        · simp [decideStep,test] at z
  have wt : w T = u := congrArg Prod.snd ht
  have st : state T = s := congrArg Prod.fst ht
  rw [← wt,← st]
  refine ⟨pos T le_rfl,cap T le_rfl,?_⟩
  cases hlast : state T with
  | some Z => exact ⟨Z,rfl,cert T le_rfl Z hlast⟩
  | none =>
    have un : ∀ t ≤ T, state t = none := by
      intro t hl
      induction hl using Nat.decreasingInduction with
      | self => exact hlast
      | of_succ t ht ih =>
        rw [(hp t ht).2.1] at ih
        cases h : state t with
        | none => rfl
        | some y => simp [h,decideStep] at ih
    have active (t : ℕ) (hl : t < T) : ¬ Stop H a (P t) := by
      intro test
      have z := (hp t hl).2.1
      simp [un _ hl,un t hl.le,decideStep,test] at z
    obtain ⟨t,hl,test⟩ := projection_stop data.rows H η R data.hH data.eta data.radius
      data.step data.size data.budget data.time F v x hx feas hv init w P w0 data.bits
      (fun t h => (hp t h).1) (by
        intro t h i
        rw [(hp t h).2.2,un t h.le,decideStep,if_neg (active t h)]
        rfl)
    exact (active t hl test).elim

end
end XYSort.NormalSolve
end

-- Solutions.TrialParameters
section
namespace XYSort.TrialParams
open Finset
noncomputable section
variable {n m q B : ℕ} {H : ℝ}
theorem eta_pos (m : ℕ) : 0 < eta m := by unfold eta; positivity

theorem eta_le_one (m : ℕ) : eta m ≤ 1 := by
  rw [eta,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

private theorem power_bounds (hm : 0 < m) :
    64 * (m:ℝ) ≤ ((2:ℝ)^exponent m)^2 ∧
      ((2:ℝ)^exponent m)^2 ≤ 256 * (m:ℝ) := by
  let c := Nat.clog 2 m
  let e := (c+1)/2
  obtain ⟨lo,hi⟩ := Projection.padded_bounds hm
  change m ≤ 2^c at lo
  change 2^c ≤ 2*m at hi
  have l : m ≤ 2^(e*2) := lo.trans (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have u : 2^(e*2) ≤ 4*m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show e*2 ≤ c+1 by unfold e; omega)).trans
    rw [pow_succ]
    omega
  have eq : (2^exponent m : ℕ)^2 = 64 * 2^(e*2) := by
    change (2^(3+e) : ℕ)^2 = _
    rw [pow_add,mul_pow,pow_mul 2 e 2]
    rfl
  have h : 64 * m ≤ (2^exponent m : ℕ)^2 ∧ (2^exponent m : ℕ)^2 ≤ 256 * m := by
    rw [eq]
    omega
  exact_mod_cast h

theorem eta_range (hm : 0 < m) :
    1 / (16 * Real.sqrt m) ≤ eta m ∧ eta m ≤ 1 / (8 * Real.sqrt m) := by
  have low := (power_bounds hm).1
  have high := (power_bounds hm).2
  have sq : (Real.sqrt m)^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (0:ℝ) < 2^exponent m := by positivity
  have hroot : 0 < Real.sqrt m := by positivity
  constructor
  · apply one_div_le_one_div_of_le hp
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith

theorem eta_step (hm : 0 < m) : 64 * (eta m)^2 * m ≤ 1 := by
  rw [eta,div_pow,one_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa using (power_bounds hm).1

theorem initial_bound (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (R : ℝ)
    (hsize : (m:ℝ)*q ≤ R^2) (hF : ∀ i j, |F i j| ≤ R) (hv : ∀ j, |v j| ≤ R) :
    ∑ i, ∑ j, F i j * v j ≤ R^4 := by
  have h (i : Fin m) (j : Fin q) : F i j * v j ≤ R^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,pow_two]
    exact mul_le_mul (hF i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hF i j))
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin q, R^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = (m:ℝ)*q*R^2 := by simp [mul_assoc]
    _ ≤ R^2 * R^2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    _ = _ := by ring

theorem length_lower (m B : ℕ) (H : ℝ) :
    512 * (B:ℝ) * H ≤ (trialLength m B H : ℝ) * eta m :=
  (div_le_iff₀ (eta_pos _)).mp (Nat.le_ceil _)

theorem bits_le_length (m : ℕ) (B : ℕ) (hH : 1 ≤ H) : B ≤ trialLength m B H := by
  have h1 := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left (eta_le_one m) (Nat.cast_nonneg (α := ℝ) (trialLength m B H))
  apply (Nat.cast_le (α := ℝ)).mp
  linarith [length_lower m B H,Nat.cast_nonneg (α := ℝ) B]

theorem length_upper (hm : 0 < m) (B : ℕ) (hH : 1 ≤ H) :
    (trialLength m B H : ℝ) ≤ 8192 * B * H * Real.sqrt m + 1 := by
  have hp : 0 < H := by linarith
  unfold trialLength
  have he := eta_pos m
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 512*(B:ℝ)*H/eta m)).le.trans
  refine add_le_add ?_ le_rfl
  have ht := (div_le_iff₀ (by positivity : 0 < 16 * Real.sqrt m)).mp (eta_range hm).1
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 512*(B:ℝ)*H)
  apply (div_le_iff₀ he).mpr
  linarith only [hh]

private theorem time_bound (m : ℕ) (hB : 0 < B) (hH : 1 ≤ H) :
    6 * Real.log ((2:ℝ)^B) * (32 * H) < (trialLength m B H : ℝ) * eta m := by
  have hp : 0 < H := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.log_pow]
  apply lt_of_lt_of_le _ (length_lower m B H)
  have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (B:ℝ)*H)
  linarith only [h,show (0:ℝ) < (B:ℝ)*H by positivity]

private theorem padded_budget (m : ℕ) (hB : 0 < B) (hH : 1 ≤ H)
    (hR : 64 ≤ (2:ℝ)^B) (hHR : H ≤ (2:ℝ)^B) :
    let R := (2:ℝ)^B
    let T := trialLength m B H
    R^4 + (Projection.padded T : ℝ) * (eta m * R^2) ≤ R^6 := by
  intro R T
  have hp : 0 < H := by linarith
  have hr : 64 ≤ R := hR
  have hb : (B:ℝ) ≤ R := by
    unfold R
    exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  have ht : 0 < T := hB.trans_le (bits_le_length m B hH)
  have pad : (Projection.padded T : ℝ) ≤ 2*(T:ℝ) := by
    exact_mod_cast (Projection.padded_bounds ht).2
  have heta := eta_pos m
  have ceil : (T : ℝ) ≤ 512*(B:ℝ)*H / eta m + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 512*(B:ℝ)*H / eta m)).le
  have len := mul_le_mul_of_nonneg_right ceil heta.le
  rw [add_mul,div_mul_cancel₀ _ heta.ne',one_mul] at len
  have bh : (B:ℝ)*H ≤ R^2 := by
    rw [pow_two]
    exact mul_le_mul hb hHR hp.le (by linarith)
  have r2 : 1027 ≤ R^2 := by nlinarith
  have cap : (Projection.padded T : ℝ)*eta m ≤ 1026*R^2 := by
    linarith only [mul_le_mul_of_nonneg_right pad heta.le,len,eta_le_one m,bh,r2]
  calc
    _ = R^4 + (Projection.padded T:ℝ)*eta m * R^2 := by ring
    _ ≤ R^4 + 1026 * R^2 * R^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
    _ = 1027 * R^4 := by ring
    _ ≤ R^2 * R^4 := mul_le_mul_of_nonneg_right r2 (by positivity)
    _ = R^6 := by ring

/-- All numerical hypotheses for the unpadded stopping proof and the
padded weight-bound proof, with the same choice of step and time limit. -/
structure Bounds (m q B : ℕ) (H : ℝ) : Prop where
  eta_pos : 0 < eta m
  eta_range : 1 / (16 * Real.sqrt m) ≤ eta m ∧ eta m ≤ 1 / (8 * Real.sqrt m)
  hR : 2 ≤ (2:ℝ)^B
  step : 64 * (eta m)^2 * m ≤ 1
  size : (m:ℝ)*q ≤ ((2:ℝ)^B)^2
  pos : 0 < trialLength m B H
  bits : B ≤ trialLength m B H
  upper : (trialLength m B H : ℝ) ≤ 8192 * B * H * Real.sqrt m + 1
  budget : let R := (2:ℝ)^B
           R^4 + (Projection.padded (trialLength m B H) : ℝ) * (eta m * R^2) ≤ R^6
  unpadded : let R := (2:ℝ)^B
             R^4 + (trialLength m B H : ℝ) * (eta m * R^2) ≤ R^6
  time : 6 * Real.log ((2:ℝ)^B) * (32*H) < (trialLength m B H : ℝ) * eta m
  hq : (q:ℝ) ≤ (2:ℝ)^B
  hmR : (m:ℝ) ≤ ((2:ℝ)^B)^2

theorem bounds (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n) : Bounds m q B H := by
  have hB' : 0 < B := (show 0 < ell n from Nat.clog_pos (by decide) (by omega)).trans_le hB
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hR : 64 ≤ (2:ℝ)^B := by exact_mod_cast (show 64 ≤ 2^B by omega)
  have hnR : (n:ℝ) ≤ (2:ℝ)^B := by exact_mod_cast (show n ≤ 2^B by omega)
  have hmR : (m:ℝ) ≤ (2:ℝ)^B := (Nat.cast_le.mpr hmn).trans hnR
  have hqR : (q:ℝ) ≤ (2:ℝ)^B := (Nat.cast_le.mpr hq).trans hmR
  have hsize : (m:ℝ)*q ≤ ((2:ℝ)^B)^2 := by
    rw [pow_two]
    exact mul_le_mul hmR hqR (by positivity) (by positivity)
  have ht := hm.trans_le hmn
  have hbits := bits_le_length m B hH
  have pos := hB'.trans_le hbits
  have budget := padded_budget m hB' hH hR (hHn.trans hnR)
  refine ⟨eta_pos _,eta_range hm,by linarith,eta_step hm,hsize,pos,hbits,length_upper hm B hH,
    budget,?_,time_bound m hB' hH,hqR,?_⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Projection.padded_bounds pos).1)
      (mul_nonneg (eta_pos m).le (sq_nonneg _)))).trans budget
  · exact hmR.trans (by nlinarith)

end
end XYSort.TrialParams
end

-- Solutions.InitialProjection
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
section Rows
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem op_transpose (M : Matrix I J ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

omit [Fintype I] [Fintype J] [DecidableEq I] in
def embedRows (f : I → J) : Matrix J I ℝ :=
  Matrix.of (fun j i => if j = f i then 1 else 0)

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem extract_row (f : I → J) (M : Matrix J K ℝ) (i : I) (k : K) :
    ((embedRows f)ᵀ * M) i k = M (f i) k := by
  simp [embedRows,mul_apply,ite_mul]

theorem embedRows_norm {f : I → J} (hf : Function.Injective f) : ‖embedRows f‖ ≤ 1 := by
  have eq : (embedRows f)ᵀ * embedRows f = 1 := by
    ext i j
    rw [extract_row,Matrix.one_apply]
    simp [embedRows,hf.eq_iff]
  have h := l2_opNorm_conjTranspose_mul_self (embedRows f)
  rw [conjTranspose_eq_transpose_of_trivial,eq] at h
  have one : ‖(1 : Matrix I I ℝ)‖ ≤ 1 :=
    Projection.norm_projection_le transpose_one (Matrix.one_mul _)
  nlinarith [sq_nonneg (‖embedRows f‖ - 1)]

omit [DecidableEq I] in
theorem contract_left {A : Matrix I J ℝ} (h : ‖A‖ ≤ 1) (M : Matrix J K ℝ) :
    ‖A * M‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg M)).trans_eq (one_mul _))

omit [DecidableEq I] in
theorem contract_right (M : Matrix I J ℝ) {A : Matrix J K ℝ} (h : ‖A‖ ≤ 1) :
    ‖M * A‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg M)).trans_eq (mul_one _))

end Rows
variable {m q : ℕ} (F G : Fin m → Fin q → ℝ) (w v : Fin m → ℝ)
/-- The bottom q rows select a left inverse of M of norm at most one. -/
def bottom (m q : ℕ) : Matrix (Fin q) (Fin m ⊕ Fin q) ℝ :=
  (embedRows Sum.inr)ᵀ

theorem bottom_norm (m q : ℕ) : ‖bottom m q‖ ≤ 1 := by
  rw [bottom,op_transpose]
  exact embedRows_norm Sum.inr_injective

theorem bottom_mul : bottom m q * matrix F w = 1 := by
  ext i j
  rw [bottom,extract_row,matrix_inr,one_apply]

theorem projection_norm : ‖projection F w‖ ≤ 1 :=
  Projection.norm_projection_le (projector_symm _) (projector_idem _ (matrix_injective F w))

theorem complementary_norm : ‖1 - projection F w‖ ≤ 1 := by
  obtain ⟨hs,hi,_⟩ := projection_spec F w
  apply Projection.norm_projection_le
  · rw [transpose_sub,transpose_one,hs]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]

theorem inverse_gram_norm :
    ‖((matrix F w)ᵀ * matrix F w)⁻¹‖ ≤ 1 := by
  have eq : bottom m q * projection F w * (bottom m q)ᵀ = ((matrix F w)ᵀ * matrix F w)⁻¹ := by
    rw [projection,projector,← Matrix.mul_assoc,← Matrix.mul_assoc,bottom_mul,Matrix.one_mul,
      Matrix.mul_assoc,← transpose_mul,bottom_mul,transpose_one,Matrix.mul_one]
  rw [← eq]
  exact (contract_right _ ((op_transpose _).trans_le (bottom_norm m q))).trans
    ((contract_left (bottom_norm m q) _).trans (projection_norm F w))

/-- The component of the first projection orthogonal to the second image
is bounded by the perturbation of the underlying rectangular matrices. -/
theorem cross_norm :
    ‖(1 - projection G v) * projection F w‖ ≤ ‖matrix F w - matrix G v‖ := by
  have fixed : matrix F w * (bottom m q * projection F w) = projection F w := by
    unfold projection projector
    rw [← Matrix.mul_assoc (bottom m q),← Matrix.mul_assoc (bottom m q),bottom_mul,
      Matrix.one_mul,← Matrix.mul_assoc]
  have zero : (1 - projection G v) * matrix G v = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,projection,projector_mul _ (matrix_injective G v),sub_self]
  have eq : (1 - projection G v) * (matrix F w - matrix G v) * (bottom m q * projection F w) =
      (1 - projection G v) * projection F w := by
    rw [Matrix.mul_sub,zero,sub_zero,Matrix.mul_assoc,fixed]
  rw [← eq]
  exact (contract_right _ ((contract_left (bottom_norm _ _) _).trans (projection_norm F w))).trans
    (contract_left (complementary_norm G v) _)

theorem projection_lipschitz :
    ‖projection F w - projection G v‖ ≤ 2 * ‖matrix F w - matrix G v‖ := by
  have eq : projection F w - projection G v =
      (1 - projection G v) * projection F w - ((1 - projection F w) * projection G v)ᵀ := by
    rw [transpose_mul,transpose_sub,transpose_one,(projection_spec F w).1,
      (projection_spec G v).1,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_right]
  rw [eq,two_mul]
  apply (norm_sub_le _ _).trans
  rw [op_transpose]
  exact add_le_add (cross_norm F G w v) ((cross_norm G F v w).trans_eq (norm_sub_rev _ _))

/-- Inserting the identity rows does not amplify perturbations of F. -/
theorem matrix_one :
    matrix F 1 = embedRows Sum.inl * Matrix.of F + (bottom m q)ᵀ := by
  ext x j
  cases x with
  | inl i => simp [Matrix.mul_apply,bottom,embedRows,ite_mul]
  | inr i => simp [Matrix.mul_apply,bottom,embedRows,eq_comm]

theorem matrix_perturb :
    ‖matrix F 1 - matrix G 1‖ ≤ ‖Matrix.of F - Matrix.of G‖ := by
  rw [matrix_one,matrix_one,add_sub_add_right_eq_sub,← Matrix.mul_sub]
  exact contract_left (embedRows_norm Sum.inl_injective) _

theorem matrix_one_norm : ‖matrix F 1‖ ≤ ‖Matrix.of F‖ + 1 := by
  rw [matrix_one]
  apply (norm_add_le _ _).trans
  rw [op_transpose]
  exact add_le_add (contract_left (embedRows_norm Sum.inl_injective) _) (bottom_norm m q)

end
end XYSort.NormalSolve
end

-- Solutions.InitialAccuracy
section
namespace XYSort.NormalSolve
open Matrix Finset Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q B : ℕ} (F : Fin m → Fin q → ℝ) (a : ℕ)
/-- Rounding F uses at most one eighth of the projection-error budget. -/
theorem roundedInput_error (hq : q ≤ m) :
    ‖projection (roundedInput F a) 1 - projection F 1‖ ≤ tol a / 8 := by
  have h := roundMatrix_error (inputBits m a) (Matrix.of F)
    (show Fintype.card (Fin m) ≤ m by simp)
    (show Fintype.card (Fin q) ≤ m by simpa)
  have bound : (m:ℝ) ≤ 2^Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  apply (projection_lipschitz _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left ((matrix_perturb _ _).trans h) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold tol inputBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

theorem initialMatrix_norm (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) : ‖initialMatrix F a‖ ≤ R^3 := by
  have cap (i : Fin m) (j : Fin q) : |roundedInput F a i j| ≤ R + 1 := by
    have hr : |roundedInput F a i j - F i j| ≤ 1 :=
      (roundDyadic_error _ _).trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    have tri := abs_add_le (roundedInput F a i j - F i j) (F i j)
    rw [sub_add_cancel] at tri
    linarith only [tri,hr,hf i j]
  have h := opNorm_le_of_entries (Matrix.of (roundedInput F a))
    (show Fintype.card (Fin m) ≤ m by simp) (show Fintype.card (Fin q) ≤ m by simpa)
    (show 0 ≤ R+1 by linarith) cap
  calc
    _ ≤ _ := matrix_one_norm (roundedInput F a)
    _ ≤ R * (R+1) + 1 := add_le_add (h.trans (mul_le_mul_of_nonneg_right hm (by linarith))) le_rfl
    _ ≤ _ := by
      have hr : 0 ≤ R := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hR)
        (show 0 ≤ R^2+R+1 by positivity)]

/-- Norm bounds and positive definiteness needed by the inverse routine. -/
theorem initialGram_bounds (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) :
    (initialGram F a).PosDef ∧ ‖initialGram F a‖ ≤ R^6 ∧ ‖(initialGram F a)⁻¹‖ ≤ 1 := by
  refine ⟨gram_pos _ (matrix_injective _ _),?_,inverse_gram_norm _ _⟩
  have h := initialMatrix_norm F a hq hR hm hf
  rw [initialGram,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self]
  exact (mul_self_le_mul_self (norm_nonneg _) h).trans_eq (by ring)

theorem approximate_gram_inverse (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    ‖initialMatrix F a * U * (initialMatrix F a)ᵀ - projection (roundedInput F a) 1‖ ≤
      tol a / 16 := by
  let M := initialMatrix F a
  have h : ‖M‖ ≤ ((2:ℝ)^B)^3 := initialMatrix_norm F a hq hR hm hf
  change ‖M * U * Mᵀ - M * (initialGram F a)⁻¹ * Mᵀ‖ ≤ _
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  apply (l2_opNorm_mul _ _).trans
  rw [op_transpose]
  apply (mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul h hu (norm_nonneg _) (by positivity))) h (norm_nonneg _) (by
      have := tol_pos (a+6*B+4)
      positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 6 B,pow_mul]
  exact le_of_eq (by field_simp; ring)

/-- The first projection has a bits of accuracy after all three stages
of input rounding, approximate inversion, and final symmetric rounding. -/
theorem initial_accuracy (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hs : Uᵀ = U)
    (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    (initialProjection F a U)ᵀ = initialProjection F a U ∧
    ‖initialProjection F a U - projection F 1‖ ≤ tol a := by
  let E := Fin m ⊕ Fin q
  let M := initialMatrix F a
  let X := M * U * Mᵀ
  let Q := projection (roundedInput F a) 1
  have sym : Xᵀ = X := by
    rw [show X = M * U * Mᵀ from rfl,transpose_mul,transpose_mul,transpose_transpose,
      hs,Matrix.mul_assoc]
  have card : Fintype.card E ≤ 2*m := by
    simp only [E,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨hsym,rnd⟩ := round_projection a m X sym card
  refine ⟨hsym,?_⟩
  have tr (L N O : Matrix E E ℝ) : ‖L - O‖ ≤ ‖L - N‖ + ‖N - O‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (L-N) (N-O)
  have h₁ : ‖initialProjection F a U - X‖ ≤ tol a / 4 := rnd
  have h₂ : ‖X - Q‖ ≤ tol a / 16 := approximate_gram_inverse F a hq hR hm hf U hu
  have h₃ : ‖Q - projection F 1‖ ≤ tol a / 8 := roundedInput_error F a hq
  apply (tr _ X _).trans
  apply (add_le_add h₁ ((tr _ Q _).trans (add_le_add h₂ h₃))).trans
  linarith only [tol_pos a]

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionTrial
section
namespace XYSort.NormalSolve
open Projection TrialParams Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ}
def GramAccurate (ginv : GramInverse q) : Prop :=
  ∀ (i : ℕ) (X : Matrix (Fin q) (Fin q) ℝ), X.PosDef → ‖X‖ ≤ (2:ℝ)^i → ‖X⁻¹‖ ≤ (2:ℝ)^i →
    (ginv i X)ᵀ = ginv i X ∧ ‖ginv i X - X⁻¹‖ ≤ tol i

def Success (F : Fin m → Fin q → ℝ) (B : ℕ) (H : ℝ) (y : Fin q → ℤ) : Prop :=
  (∀ j, |(y j:ℝ)| ≤ ((2:ℝ)^B)^11+1) ∧
  ((univ.filter (fun i => (∑ j, F i j * (y j : ℝ)) < 1)).card : ℝ) ≤ m / (2*H)

variable (F : Fin m → Fin q → ℝ)
    {ginv : GramInverse q} {inv : Inverter m q}
theorem first_error (ga : GramAccurate ginv) (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hn : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B) (a : ℕ) :
    ‖first ginv F B a - projection F 1‖ ≤ tol a := by
  obtain ⟨pd,norm,inorm⟩ := initialGram_bounds F a hq hR hn hf
  have size : ((2:ℝ)^B)^6 ≤ (2:ℝ)^(a+6*B+4) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,acc⟩ := ga (a+6*B+4) _ pd (norm.trans size) (inorm.trans (one_le_pow₀ (by norm_num)))
  exact (initial_accuracy F a hq hR hn hf _ sym acc).2

theorem steps_spec (ia : Inverts inv) (hm : 0 < m) (hq : q ≤ m)
    (hH : 1 ≤ H) (bd : Bounds m q B H) {a : ℕ} (ha : 0 < a)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) {p : AugMatrix m q}
    (start : ‖p - projection F 1‖ ≤ tol (bits a (padded (trialLength m B H)))) :
    let T := trialLength m B H
    Trace (engineModel F hm hq hH bd.eta_pos bd.step hbits ia)
      (padded T) (none,1) (runSteps inv a T H p) ∧
    ‖last inv a T B H p - projection F (runSteps inv a T H p).2‖ ≤ tol (a+10*B) := by
  let M := engineModel F hm hq hH bd.eta_pos bd.step hbits ia
  let T := trialLength m B H
  have pos : Positive (1 : Vec m) := fun _ => zero_lt_one
  obtain ⟨bound,trace⟩ := execute_ok M (Nat.clog 2 T) none p 1 pos start
  rw [one_mul] at trace
  have prec := final_budget a (bd.pos.trans_le (padded_bounds bd.pos).1)
    (bd.bits.trans (padded_bounds bd.pos).1)
  have endErr := M.advance_ok pos bound (show 0 < a+10*B by omega) (start.trans (tol_anti prec))
  rw [one_mul] at endErr
  exact ⟨trace,endErr⟩

theorem trial_succeeds (ga : GramAccurate ginv) (ia : Inverts inv)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n)
    (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B) (v : Fin q → ℝ)
    (hv : ∀ j, |v j| ≤ (2:ℝ)^B) (feas : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ y, trial ginv inv F n B H = some y := by
  let a := 30*ell n
  let T := trialLength m B H
  let R := (2:ℝ)^B
  have bd := bounds hn hm hq hmn hB hH hHn
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hr : (m:ℝ) ≤ 2^B := by exact_mod_cast (show m ≤ 2^B by omega)
  have ha : 0 < a := Nat.mul_pos (by decide) ((show 0 < 2 by decide).trans_le (parameter_bounds (show 2 ≤ n by omega)).1)
  have hb := iteration_bits (by omega : 2 ≤ n) hmn hHn
  have start := first_error F ga hq bd.hR hr hf (bits a (padded T))
  obtain ⟨tr,_⟩ := steps_spec F ia hm hq hH bd ha hb start
  have time : 6 * Real.log R * (32 * H) < (padded T : ℝ) * eta m :=
    bd.time.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (padded_bounds bd.pos).1) bd.eta_pos.le)
  have data : TrialData F (padded T) a H (eta m) R :=
    ⟨hm,hq,hH,bd.eta_pos,bd.hR,bd.step,bd.size,bd.budget,time,hb,
      v,_,fun i => rfl,feas,hv,initial_bound F v R bd.size hf hv⟩
  let p := first ginv F B (bits a (padded T))
  let r := runSteps inv a T H p
  obtain ⟨_,cap,_,st,_,_⟩ := trace_stop (s:=r.1) (u:=r.2) ia data tr
  have hs : r.1.isSome := by rw [st]; rfl
  unfold trial
  dsimp only
  rw [if_pos hf]
  unfold attempt
  dsimp only
  rw [if_pos (show r.1.isSome ∧ ∀ i, r.2 i ≤ R^6 from ⟨hs,cap⟩)]
  exact ⟨_,rfl⟩

end
end XYSort.NormalSolve
end

-- Solutions.TraceCertificate
section
namespace XYSort.NormalSolve
open Projection
open scoped Matrix.Norms.L2Operator
theorem trace_certificate {m q a : ℕ} {H η : ℝ} {inv : Inverter m q}
    (F : Fin m → Fin q → ℝ) (hm : 0 < m) (hq : q ≤ m) (hH : 1 ≤ H) (hη : 0 < η)
    (hstep : 64 * η^2 * m ≤ 1) (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (acc : Inverts inv) (T : ℕ) {s : Option (AugMatrix m q)} {u : Vec m}
    (trace : Trace (engineModel F hm hq hH hη hstep hbits acc) T (none,1) (s,u)) :
    Positive u ∧ (∀ Z, s = some Z → Stop H a Z ∧ ‖Z - projection F u‖ ≤ tol a) := by
  obtain ⟨f,h0,hT,leg⟩ := trace
  have good (t : ℕ) (ht : t ≤ T) :
      Positive (f t).2 ∧ (∀ Z, (f t).1 = some Z →
        Stop H a Z ∧ ‖Z - projection F (f t).2‖ ≤ tol a) := by
    induction t with
    | zero => simp [h0,Positive]
    | succ t ih =>
      obtain ⟨hw,p,close,hd,next⟩ := leg t ht
      rw [next]
      refine ⟨hw.mul hd.positive,?_⟩
      change ∀ Z, (decideStep a H η (f t).1 p).1 = some Z →
        Stop H a Z ∧ ‖Z - projection F ((f t).2 * (decideStep a H η (f t).1 p).2)‖ ≤ tol a
      cases hs : (f t).1 with
      | some y =>
        simp only [decideStep,mul_one,Option.some.injEq]
        intro Z hz
        subst Z
        exact (ih (by omega)).2 y hs
      | none =>
        by_cases hp : Stop H a p
        · simp only [decideStep,if_pos hp,mul_one,Option.some.injEq]
          intro Z hz
          subst Z
          exact ⟨hp,close⟩
        · simp [decideStep,hp]
  have h := good T le_rfl
  rw [hT] at h
  exact h

end XYSort.NormalSolve
end

-- Solutions.SchurExact
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def X (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :=
  fromBlocks A C Cᵀ J

variable {A U : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J V : Matrix κ κ ℝ}
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_A (h : (X A C J).PosDef) : A.PosDef :=
  h.submatrix (Sum.inl_injective (β := κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_J (h : (X A C J).PosDef) : J.PosDef :=
  h.submatrix (Sum.inr_injective (α := ι))

theorem L_unit (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : IsUnit (L U C) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (U*C) 0 1
  have hw : W * L U C = 1 := by simp [W,L,fromBlocks_multiply]
  have hw' : L U C * W = 1 := by simp [W,L,fromBlocks_multiply]
  exact ⟨⟨_,W,hw',hw⟩,rfl⟩

theorem eliminate (h : (X A C J).PosDef) :
    X A C J * L A⁻¹ C = fromBlocks A 0 Cᵀ (Y C J A⁻¹) := by
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  simp [X,L,fromBlocks_multiply,Y,← Matrix.mul_assoc,hA,sub_eq_neg_add]

theorem diagonalize (h : (X A C J).PosDef) :
    (L A⁻¹ C)ᵀ * X A C J * L A⁻¹ C = middle A (Y C J A⁻¹) := by
  have hA := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  rw [Matrix.mul_assoc,eliminate h]
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,ht,Matrix.mul_assoc,hA]

theorem pos_Y (h : (X A C J).PosDef) : (Y C J A⁻¹).PosDef := by
  have hp := h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (L_unit A⁻¹ C))
  rw [conjTranspose_eq_transpose_of_trivial,diagonalize h] at hp
  exact hp.submatrix (Sum.inr_injective (α := ι))

/-- The displayed block inverse of Claim A.1. -/
theorem inverse_formula (h : (X A C J).PosDef) :
    (X A C J)⁻¹ = combine C A⁻¹ (Y C J A⁻¹)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [combine,← Matrix.mul_assoc,← Matrix.mul_assoc,eliminate h]
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have hV := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_Y h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,hA,hV,ht]

/-- The lower-right panel is the inverse Schur complement. -/
theorem inverse_22 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inr Sum.inr = (Y C J A⁻¹)⁻¹ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

end
end XYSort.Schur
end

-- Solutions.SchurBounds
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
private theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have h : ‖diagonal (fun _ : ι => (1:ℝ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact norm_one.le
  simpa using h

private theorem col_embed_norm (e : κ → ι) (he : Function.Injective e) :
    ‖(1 : Matrix ι ι ℝ).submatrix id e‖ ≤ 1 := by
  let Z := (1 : Matrix ι ι ℝ).submatrix id e
  have gram : Zᴴ * Z = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold Z
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul,submatrix_one _ he]
  have hh := l2_opNorm_conjTranspose_mul_self Z
  rw [gram] at hh
  change ‖Z‖ ≤ 1
  nlinarith [norm_one_le (ι := κ),sq_nonneg (‖Z‖-1)]

/-- Restricting the domain and codomain to coordinate subsets does not
increase the Euclidean operator norm, including for rectangular blocks. -/
theorem norm_submatrix_le (M : Matrix ι ι ℝ) {e : κ → ι} {f : τ → ι}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  let R := (1 : Matrix ι ι ℝ).submatrix id e
  let S := (1 : Matrix ι ι ℝ).submatrix id f
  have eq : Rᴴ * M * S = M.submatrix e f := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold R S
    rw [transpose_submatrix,transpose_one]
    have el : (1 : Matrix ι ι ℝ).submatrix e id * M = M.submatrix e id := by
      simpa using (submatrix_mul (1 : Matrix ι ι ℝ) M e id id Function.bijective_id).symm
    rw [el,← submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  have hr : ‖Rᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).le.trans (col_embed_norm e he)
  have hs : ‖S‖ ≤ 1 := col_embed_norm f hf
  rw [← eq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)))

local notation "op₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem inner_nonneg {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪op₂ A x, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,star_trivial]
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg x.ofLp

private theorem inner_symm {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : ⟪op₂ A y, x⟫ = ⟪op₂ A x, y⟫ := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM,ofLp_toEuclideanCLM,star_trivial,star_trivial,
    dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-- Norm monotonicity in the positive semidefinite order. The real
polarization inequality follows by testing positivity at x-y. -/
theorem norm_le_of_psd {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have bound (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      ⟪op₂ A x,x⟫ ≤ ‖B‖ := by
    have h := inner_nonneg hab x
    rw [map_sub,_root_.sub_apply,inner_sub_left,sub_nonneg] at h
    refine h.trans ((le_abs_self _).trans ?_)
    have hu := (op₂ B).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM,hx,mul_one] at hu
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rwa [hx,mul_one])
  rw [← l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  change ⟪op₂ A x,y⟫ ≤ ‖B‖
  have h := inner_nonneg ha (x-y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,inner_symm ha x y] at h
  linarith only [h,bound x hx,bound y hy]

variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ} {Λ : ℝ}
/-- The Schur complement is bounded above by the trailing principal block. -/
theorem norm_Y (h : (X A C J).PosDef) :
    ‖Y C J A⁻¹‖ ≤ ‖X A C J‖ := by
  have hj := norm_submatrix_le (X A C J) (Sum.inr_injective (α := ι)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inr Sum.inr = J by rfl] at hj
  refine (norm_le_of_psd (pos_Y h).posSemidef ?_).trans hj
  rw [Y,sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_A h).inv.posSemidef.conjTranspose_mul_mul_same C

/-- The extra term in the top-left block of the inverse is positive semidefinite. -/
theorem inverse_11 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inl Sum.inl =
      A⁻¹ + (A⁻¹*C) * (Y C J A⁻¹)⁻¹ * (A⁻¹*C)ᵀ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

/-- The inverse of the leading block is bounded above by the leading
block of the inverse. -/
theorem norm_A_inv (h : (X A C J).PosDef) :
    ‖A⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  have ha := norm_submatrix_le (X A C J)⁻¹
    (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  refine (norm_le_of_psd (pos_A h).inv.posSemidef ?_).trans ha
  rw [inverse_11 h,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_Y h).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹*C)

theorem norm_Y_inv (h : (X A C J).PosDef) :
    ‖(Y C J A⁻¹)⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  rw [← inverse_22 h]
  exact norm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Exact inheritance of the spectral bounds in Claim A.1 for both
recursive inputs, and a bound for the coupling block. -/
theorem recursive_bounds (h : (X A C J).PosDef)
    (hx : ‖X A C J‖ ≤ Λ) (hi : ‖(X A C J)⁻¹‖ ≤ Λ) :
    A.PosDef ∧ (Y C J A⁻¹).PosDef ∧
    ‖A‖ ≤ Λ ∧ ‖A⁻¹‖ ≤ Λ ∧ ‖Y C J A⁻¹‖ ≤ Λ ∧ ‖(Y C J A⁻¹)⁻¹‖ ≤ Λ ∧ ‖C‖ ≤ Λ := by
  have ha := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  rw [show (X A C J).submatrix Sum.inl Sum.inl = A by rfl] at ha
  have hc := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inl Sum.inr = C by rfl] at hc
  exact ⟨pos_A h,pos_Y h,ha.trans hx,(norm_A_inv h).trans hi,
    (norm_Y h).trans hx,(norm_Y_inv h).trans hi,hc.trans hx⟩

end
end XYSort.Schur
end

-- Solutions.SchurFactors
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U U' : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {V V' : Matrix κ κ ℝ}
variable {Λ r e₁ e₂ γ : ℝ}
private def euc {α : Type} (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

omit [DecidableEq ι] [DecidableEq κ] in
private lemma split_norm (x : ι ⊕ κ → ℝ) :
    ‖euc x‖ ^ 2 = ‖euc (x ∘ Sum.inl)‖ ^ 2 + ‖euc (x ∘ Sum.inr)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private lemma block_apply_le (h : ‖C‖ ≤ r) (x : κ → ℝ) :
    ‖euc (C *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2 := by
  have hr := (norm_nonneg _).trans h
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr
  exact (l2_opNorm_mulVec C (euc x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma blocks_norm_le {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖euc (A *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  exact h x.ofLp

theorem norm_middle_le (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) :
    ‖middle U V‖ ≤ r := by
  apply blocks_norm_le ((norm_nonneg U).trans hU)
  intro x
  rw [middle, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    split_norm, split_norm x, mul_add]
  exact add_le_add (block_apply_le hU _) (block_apply_le hV _)

private lemma norm_upper_le (C : Matrix ι κ ℝ) :
    ‖fromBlocks (0 : Matrix ι ι ℝ) C 0 (0 : Matrix κ κ ℝ)‖ ≤ ‖C‖ := by
  apply blocks_norm_le (norm_nonneg _)
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, zero_add, zero_add,
    split_norm, split_norm x, mul_add]
  have h : euc (0 : κ → ℝ) = 0 := WithLp.toLp_zero 2
  change ‖euc (C *ᵥ (x ∘ Sum.inr))‖ ^ 2 + ‖euc (0 : κ → ℝ)‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (block_apply_le (le_refl ‖C‖) _).trans (le_add_of_nonneg_left (by positivity))

theorem norm_middle_sub_le (hU : ‖U' - U‖ ≤ e₁) (hV : ‖V' - V‖ ≤ e₂) :
    ‖middle U' V' - middle U V‖ ≤ e₁ + e₂ := by
  have eq : middle U' V' - middle U V = middle (U' - U) (V' - V) := by
    simp only [middle,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero]
  rw [eq]
  exact norm_middle_le (hU.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hV)))
    (hV.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hU)))

private lemma identity_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_one, Matrix.one_mul] at eq
  nlinarith [sq_nonneg (‖(1 : Matrix ι ι ℝ)‖ - 1)]

theorem norm_L_le (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ 2 * Λ) (hC : ‖C‖ ≤ Λ) :
    ‖L U C‖ ≤ 3 * Λ ^ 2 := by
  have eq : L U C =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) +
        fromBlocks (0 : Matrix ι ι ℝ) (-(U*C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp [L]
  rw [eq]
  apply (norm_add_le _ _).trans
  have h : ‖U*C‖ ≤ 2 * Λ * Λ :=
    (l2_opNorm_mul U C).trans (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))
  have h' := norm_upper_le (-(U*C))
  rw [norm_neg] at h'
  exact (add_le_add identity_le (h'.trans h)).trans (by nlinarith)

theorem norm_L_sub_le (hU : ‖U' - U‖ ≤ e₁) (hC : ‖C‖ ≤ Λ) :
    ‖L U' C - L U C‖ ≤ Λ * e₁ := by
  have eq : L U' C - L U C =
      fromBlocks (0 : Matrix ι ι ℝ) (-((U' - U) * C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [Matrix.sub_mul]
    simp [L,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_comm]
  rw [eq, mul_comm Λ]
  apply (norm_upper_le _).trans
  rw [norm_neg]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))

private lemma transposed_norm (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma mul_norm {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma change_factors {A B A' B' : Matrix ι ι ℝ} {a b u v : ℝ}
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (dA : ‖A' - A‖ ≤ u) (dB : ‖B' - B‖ ≤ v) :
    ‖A' * B' * A'ᵀ - A * B * Aᵀ‖ ≤ u*b*a + a*v*a + a*b*u := by
  have step : A' * B' * A'ᵀ - A * B * Aᵀ =
      ((A' - A) * B' * A'ᵀ + A * (B' - B) * A'ᵀ) + A * B * (A'ᵀ - Aᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have tA' : ‖A'ᵀ‖ ≤ a := (transposed_norm _).trans_le hA'
  have tΔ : ‖A'ᵀ - Aᵀ‖ ≤ u := by rw [← transpose_sub, transposed_norm]; exact dA
  rw [step]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mul_norm (mul_norm hA hB) tΔ))
  exact (norm_add_le _ _).trans
    (add_le_add (mul_norm (mul_norm dA hB') tA') (mul_norm (mul_norm hA dB) tA'))

/-- Error before the last rounding, allowing the second inverse to inherit
the perturbation of its input Schur complement. -/
theorem combine_error (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ Λ) (hV : ‖V‖ ≤ Λ) (hC : ‖C‖ ≤ Λ)
    (h₁ : ‖U' - U‖ ≤ e₁) (h₂ : ‖V' - V‖ ≤ e₂ + Λ^2 * (Λ^2 * e₁ + γ))
    (s₁ : e₁ ≤ Λ) (s₂ : e₂ + Λ^2 * (Λ^2 * e₁ + γ) ≤ Λ) :
    ‖combine C U' V' - combine C U V‖ ≤
      12 * Λ^4 * e₁ + 9 * Λ^4 * (e₁ + e₂ + Λ^2 * (Λ^2 * e₁ + γ)) := by
  have u : ‖U‖ ≤ 2 * Λ := by linarith
  have v : ‖V‖ ≤ 2 * Λ := by linarith
  have u' : ‖U'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add U' U, hU, h₁, s₁]
  have v' : ‖V'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add V' V, hV, h₂, s₂]
  exact (change_factors (norm_L_le hΛ u hC) (norm_L_le hΛ u' hC)
    (norm_middle_le u v) (norm_middle_le u' v') (norm_L_sub_le h₁ hC)
    (norm_middle_sub_le h₁ h₂)).trans (le_of_eq (by ring))

end
end XYSort.Schur
end

-- Solutions.SchurPerturb
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Matrix ι κ ℝ} {U U' : Matrix ι ι ℝ}
    {J Z W V' : Matrix κ κ ℝ} {s Λ e₁ e₂ γ : ℝ}
local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
/-- The first inversion contributes two factors of the off-diagonal block.
Rounding the second input adds γ. -/
theorem input_error (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁)
    (hr : ‖W - Y C J U'‖ ≤ γ) : ‖W - Y C J U‖ ≤ Λ^2*e₁ + γ := by
  have hCt : ‖Cᵀ‖ ≤ Λ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hC
  have hl := (norm_nonneg _).trans hC
  have hu := (norm_nonneg _).trans hU
  have diff : Y C J U' - Y C J U = Cᵀ * (U-U') * C := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_cancel_left]
  have hdiff : ‖Y C J U' - Y C J U‖ ≤ Λ^2*e₁ := by
    rw [diff]
    have h₁ : ‖Cᵀ * (U-U')‖ ≤ Λ*e₁ := (l2_opNorm_mul _ _).trans
      (mul_le_mul hCt ((norm_sub_rev _ _).le.trans hU) (norm_nonneg _) hl)
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul h₁ hC (norm_nonneg _) (mul_nonneg hl hu)).trans_eq
      (by ring))
  rw [← sub_add_sub_cancel W (Y C J U') (Y C J U),add_comm (Λ^2*e₁)]
  exact (norm_add_le _ _).trans (add_le_add hr hdiff)

/-- Specialize the input estimate to b-bit entrywise dyadic rounding.
Using the same rounding rule on both halves preserves symmetry. -/
theorem rounded_input (b : ℕ) {k : ℕ} (hk : Fintype.card κ ≤ k)
    (hJ : Jᵀ = J) (hsym : U'ᵀ = U') (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁) :
    let W := Projection.roundMatrix b (Y C J U')
    Wᵀ = W ∧ ‖W - Y C J U‖ ≤ Λ^2*e₁ + (k:ℝ)/2^b := by
  have h : (Y C J U')ᵀ = Y C J U' := by
    rw [Y,transpose_sub,hJ,transpose_mul,transpose_mul,hsym,transpose_transpose,Matrix.mul_assoc]
  exact ⟨Projection.roundMatrix_symm b h,
    input_error hC hU (Projection.roundMatrix_error b _ hk hk)⟩

private theorem quadratic_upper (hz : ‖Z‖ ≤ s) (x : EuclideanSpace ℝ κ) :
    ⟪x, T Z x⟫ ≤ s * ‖x‖^2 := by
  have h := (T Z).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have le := h.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left le (norm_nonneg x)).trans_eq (by ring))

/-- Test positivity on s x − Z⁻¹x to deduce a lower bound on the quadratic
form directly from the inverse norm. -/
theorem quadratic_lower (hs : 0 < s) (hZ : Z.PosDef) (hi : ‖Z⁻¹‖ ≤ s)
    (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ s * ⟪x, T Z x⟫ := by
  let y := T Z⁻¹ x
  have hzy : T Z y = x := by
    unfold y
    rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv Z ((isUnit_iff_isUnit_det _).mp hZ.isUnit),
      map_one,one_apply_eq_self]
  have hmove : ⟪y, T Z x⟫ = ‖x‖^2 := by
    have h := ContinuousLinearMap.adjoint_inner_right (T Z) y x
    rwa [← ContinuousLinearMap.star_eq_adjoint,← map_star,star_eq_conjTranspose,
      hZ.isHermitian.eq,hzy,real_inner_self_eq_norm_sq] at h
  have hnonneg (z : EuclideanSpace ℝ κ) : 0 ≤ ⟪z, T Z z⟫ := by
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hZ.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have h := hnonneg (s • x - y)
  rw [map_sub,map_smul,hzy] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hmove,real_inner_self_eq_norm_sq] at h
  have he : ⟪y,x⟫ ≤ s*‖x‖^2 := (real_inner_comm x y).le.trans (quadratic_upper hi x)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,he]

private theorem pos_of_quadratic (hs : 0 < s) (hw : Wᵀ = W)
    (h : ∀ x : EuclideanSpace ℝ κ, ‖x‖^2 ≤ s * ⟪x,T W x⟫) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ s := by
  have hW : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hw) ?_
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
    have hpos := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (h x)
    have he := pos_of_mul_pos_right hpos hs.le
    rw [inner_toEuclideanCLM] at he
    simpa only [star_trivial] using he
  refine ⟨hW,?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le ?_
  intro x
  by_cases hz : T W⁻¹ x = 0
  · rw [hz,norm_zero]
    positivity
  have hq := h (T W⁻¹ x)
  rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW.isUnit),
    map_one,one_apply_eq_self] at hq
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖T W⁻¹ x‖^2 := (sq _).symm
    _ ≤ _ := hq
    _ ≤ s * (‖T W⁻¹ x‖ * ‖x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le
    _ = _ := by ring

/-- The next level doubles the allowed norm and inverse norm. This amount
of slack preserves positive definiteness of the rounded Schur complement. -/
theorem perturb_bounds (hs : 1 ≤ s) (hl : 2*s ≤ Λ) (hZ : Z.PosDef)
    (hz : ‖Z‖ ≤ s) (hi : ‖Z⁻¹‖ ≤ s) (hw : Wᵀ = W) (he : ‖W-Z‖ ≤ 1/(2*Λ)) :
    W.PosDef ∧ ‖W‖ ≤ 2*s ∧ ‖W⁻¹‖ ≤ 2*s := by
  have sp : 0 < s := by linarith
  have h2 : 0 < 2*s := by positivity
  have hsmall : ‖W-Z‖ ≤ 1/(2*s) :=
    he.trans (one_div_le_one_div_of_le h2 (by linarith))
  have q (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ 2*s * ⟪x,T W x⟫ := by
    have hlo := quadratic_lower sp hZ hi x
    have hup := quadratic_upper ((norm_sub_rev Z W).le.trans hsmall) x
    rw [map_sub,_root_.sub_apply,inner_sub_right] at hup
    have hp := mul_le_mul_of_nonneg_left hup h2.le
    rw [← mul_assoc (2*s) (1/(2*s)),mul_one_div,div_self h2.ne',one_mul] at hp
    linarith only [hp,hlo]
  obtain ⟨hp,hwi⟩ := pos_of_quadratic h2 hw q
  have he1 : 1/(2*s) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq (by simp)
  exact ⟨hp,(norm_le_norm_sub_add W Z).trans (by linarith),hwi⟩

/-- Error in the second inverse relative to the exact Schur complement,
including the recursive error measured on the perturbed input. -/
theorem second_error (hZ : Z.PosDef) (hW : W.PosDef)
    (hz : ‖Z⁻¹‖ ≤ Λ) (hw : ‖W⁻¹‖ ≤ Λ)
    (he : ‖W-Z‖ ≤ Λ^2*e₁+γ) (hv : ‖V' - W⁻¹‖ ≤ e₂) :
    ‖V' - Z⁻¹‖ ≤ e₂ + Λ^2*(Λ^2*e₁+γ) := by
  rw [← sub_add_sub_cancel V' W⁻¹ Z⁻¹]
  apply (norm_add_le _ _).trans
  refine add_le_add hv ?_
  rw [Matrix.inv_sub_inv (iff_of_true hW.isUnit hZ.isUnit)]
  have hp := (norm_nonneg _).trans hw
  have hd := (norm_nonneg _).trans he
  have h₁ : ‖W⁻¹ * (Z-W)‖ ≤ Λ*(Λ^2*e₁+γ) :=
    (norm_mul_le _ _).trans (mul_le_mul hw ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) hp)
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hp hd)).trans_eq
    (by ring))

end XYSort.Schur
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
def scale (h g : ℕ) := (2:ℝ)^(h+g+1)

theorem dyadic_size (d a h input : ℕ) :
    input ≤ dyadicBits d a h input ∧
    dyadicBits d a h input ≤ input + 16*(a+h+1)*(depth d+1)^2 := by
  let g := depth d
  have hreq : requiredBits a h g ≤ 16*(a+h+1)*(g+1)^2 := by
    calc
      _ ≤ requiredBits a h g +
          (16*a*g^2+32*a*g+15*a+16*h*g^2+24*h*g+12*h+8*g^2+11*g+8) := Nat.le_add_right _ _
      _ = _ := by unfold requiredBits; ring
  exact ⟨le_max_left _ _,max_le (Nat.le_add_right _ _) (hreq.trans (Nat.le_add_left _ _))⟩

theorem scale_one (h g : ℕ) : 1 ≤ scale h g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem rounding_bits {d a h g b : ℕ} (hd : d ≤ 2^g) (hb : requiredBits a h g ≤ b) :
    budget (scale h g) (gamma d b) g ≤ 1/(2^(a+4)*(scale h g)^4) := by
  let t := h+g+1
  have aux : 3*K (scale h g) ≤ (2:ℝ)^(8+8*t) := by
    rw [pow_add,Nat.mul_comm 8 t,pow_mul]
    change 3*(64*((2:ℝ)^t)^8) ≤ _
    exact (show 3*(64*((2:ℝ)^t)^8) = 192*((2:ℝ)^t)^8 by ring).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have count : (d:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hd
  have powB : 2^(a+4)*(scale h g)^4 * (2:ℝ)^g * ((2:ℝ)^(8+8*t))^g ≤ 2^b := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
    unfold requiredBits scale t
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.mul_comm 4 (h+g+1)]
  have hpow := pow_le_pow_left₀ (by unfold K; positivity : 0 ≤ 3*K (scale h g)) aux g
  have pos : 0 < scale h g := lt_of_lt_of_le zero_lt_one (scale_one h g)
  rw [budget,gamma,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 2^(a+4)*(scale h g)^4 * (d:ℝ) * (3*K (scale h g))^g := by ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left count (by positivity)) hpow
      (by unfold K; positivity) (by positivity)).trans powB

theorem dyadic_safe (d a h input : ℕ) :
    Safe (scale h (depth d)) (gamma d (dyadicBits d a h input)) a (depth d) :=
  ⟨scale_one _ _,by unfold gamma; positivity,
    rounding_bits (Nat.le_pow_clog (by decide) _) (le_max_right _ _)⟩

variable {Λ γ e₁ e₂ : ℝ} {a g r j : ℕ}
theorem budget_mono (hl : 1 ≤ Λ) (hg : 0 ≤ γ) : Monotone (budget Λ γ) := by
  have h : 1 ≤ 3*K Λ := by unfold K; linarith only [one_le_pow₀ (n:=8) hl]
  exact fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hle) hg

theorem leaf_bound (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (r : ℕ) : γ ≤ budget Λ γ r := by
  simpa [budget] using budget_mono hl hg (Nat.zero_le r)

theorem root_bound (safe : Safe Λ γ a g) : budget Λ γ g ≤ 1/2^a := by
  apply safe.cap.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right a 4)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one))

theorem Safe.small (safe : Safe Λ γ a g) (hr : r ≤ g) :
    budget Λ γ r ≤ 1/(16*Λ^4) := by
  apply ((budget_mono safe.one safe.nonneg hr).trans safe.cap).trans
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((show (16:ℝ) = 2^4 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (by positivity)

/-- The computed Schur complement stays inside the next level's window. -/
theorem perturbation (safe : Safe Λ γ a g) (hr : r ≤ g) (h₁ : e₁ ≤ budget Λ γ r) :
    Λ^2*e₁ + γ ≤ 1/(2*Λ) := by
  have cap := safe.small hr
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  calc
    _ ≤ Λ^2 * (1/(16*Λ^4)) + 1/(16*Λ^4) := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.trans cap) (sq_nonneg _))
      ((leaf_bound safe.one safe.nonneg _).trans cap)
    _ = (Λ^2 + 1)/(16*Λ^4) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_right₀ safe.one (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ safe.one (show 1 ≤ 4 by decide),show 0 ≤ Λ^4 by positivity]

/-- Both approximate diagonal blocks stay below 2Λ, including the error
from inverting the perturbed matrix in the second recursive call. -/
theorem factor_bounds (safe : Safe Λ γ a g) (hr : r ≤ g)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    e₁ ≤ Λ ∧ e₂ + Λ^2*(Λ^2*e₁+γ) ≤ Λ := by
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  have small : budget Λ γ r ≤ 1/16 := by
    apply (safe.small hr).trans
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ safe.one))
  have hpert := mul_le_mul_of_nonneg_left (perturbation safe hr h₁) (sq_nonneg Λ)
  rw [show Λ^2*(1/(2*Λ)) = Λ/2 by field_simp] at hpert
  constructor <;> linarith only [small,h₁,h₂,hpert,safe.one]

/-- Collect the changes to the three factors, plus the final rounding.
All coefficients are bounded by 64Λ⁸. -/
theorem merge_error (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (n₁ : 0 ≤ e₁) (n₂ : 0 ≤ e₂) :
    12*Λ^4*e₁ + 9*Λ^4*(e₁+e₂+Λ^2*(Λ^2*e₁+γ)) + γ ≤ K Λ*(e₁+e₂+γ) := by
  have a : Λ^4 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have b : Λ^6 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have c : 1 ≤ Λ^8 := one_le_pow₀ hl
  have first : 21*Λ^4 + 9*Λ^8 ≤ K Λ := by unfold K; linarith only [a,c]
  have second : 9*Λ^4 ≤ K Λ := by unfold K; linarith only [a,c]
  have round : 9*Λ^6+1 ≤ K Λ := by unfold K; linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_right first n₁,
    mul_le_mul_of_nonneg_right second n₂,mul_le_mul_of_nonneg_right round hg]

theorem merge_budget (hl : 1 ≤ Λ) (hg : 0 ≤ γ)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    K Λ*(e₁+e₂+γ) ≤ budget Λ γ (r+1) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂)
    (leaf_bound hl hg r)) (show 0 ≤ K Λ by unfold K; positivity)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end XYSort.Schur
end

-- Solutions.SchurStep
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}
theorem leaf_bound_matrix (b : ℕ) (h : A.PosDef) (hd : Fintype.card ι ≤ d)
    (safe : Safe Λ (gamma d b) a g) (r : ℕ) :
    let Q := roundMatrix b A⁻¹
    Qᵀ = Q ∧ ‖Q - A⁻¹‖ ≤ budget Λ (gamma d b) r := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq
  exact ⟨roundMatrix_symm b hsym, (roundMatrix_error b A⁻¹ hd hd).trans
    (leaf_bound safe.one safe.nonneg r)⟩

theorem combine_symm (C : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = V) : (combine C U V)ᵀ = combine C U V := by
  have hm : (middle U V)ᵀ = middle U V := by
    simp [middle, fromBlocks_transpose, hU, hV]
  rw [combine, transpose_mul, transpose_mul, transpose_transpose, hm, Matrix.mul_assoc]

/-- If each child is correct in the next spectral window, the parent is
correct in its own window. The second guarantee is applied to the rounded
input actually passed to that call. -/
theorem step_bound (hX : (X A C J).PosDef) (hn : ‖X A C J‖ ≤ s)
    (hi : ‖(X A C J)⁻¹‖ ≤ s) (hs : 1 ≤ s) (hl : 2*s ≤ Λ)
    (hd : Fintype.card (ι ⊕ κ) ≤ d) (safe : Safe Λ (gamma d b) a g) (hr : r+1 ≤ g)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (h₁ : ∀ W : Matrix ι ι ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₁ W)ᵀ = solve₁ W ∧ ‖solve₁ W - W⁻¹‖ ≤ budget Λ (gamma d b) r)
    (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ)
    (h₂ : ∀ W : Matrix κ κ ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₂ W)ᵀ = solve₂ W ∧ ‖solve₂ W - W⁻¹‖ ≤ budget Λ (gamma d b) r) :
    let Q := step b A C J solve₁ solve₂
    Qᵀ = Q ∧ ‖Q - (X A C J)⁻¹‖ ≤ budget Λ (gamma d b) (r+1) := by
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  let V := solve₂ W
  have sle : s ≤ 2*s := by linarith
  have sl := sle.trans hl
  have hr' : r ≤ g := Nat.le_of_succ_le hr
  have hk : Fintype.card κ ≤ d := (Fintype.card_le_of_injective
    (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective).trans hd
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds hX hn hi
  obtain ⟨su, eu⟩ := h₁ A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J hX).isHermitian.eq
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans sl) eu
  obtain ⟨pw, nw, iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  obtain ⟨sv, ev⟩ := h₂ W pw nw iw
  have ev' := second_error py pw (iy.trans sl) (iw.trans hl) ew ev
  obtain ⟨s₁, s₂⟩ := factor_bounds safe hr' le_rfl le_rfl
  have err := combine_error safe.one (ia.trans sl) (iy.trans sl) (nc.trans sl) eu ev' s₁ s₂
  have bp := safe.nonneg.trans (leaf_bound safe.one safe.nonneg r)
  have tot := (merge_error safe.one safe.nonneg bp bp).trans
    (merge_budget safe.one safe.nonneg le_rfl le_rfl)
  refine ⟨roundMatrix_symm b (combine_symm C su sv), ?_⟩
  change ‖roundMatrix b (combine C U V) - (X A C J)⁻¹‖ ≤ _
  rw [inverse_formula hX, ← sub_add_sub_cancel _ (combine C U V), add_comm]
  exact (norm_add_le _ _).trans ((add_le_add err (roundMatrix_error b _ hd hd)).trans tot)

end XYSort.Schur
end

-- Solutions.SchurDivide
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem halves_card (n : ℕ) : Fintype.card (Halves n) = n :=
  (Fintype.card_congr (splitIndex n)).symm.trans (Fintype.card_fin _)

theorem scalar_eq (b : ℕ) {n : ℕ} (hn : n ≤ 1) (M : Square n) :
    scalar b M = roundMatrix b M⁻¹ := by
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  rw [inv_subsingleton]
  simp only [Ring.inverse_eq_inv,scalar]

theorem split_symm {ι κ : Type} {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (h : M.PosDef) :
    X M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ = M := by
  have sym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have eq : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    ext i j
    exact congrArg (fun N => N (Sum.inr i) (Sum.inl j)) sym
  rw [X,eq,fromBlocks_toBlocks]

end
end XYSort.Schur
end

-- Solutions.SchurReindex
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} (e : I ≃ J) (X : Matrix I I ℝ)
theorem reindex_pos (h : X.PosDef) : (Matrix.reindex e e X).PosDef :=
  h.submatrix e.symm.injective

theorem reindex_back_symm (Y : Matrix J J ℝ) (h : Yᵀ = Y) :
    (Matrix.reindex e.symm e.symm Y)ᵀ = Matrix.reindex e.symm e.symm Y :=
  Matrix.IsSymm.reindex h e.symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem reindex_inv : (Matrix.reindex e e X)⁻¹ = Matrix.reindex e e X⁻¹ :=
  Matrix.inv_reindex e e X

omit [DecidableEq I] [DecidableEq J] in
private theorem norm_perm (x : J → ℝ) :
    ‖(WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℝ I)‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun j => ‖x j‖^2)

private theorem reindex_le : ‖Matrix.reindex e e X‖ ≤ ‖X‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(WithLp.toLp 2 (Matrix.reindex e e X *ᵥ x.ofLp) : EuclideanSpace ℝ J)‖ ≤ ‖X‖ * ‖x‖
  rw [reindex_apply,submatrix_mulVec_equiv,Equiv.symm_symm,norm_perm e.symm]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := norm_perm e x.ofLp
  exact (Matrix.l2_opNorm_mulVec X y).trans_eq (congrArg (‖X‖ * ·) hy)

theorem reindex_norm : ‖Matrix.reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_le e X) ?_
  have h := reindex_le e.symm (Matrix.reindex e e X)
  rwa [← Matrix.reindex_symm,Equiv.symm_apply_apply] at h

/-- Transporting an approximate inverse back to the original index type
does not change its error. -/
theorem reindex_error (Y : Matrix J J ℝ) :
    ‖Matrix.reindex e.symm e.symm Y - X⁻¹‖ = ‖Y - (Matrix.reindex e e X)⁻¹‖ := by
  rw [← reindex_norm e (Matrix.reindex e.symm e.symm Y - X⁻¹),reindex_inv]
  change ‖reindexLinearEquiv ℝ ℝ e e (Matrix.reindex e.symm e.symm Y - X⁻¹)‖ = _
  rw [map_sub,coe_reindexLinearEquiv,
    ← Matrix.reindex_symm,Equiv.apply_symm_apply]

end XYSort.Schur
end

-- Solutions.SchurRecursion
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g h n r : ℕ} {Λ s : ℝ}
/-- Induction invariant of Claim A.1. The spectral bound doubles on
descent. The error budget grows by a factor 3K on ascent. -/
theorem recurse_bound (safe : Safe Λ (gamma d b) a g)
    (hr : r ≤ g) (hd : n ≤ d) (size : n ≤ 2^r) (hs : 1 ≤ s)
    (room : (2:ℝ)^r*s ≤ Λ) (M : Square n) (pd : M.PosDef)
    (norm : ‖M‖ ≤ s) (inv : ‖M⁻¹‖ ≤ s) :
    let Q := recurse b r n M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ budget Λ (gamma d b) r := by
  induction r generalizing n s with
  | zero =>
    have hn : n ≤ 1 := size
    rw [recurse,scalar_eq b hn]
    exact leaf_bound_matrix b pd (by simpa using hd) safe 0
  | succ r ih =>
    rw [recurse]
    split
    · rename_i hn
      rw [scalar_eq b hn]
      exact leaf_bound_matrix b pd (by simpa using hd) safe (r+1)
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    have pdW : W.PosDef := reindex_pos e M pd
    have eq : X A C J = W := split_symm pdW
    have pn : (X A C J).PosDef := eq.symm ▸ pdW
    have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e M).trans_le norm
    have ni : ‖(X A C J)⁻¹‖ ≤ s := by
      rw [eq]
      unfold W
      rw [reindex_inv,reindex_norm]
      exact inv
    have two : (2:ℝ) ≤ 2^(r+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
    have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
    have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
    have hcard : Fintype.card (Halves n) ≤ d := (halves_card n).trans_le hd
    rw [pow_succ] at size
    have first := ih (n:=n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    have second := ih (n:=n-n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    let Q := step b A C J (recurse b r (n/2)) (recurse b r (n-n/2))
    obtain ⟨sym,err⟩ := step_bound pn nn ni hs hl hcard safe hr
      (recurse b r (n/2)) first (recurse b r (n-n/2)) second
    rw [eq] at err
    exact ⟨reindex_back_symm e Q sym,(reindex_error e M Q).trans_le err⟩

/-- Numerical conclusion of Claim A.1 with no assumption about intermediate
matrices. The recursion only uses scalar reciprocals at leaves, exact block
operations at interior nodes and rounding to one common grid. -/
theorem solve_bound (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := solve a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have safe := dyadic_safe d a h input
  have room : (2:ℝ)^(depth d) * 2^h ≤ scale h (depth d) := by
    rw [← pow_add,scale]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,err⟩ := recurse_bound safe le_rfl le_rfl (Nat.le_pow_clog (by decide) _)
    (one_le_pow₀ (by norm_num)) room M pd norm inv
  exact ⟨sym,err.trans (root_bound safe)⟩

end
end XYSort.Schur
end

-- Solutions.SchurGeneral
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} {d : ℕ} (e : ι ≃ Fin d) (a h input : ℕ) (M : Matrix ι ι ℝ)
variable [Fintype ι] [DecidableEq ι]
theorem inverseApprox_bound (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := inverseApprox e a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have hi : ‖(reindex e e M)⁻¹‖ ≤ (2:ℝ)^h := by rw [reindex_inv,reindex_norm]; exact inv
  obtain ⟨sym,bound⟩ := solve_bound a h input _ (reindex_pos e M pd)
    ((reindex_norm e M).trans_le norm) hi
  exact ⟨reindex_back_symm e _ sym,(reindex_error e M _).trans_le bound⟩

end
end XYSort.Schur
end

-- Solutions.RecursiveTrial
section
namespace XYSort.NormalSolve
open TrialParams Projection Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ} {F : Fin m → Fin q → ℝ}
theorem trial_sound {ginv : GramInverse q} {inv : Inverter m q}
    (ga : GramAccurate ginv) (ia : Inverts inv)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n)
    {y : Fin q → ℤ} (result : trial ginv inv F n B H = some y) :
    Success F B H y := by
  let a := 30*ell n
  let T := trialLength m B H
  let R := (2:ℝ)^B
  let p := first ginv F B (bits a (padded T))
  let r := runSteps inv a T H p
  let Q := last inv a T B H p
  let test := r.1.isSome ∧ ∀ i, r.2 i ≤ R^6
  change (if ∀ i j, |F i j| ≤ R then attempt inv a T B H p else none) = some y at result
  split at result
  case isFalse => contradiction
  rename_i hf
  change (if r.1.isSome ∧ ∀ i, r.2 i ≤ R^6 then some (roundedAnswer B Q) else none) = some y at result
  split at result
  case isFalse => contradiction
  rename_i ok
  obtain ⟨isSome,cap⟩ := ok
  have bd := bounds hn hm hq hmn hB hH hHn
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hr : (m:ℝ) ≤ 2^B := by exact_mod_cast (show m ≤ 2^B by omega)
  have ha : 0 < a := Nat.mul_pos (by decide)
    ((show 0 < 2 by decide).trans_le (parameter_bounds (show 2 ≤ n by omega)).1)
  have hb := iteration_bits (by omega : 2 ≤ n) hmn hHn
  have start := first_error F ga hq bd.hR hr hf (bits a (padded T))
  obtain ⟨tr,finishErr⟩ := steps_spec F ia hm hq hH bd ha hb start
  obtain ⟨pos,cert⟩ := trace_certificate F hm hq hH bd.eta_pos bd.step hb ia
    (padded T) (s:=r.1) (u:=r.2) tr
  obtain ⟨Z,hZ⟩ := Option.isSome_iff_exists.mp isSome
  obtain ⟨stop,close⟩ := cert Z hZ
  obtain ⟨z,eq,sz,correct⟩ := final_output F r.2 H R hH bd.hR rfl hb close stop pos cap
    (Q:=Q) finishErr bd.hq hf bd.hmR
  have e : z = y := (show z = roundedAnswer B Q from funext eq).trans (Option.some.inj result)
  exact e ▸ (show Success F B H z from ⟨sz,correct⟩)

end
end XYSort.NormalSolve
end

-- Solutions.DoublingSolver
section
namespace XYSort.NormalSolve
open Finset Filter
noncomputable section
variable {m q n : ℕ} {H : ℝ}
theorem guess_start (n k : ℕ) : ell n ≤ guess n k :=
  Nat.le_mul_of_pos_right _ (by positivity)

end
end XYSort.NormalSolve
end

-- Solutions.MinorWitness
section
namespace XYSort
open Matrix Finset
variable {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
theorem minor_witness (bound : MinorBound F D)
    (feas : ∃ v : Fin q → ℝ, ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ v : Fin q → ℝ, (∀ j, |v j| ≤ (q:ℝ)*D) ∧ ∀ i, 1 ≤ ∑ j, F i j * v j := by
  obtain ⟨v,hv⟩ := feas
  obtain ⟨r,c,rq,hc,⟨w,hw⟩,span⟩ := independent_columns F v hv
  obtain ⟨u,f,hf,ok,tight,det⟩ := tight_rows (fun i j => F i (c j)) w hw span
  have nz : 0 ≤ D := zero_le_one.trans bound.1
  have small := cofactor_bound bound f c hf hc det u tight
  obtain ⟨x,hx,eq⟩ := pad_columns F c hc u (by positivity : 0 ≤ (r:ℝ)*D) small
  exact ⟨x,fun j => (hx j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rq) nz),
    fun i => (ok i).trans_eq (eq i).symm⟩

namespace NormalSolve
variable {n : ℕ} {H : ℝ}
theorem minorBits_iff (n t : ℕ) (D : ℝ) :
    minorBits n D ≤ ell n + t ↔ D ≤ 2^t := by
  rw [minorBits,Nat.add_le_add_iff_left,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp

theorem minor_budget (bound : MinorBound F D) (hq : q ≤ n) :
    D ≤ 2^(minorBits n D) ∧ (q:ℝ)*D ≤ 2^(minorBits n D) := by
  have a : (q:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast ((show q ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n)))
  have b : D ≤ 2^(Nat.clog 2 ⌈D⌉₊) := by
    exact (minorBits_iff n _ D).mp le_rfl
  rw [minorBits,pow_add]
  refine ⟨b.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),?_⟩
  exact mul_le_mul a b (zero_le_one.trans bound.1) (by positivity)

end NormalSolve
end XYSort
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

end XYSort.RAM.Request
end

-- Solutions.BlockDrawData
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M t : ℕ} {F : Family M} {U : Program} {s z y : Data}
theorem bounds_q (hn : 32 ≤ n) (b : Bounds n F) (i : Fin F.ℓ) :
    F.q i ≤ n^2 ∧ F.q i * Hpar n ≤ n^2 ∧ count n F i ≤ n^2 := by
  have h : count n F i ≤ n^2 := by have := b.endpos i; have := cap_bound n;omega
  have hp : 0 < Hpar n := (rootCeil_bounds (by omega) (by decide : 8≤1000)).1
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have le : F.q i * Hpar n ≤ n^2 := (Nat.le_mul_of_pos_right _ (pow_pos he 2)).trans h
  exact ⟨(Nat.le_mul_of_pos_right _ hp).trans le,le,h⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem installList_props (M : Mat R ℤ) (is : List (Fin R × Fin R)) :
    ClockSafe (installList M is) ∧ ClockDeterministic (installList M is) := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons p is ih =>
    rcases p with ⟨i,j⟩
    unfold ClockSafe ClockDeterministic at *
    rw [installList,Cmd.clockSafe,Cmd.clockDeterministic,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem install_safe (M : Mat R ℤ) : ClockSafe (install M) :=
  (installList_props M _).1

theorem install_det (M : Mat R ℤ) : ClockDeterministic (install M) :=
  (installList_props M _).2

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem tables_safe (K : ℕ) : ClockSafe (tables K) := by
  unfold ClockSafe tables put
  simp only [Cmd.clockSafe,show (install (forward K)).clockSafe=true
    from install_safe _,show (install (back K)).clockSafe=true from install_safe _]
  rfl

theorem tables_det (K : ℕ) : ClockDeterministic (tables K) := by
  unfold ClockDeterministic tables put
  simp only [Cmd.clockDeterministic,show (install (forward K)).clockDeterministic=true
    from install_det _,show (install (back K)).clockDeterministic=true from install_det _]
  rfl

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem body_safe : ClockSafe body := rfl

theorem body_det : ClockDeterministic body := rfl

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem initialize_safe (K : ℕ) : ClockSafe (initParams K) := by rfl

theorem initialize_det (K : ℕ) : ClockDeterministic (initParams K) := by rfl

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem multiply_safe (K : ℕ) : ClockSafe (multiply K) := by
  have i := initialize_safe K
  have t := tables_safe K
  have b := body_safe
  unfold ClockSafe at *
  rw [multiply,Cmd.clockSafe,Cmd.clockSafe,i,t,b]
  rfl

theorem multiply_det (K : ℕ) : ClockDeterministic (multiply K) := by
  have i := initialize_det K
  have t := tables_det K
  have b := body_det
  unfold ClockDeterministic at *
  rw [multiply,Cmd.clockDeterministic,Cmd.clockDeterministic,i,t,b]
  rfl

end XYSort.RAM.FM
end

-- Solutions.DivIter
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
theorem prod_safe (K : ℕ) (i j o : Slot) : ClockSafe (prod K i j o) := by
  have h := FM.multiply_safe K
  unfold ClockSafe at *
  rw [prod,Cmd.clockSafe,h]
  rfl

theorem prod_det (K : ℕ) (i j o : Slot) : ClockDeterministic (prod K i j o) := by
  have h := FM.multiply_det K
  have good (v : Slot) : clockOrdinary v.reg=true := by cases v <;> rfl
  unfold ClockDeterministic at *
  rw [prod,Cmd.clockDeterministic,h]
  simp only [mulArgs,straight,Cmd.clockDeterministic,Prim.clockDeterministic,good]
  rfl

theorem update_safe (K : ℕ) : ClockSafe (update K) := by
  have h := prod_safe K .y .reci .lo
  have k := prod_safe K .reci .lo .tmp
  unfold ClockSafe at *
  rw [update,Cmd.clockSafe,Cmd.clockSafe,h,k]
  rfl

theorem update_det (K : ℕ) : ClockDeterministic (update K) := by
  have h := prod_det K .y .reci .lo
  have k := prod_det K .reci .lo .tmp
  unfold ClockDeterministic at *
  rw [update,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

variable {L : Layout} {n y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem iterate_safe (K : ℕ) : ClockSafe (iterateCmd K) := by
  have h := update_safe K
  unfold ClockSafe at *
  rw [iterateCmd,rangeLoop,Cmd.clockSafe,Cmd.clockSafe,h]
  rfl

theorem iterate_det (K : ℕ) : ClockDeterministic (iterateCmd K) := by
  have h := update_det K
  unfold ClockDeterministic at *
  rw [iterateCmd,rangeLoop,Cmd.clockDeterministic,Cmd.clockDeterministic,h]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivCorrect
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
variable {L : Layout} {n x y q u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem finish_safe (K : ℕ) : ClockSafe (finish K) := by
  have h := prod_safe K .x .reci .lo
  have k := prod_safe K .hi .y .tmp
  unfold ClockSafe at *
  rw [finish,Cmd.clockSafe,Cmd.clockSafe,h,k]
  rfl

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) := by
  have h := prod_det K .x .reci .lo
  have k := prod_det K .hi .y .tmp
  unfold ClockDeterministic at *
  rw [finish,Cmd.clockDeterministic,Cmd.clockDeterministic,h,k]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivMachine
section
namespace XYSort.RAM.DV
open MS
theorem divide_safe (K : ℕ) : ClockSafe (divide K) := by
  have r := iterate_safe K
  have t := finish_safe K
  unfold ClockSafe at *
  rw [divide,Cmd.clockSafe,Cmd.clockSafe,Cmd.clockSafe,r,t]
  rfl

theorem divide_det (K : ℕ) : ClockDeterministic (divide K) := by
  have r := iterate_det K
  have t := finish_det K
  unfold ClockDeterministic at *
  rw [divide,Cmd.clockDeterministic,Cmd.clockDeterministic,Cmd.clockDeterministic,r,t]
  rfl

end XYSort.RAM.DV
end

-- Solutions.DivAdjust
section
namespace XYSort.RAM.DV
open MS
theorem adjust_safe : ClockSafe adjust := by rfl

theorem adjust_det : ClockDeterministic adjust := by rfl

end XYSort.RAM.DV
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem round_dyadic (b k : ℕ) (x : ℤ) :
    roundDyadic b ((x:ℝ)/2^(b+(k+1))) = (roundShift k x : ℝ)/2^b := by
  have e : 2*((x:ℝ)/2^(b+(k+1))*2^b) = (x:ℝ)/↑((2:ℕ)^k) := by
    push_cast; rw [pow_add,pow_succ]; field_simp
  unfold roundDyadic roundShift
  rw [round_eq_div,e,Int.floor_div_natCast,Int.floor_intCast]
  simp

end XYSort.RAM.FP
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.SchurIntegral
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
variable {ι κ ρ : Type}
theorem decode_mul [Fintype κ] (a b : ℕ) (A : Matrix ι κ ℤ) (B : Matrix κ ρ ℤ) :
    decode (a+b) (A*B) = decode a A * decode b B := by
  ext i j
  simp only [decode,map_apply,mul_apply,Int.cast_sum,Int.cast_mul,pow_add,Finset.sum_div,
    div_mul_div_comm]

theorem decode_neg (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b (-A) = -decode b A := by
  ext i j
  simp [decode,neg_div]

theorem decode_transpose (b : ℕ) (A : Matrix ι κ ℤ) :
    decode b Aᵀ = (decode b A)ᵀ := rfl

theorem decode_accumulate (b k : ℕ) (A M : Matrix ι κ ℤ) :
    decode b (accumulate k A M) =
    roundMatrix b (decode b A + decode (b+(k+1)) M) := by
  ext i j
  simp only [decode,accumulate,map_apply,Matrix.add_apply,Int.cast_add,roundMatrix,roundDyadic,
    add_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast_add]
  rw [add_div,add_div]
  exact congrArg (_ + ·) (round_dyadic b k (M i j)).symm

theorem decode_shift (b k : ℕ) (M : Matrix ι κ ℤ) :
    decode b (M.map (roundShift k)) = roundMatrix b (decode (b+(k+1)) M) := by
  ext i j
  exact (round_dyadic b k (M i j)).symm

theorem decode_idempotent (b : ℕ) (M : Matrix ι κ ℤ) :
    roundMatrix b (decode b M) = decode b M := by
  ext i j
  simp only [decode,map_apply,roundMatrix,roundDyadic,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0),round_intCast]

variable [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem decode_complement {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (J : Matrix κ κ ℤ) (U : Matrix ι ι ℤ) :
    decode b (complementZ b C J U) =
      roundMatrix b (Y (decode b C) (decode b J) (decode b U)) := by
  rw [complementZ,decode_accumulate,show b+(2*b-1+1) = b+(b+b) by omega,decode_neg,
    decode_mul,decode_mul,decode_transpose,Y,Matrix.mul_assoc,sub_eq_add_neg]

variable [DecidableEq ι] [DecidableEq κ]
theorem combine_blocks (C : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :
    combine C U V = fromBlocks (U + U*C*V*(U*C)ᵀ) (-(U*C*V)) (-(V*(U*C)ᵀ)) V := by
  simp [combine,L,middle,fromBlocks_transpose,fromBlocks_multiply]

theorem decode_combine {b : ℕ} (hb : 0<b)
    (C : Matrix ι κ ℤ) (U : Matrix ι ι ℤ) (V : Matrix κ κ ℤ) :
    decode b (combineZ b C U V) =
      roundMatrix b (combine (decode b C) (decode b U) (decode b V)) := by
  rw [combine_blocks,combineZ]
  have e : b+(2*b-1+1) = b+(b+b) := by omega
  have f : b+(2*b-1+1) = (b+b)+b := by omega
  have g : b+(4*b-1+1) = (b+b+b)+(b+b) := by omega
  ext (i|i) (j|j)
  · change decode b (accumulate _ _ _) i j = roundMatrix _ (_ + _) i j
    rw [decode_accumulate,g,decode_mul,decode_mul,decode_mul,decode_transpose,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,f,decode_neg,decode_mul,decode_mul]
  · change decode b (Matrix.map _ (roundShift _)) i j = roundMatrix _ (-_) i j
    rw [decode_shift,e,decode_neg,decode_mul,decode_transpose,decode_mul]
  · exact congrArg (fun M => M i j) (decode_idempotent b V).symm

end
end XYSort.RAM.FP
end

-- Solutions.SchurNumerators
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
theorem decode_scalar (b : ℕ) {n : ℕ} (A : SquareZ n) :
    decode b (scalarZ b A) = scalar b (decode b A) := rfl

theorem decode_recurse {b : ℕ} (hb : 0<b) (r n : ℕ) (M : SquareZ n) :
    decode b (recurseZ b r n M) = recurse b r n (decode b M) := by
  induction r generalizing n with
  | zero => rw [recurseZ,recurse,decode_scalar]
  | succ r ih =>
    rw [recurseZ,recurse]
    by_cases hn : n≤1
    · rw [if_pos hn,if_pos hn,decode_scalar]
    simp only [if_neg hn,Schur.step]
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    let U := recurseZ b r (n/2) A
    let V := recurseZ b r (n-n/2) (complementZ b C J U)
    change reindex e.symm e.symm (decode b (combineZ b C U V)) = _
    rw [decode_combine hb]
    unfold V U
    rw [ih (n-n/2),decode_complement hb,ih (n/2)]
    rfl

end
end XYSort.RAM.FP
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
theorem Timed.seq (a : Timed P X Y c s z t) (b : Timed P X Y d z w u) :
    Timed P X Y (.seq c d) s w (t+u) := by
  obtain ⟨t,ht,et⟩ := a
  obtain ⟨u,hu,eu⟩ := b
  exact ⟨_,Nat.add_le_add ht hu,fun τ => .seq (et τ) (eu _)⟩

theorem Timed.weaken (a : Timed P X Y c s z t) (le : t≤u) : Timed P X Y c s z u := by
  obtain ⟨r,h,e⟩ := a
  exact ⟨r,h.trans le,e⟩

theorem Timed.yes {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_left hr _,fun _ => .ifTrue h (er _)⟩

theorem Timed.no {x y : ℕ} (a : Timed P X Y d s z t) (h : ¬ s.reg x≤s.reg y) :
    Timed P X Y (.ifLE x y c d) s z (1+t+1) := by
  obtain ⟨r,hr,er⟩ := a
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_left hr _) _,fun _ => .ifFalse h (er _)⟩

def Advance {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s z : Data) (b : ℕ) :=
  ∀ w t, Timed P X Y c z w t → Timed P X Y c s w (b+t)

theorem Advance.trans (a : Advance P X Y c s z t) (b : Advance P X Y c z w u) :
    Advance P X Y c s w (t+u) := by
  intro y v h
  rw [add_assoc]
  exact a _ _ (b _ _ h)

theorem Advance.weaken (a : Advance P X Y c s z t) (le : t≤u) :
    Advance P X Y c s z u :=
  fun _ _ h => (a _ _ h).weaken (Nat.add_le_add_right le _)

theorem Timed.advance {x y : ℕ} (a : Timed P X Y c s z t) (h : s.reg x≤s.reg y) :
    Advance P X Y (.whileLE x y c) s z (1+t+1) := by
  intro w u b
  obtain ⟨r,hr,er⟩ := a
  obtain ⟨m,hm,em⟩ := b
  exact ⟨1+r+1+m,by omega,fun _ => .whileTrue h (er _) (em _)⟩

namespace Branches
end Branches
end XYSort.RAM.FP
end

-- Solutions.SignedRectCopy
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : MatZ S d}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
end XYSort.RAM.FP
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
theorem rectCost_le (S : Scheme) (K d m : ℕ) :
    rectCost S d (K^m) ≤ charge S K d m := by
  unfold rectCost charge
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.mul_le_mul_right
  exact (show 100*(d+1)+100≤2000*(d+m+1) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

end XYSort.RAM.FP
end

-- Solutions.FastSlack
section
namespace XYSort.Fast
theorem depth_bounds {K l : ℕ} (hk : 2≤K) (hl : 0<l) :
    0<depth K l ∧ l≤K^depth K l ∧ K^depth K l≤K*l := by
  unfold depth
  refine ⟨by omega,(Nat.le_pow_clog hk _).trans (Nat.pow_le_pow_right (by omega)
    (le_max_right _ _)),?_⟩
  by_cases h : 1<l
  · have pos := Nat.clog_pos hk h
    rw [max_eq_right pos,← Nat.succ_pred_eq_of_pos pos,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hk h).le
  · have e : Nat.clog K l≤0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [max_eq_left (by omega),pow_one]
    exact Nat.le_mul_of_pos_right _ hl

theorem power_ratio {A B p q : ℕ} (hq : 0<q) (h : A^q≤B^p) :
    (A:ℝ) ≤ (B:ℝ)^((p:ℝ)/q) := by
  have le : (A:ℝ)^q ≤ (B:ℝ)^p := by exact_mod_cast h
  rw [← Real.rpow_natCast (B:ℝ)] at le
  apply le_of_pow_le_pow_left₀ hq.ne' (by positivity : 0 ≤ (B:ℝ)^((p:ℝ)/q))
  conv_rhs => rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact le

theorem padded_rate {K l A p q : ℕ} (hk : 2≤K) (hl : 0<l)
    (hq : 0<q) (h : A^q≤K^p) :
    ((A^depth K l : ℕ):ℝ) ≤ (K:ℝ)^((p:ℝ)/q) * (l:ℝ)^((p:ℝ)/q) := by
  have h' : (A^depth K l)^q≤(K*l)^p := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (depth_bounds hk hl).2.2 p
  simpa only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] using
    power_ratio hq h'

theorem precision_rate {K l q : ℕ} (hk : 4^q≤K) (hq : 0<q) (hl : 0<l) :
    (((depth K l+1)*(2*K)^depth K l : ℕ):ℝ) ≤
      (K:ℝ)^(((q+1:ℕ):ℝ)/q)*(l:ℝ)^(((q+1:ℕ):ℝ)/q) := by
  have k : 2≤K :=
    (show 2≤4 by decide).trans ((Nat.le_self_pow hq.ne' 4).trans hk)
  have h : (4*K)^q ≤ K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  refine le_trans ?_ (padded_rate k hl hq h)
  apply Nat.cast_le.mpr
  rw [show 4*K=2*(2*K) by omega,mul_pow 2 (2*K)]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem room_polynomial {P : Program} {K d p n : ℕ} (hk : 2≤K) (hd : 0<d)
    (bound : K^d ≤ (n+1)^p) (f : p*factor K ≤ P.factor+1) :
    4*((2*K)^d)^3+2<radix P n ∧ scale K ^ d * ((2*K)^d)^2 < radix P n := by
  have lim : (2^factor K)^d < radix P n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    have h := (Nat.pow_le_pow_left hk d).trans bound
    apply (Nat.pow_le_pow_left h _).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) f).trans_lt (radix_lower P n)
  have le := Nat.le_pow_clog (by decide : 1<2) (max (6*(2*K)^3) (scale K*(2*K)^2))
  obtain ⟨l,r⟩ := max_le_iff.mp le
  constructor
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left l d).trans_lt lim)
    rw [mul_pow 6,← pow_mul (2*K) 3,Nat.mul_comm 3 d,pow_mul (2*K) d]
    have h6 := Nat.le_self_pow hd.ne' 6
    have hv : 0 < ((2*K)^d)^3 := by positivity
    exact le_trans (by omega : 4*((2*K)^d)^3+2≤6*((2*K)^d)^3) (Nat.mul_le_mul_right _ h6)
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left r d).trans_lt lim)
    rw [mul_pow (scale K),← pow_mul (2*K) 2,Nat.mul_comm 2 d,pow_mul]

end XYSort.Fast
end

-- Solutions.FastMatRate
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast
open Filter Topology
private theorem absorb_depth {a b : ℝ} (ha : 0≤a) (hab : a<b) (d : ℕ) :
    ((d:ℝ)+1)*a^d ≤ (b/(b-a))*b^d := by
  let c := b/(b-a)
  have hp := sub_pos.mpr hab
  have hc : 1≤c := (le_div_iff₀ hp).mpr (by linarith)
  have hcb : c*(b-a)=b := div_mul_cancel₀ _ hp.ne'
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hc (d:ℝ)) (pow_nonneg ha d)).trans ?_
  change ((d:ℝ)+c)*a^d ≤ c*b^d
  induction d with
  | zero => simp
  | succ d ih =>
    have le : ((d:ℝ)+1+c)*a ≤ ((d:ℝ)+c)*b := by
      have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp.le
      linarith
    rw [Nat.cast_succ,pow_succ a,pow_succ b]
    calc
      _ = (((d:ℝ)+1+c)*a)*a^d := by ring
      _ ≤ (((d:ℝ)+c)*b)*a^d := mul_le_mul_of_nonneg_right le (by positivity)
      _ = (((d:ℝ)+c)*a^d)*b := by ring
      _ ≤ (c*b^d)*b := mul_le_mul_of_nonneg_right ih (ha.trans hab.le)
      _ = _ := by ring

theorem dimension_rate (S : Scheme) {p : ℝ} (hp : 0≤p) (rate : (S.R:ℝ)<(S.n:ℝ)^p)
    {m : ℕ} (hm : 0<m) :
    (((depth S.n m+1)*S.R^depth S.n m:ℕ):ℝ) ≤ dimCost S p*(m:ℝ)^p := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (absorb_depth (Nat.cast_nonneg _) rate _).trans
  unfold dimCost
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul_natCast (by positivity), mul_comm p, Real.rpow_natCast_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (sub_nonneg.mpr rate.le))
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact_mod_cast (depth_bounds S.hn hm).2.2

theorem charge_rate_of (S : Scheme) {K q m l : ℕ} {p : ℝ} (hp : 0≤p)
    (rate : (S.R:ℝ)<(S.n:ℝ)^p) (hk : 4^q≤K) (hq : 0<q) (hm : 0<m) (hl : 0<l) :
    (charge S K (depth S.n m) (depth K l):ℝ) ≤
      rateCost S K p q*(l:ℝ)^(((q+1:ℕ):ℝ)/q)*(m:ℝ)^p := by
  let d := depth S.n m
  let e := depth K l
  let c := 100*(S.R*S.R+(2*K)*(2*K))+2000
  have le : charge S K d e ≤ c*(((d+1)*S.R^d)*((e+1)*(2*K)^e)) := by
    have f : d+e+1≤(d+1)*(e+1) := by nlinarith
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c f))).trans_eq ?_
    ring
  have dm := dimension_rate S hp rate hm
  have prec := precision_rate hk hq hl
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul dm prec (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans dm)) (Nat.cast_nonneg c)).trans_eq
  unfold rateCost c
  ring

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedProductRate
section
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
variable {S : Scheme} {K d m q order l : ℕ}
private theorem R_pos (S : Scheme) : 0<S.R := by
  have hn : 0<S.n := by have := S.hn; omega
  exact (Nat.mul_pos hn hn).trans_le S.width

private theorem charge_lower (S : Scheme) (hk : 2≤K) (d m : ℕ) :
    100*(S.R*S.R+(2*K)*(2*K))+2000*(S.R^d*(2*K)^m) ≤ charge S K d m := by
  let c := 100*(S.R*S.R+(2*K)*(2*K))
  let w := S.R^d*(2*K)^m
  have hw : 0<w := Nat.mul_pos (Nat.pow_pos (R_pos S)) (Nat.pow_pos (by omega))
  change c+2000*w ≤ (c+2000)*(d+m+1)*S.R^d*(2*K)^m
  calc
    _ ≤ c*w+2000*w := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hw) _
    _ = (c+2000)*w := (Nat.add_mul _ _ _).symm
    _ ≤ ((c+2000)*(d+m+1))*w := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    _ = _ := by unfold w; ring

theorem productCost_le (S : Scheme) (hk : 2≤K) (d m : ℕ) :
    productCost S K d m ≤ 2*charge S K d m := by
  have h := charge_lower S hk d m
  have lo := Nat.mul_le_mul_left (S.R^d) (Nat.pow_le_pow_left (show K≤2*K by omega) m)
  have pos := Nat.mul_pos (Nat.pow_pos (n:=d) (R_pos S)) (Nat.pow_pos (n:=m) (by omega : 0<2*K))
  unfold productCost
  omega

end XYSort.RAM.FP
end

-- Solutions.SignedProductRoom
section
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
variable {S : Scheme} {K d m q order l n p : ℕ} {P : Program}
private theorem pow_bound {a b t : ℕ} (ha : 2≤a) (size : a^t≤(n+1)^p) :
    b^t ≤ (n+1)^(p*Nat.clog 2 b) := by
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) b) t).trans
  rw [←pow_mul,Nat.mul_comm,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left ha t).trans size) _

private theorem combined_bound (S : Scheme) (hk : 2≤K)
    (dimension : S.n^d≤(n+1)^p) (precision : K^m≤(n+1)^p) :
    rankBase S^d * bitsBase K^m ≤ (n+1)^(p*productFactor S K) := by
  rw [productFactor,Nat.mul_add,pow_add]
  exact Nat.mul_le_mul (pow_bound S.hn dimension) (pow_bound hk precision)

private theorem rough_bound (S : Scheme) (hk : 2≤K) (hd : 0<d) (hm : 0<m) :
    let B := (2*K)^m
    let L := rankBase S^d * bitsBase K^m
    4*B^3+2≤L ∧ S.D^d*scale K^m*(S.n^d*B^2)≤L ∧
      2*(B*(S.n^d*B^2))+2≤L ∧ workspace S K d m ≤ L := by
  let X := rankBase S^d
  let Y := bitsBase K^m
  let B := (2*K)^m
  have hn : 0<S.n := by have := S.hn; omega
  have hr : 0<S.R := (Nat.mul_pos hn hn).trans_le S.width
  have rx : (S.D*S.n)^d ≤ X := Nat.pow_le_pow_left (le_max_left _ _) _
  have nx : S.n^d ≤ X := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left S.n S.hd) d).trans rx
  have px : 0<X := (Nat.pow_pos hn).trans_le nx
  have bx : S.R*S.R ≤ X := (Nat.le_self_pow hd.ne' _).trans (Nat.pow_le_pow_left (le_max_right _ _) d)
  have ax : S.R^d ≤ X := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_left S.R hr).trans (le_max_right _ _)) _
  have pb : 0<B := Nat.pow_pos (by omega)
  have bb : (2*K)*(2*K) ≤ B^3 := by
    have hh := Nat.le_self_pow hm.ne' (2*K)
    rw [← pow_two]
    exact (Nat.pow_le_pow_left hh 2).trans (Nat.pow_le_pow_right pb (by decide))
  have by₁ : 12*B^3 ≤ Y := by
    apply le_trans _ (Nat.pow_le_pow_left (le_max_left _ _) m)
    rw [mul_pow 12,← pow_mul (2*K) 3,Nat.mul_comm 3 m,pow_mul (2*K) m]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' _)
  have by₂ : (scale K*(2*K)^2)^m ≤ Y := Nat.pow_le_pow_left (le_max_right _ _) _
  have max₁ : 12*(X*B^3) ≤ X*Y := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ by₁
  have max₂ : X ≤ X*B^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have max₃ : B^3 ≤ X*B^3 := Nat.le_mul_of_pos_left _ px
  have max₄ : S.n^d*B^3 ≤ X*B^3 := Nat.mul_le_mul_right _ nx
  have max₅ : S.R^d*B ≤ X*B^3 := Nat.mul_le_mul ax (Nat.le_self_pow (by decide) _)
  have max₆ : B ≤ B^3 := Nat.le_self_pow (by decide) _
  change 4*B^3+2≤X*Y ∧ S.D^d*scale K^m*(S.n^d*B^2)≤X*Y ∧
    2*(B*(S.n^d*B^2))+2≤X*Y ∧ workspace S K d m ≤ X*Y
  refine ⟨by omega,?_,?_,?_⟩
  · apply le_trans _ (Nat.mul_le_mul rx by₂)
    rw [mul_pow S.D,mul_pow (scale K),←pow_mul (2*K) 2,Nat.mul_comm 2 m,pow_mul (2*K) m]
    unfold B
    exact le_of_eq (by ring)
  · rw [show B*(S.n^d*B^2)=S.n^d*B^3 by ring]
    omega
  · change 3*(S.R*S.R)+2*((2*K)*(2*K))+2*B+B*(3*S.R^d) ≤ X*Y
    rw [show B*(3*S.R^d) = 3*(S.R^d*B) by ring]
    omega

theorem enough_of_powers (hk : 2≤K) (hd : 0<d) (hm : 0<m)
    (dimension : S.n^d≤(n+1)^p) (precision : K^m≤(n+1)^p)
    (factor : p*productFactor S K ≤ P.factor+1) : Enough S K d m (radix P n) := by
  obtain ⟨a,b,c,_⟩ := rough_bound S hk hd hm
  have lim := (combined_bound S hk dimension precision).trans_lt
    ((Nat.pow_le_pow_right (by omega) factor).trans_lt (radix_lower P n))
  exact ⟨hk,hd,hm,a.trans_lt lim,b.trans_lt lim,c.trans_lt lim⟩

theorem enough_of_bounds (S : Scheme) (hk : 2≤K) (ho : 0<order) (hl : 0<l)
    (dimension : S.n*order≤(n+1)^p) (precision : K*l≤(n+1)^p)
    (factor : p*productFactor S K ≤ P.factor+1) :
    Enough S K (depth S.n order) (depth K l) (radix P n) := by
  obtain ⟨hd,_,bd⟩ := depth_bounds S.hn ho
  obtain ⟨hm,_,bm⟩ := depth_bounds hk hl
  exact enough_of_powers hk hd hm (bd.trans dimension) (bm.trans precision) factor

end XYSort.RAM.FP
end

-- Solutions.SchurRAMCost
section
namespace XYSort.RAM.FP.Stack
open XYSort.Fast FM.Multi
variable {C : Arena} {n l r q K L : ℕ} {p A B : ℝ}
theorem node_charge (C : Arena) (hk : 2≤C.K) (hl : 0<l) :
    3*inside C l+60 ≤ 200*FM.Multi.charge C.S C.K (C.d l) C.m := by
  let d := C.d l
  have hd := (depth_bounds C.S.hn hl).2.1
  have size : l*l≤C.S.R^d := by
    apply (Nat.mul_le_mul hd hd).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left C.S.width _
  have pos := (Nat.mul_pos hl hl).trans_le size
  have qp : 0<C.q := Nat.pow_pos (by omega)
  have sq := Nat.le_mul_of_pos_right (l*l) qp
  have lo : 2000*(d+1)*(C.S.R^d*C.q)≤FM.Multi.charge C.S C.K d C.m := by
    rw [FM.Multi.charge,←mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.pow_le_pow_left (by omega) _)
  have ld := (Nat.mul_le_mul_right C.q size).trans
    (Nat.le_mul_of_pos_left _ (show 0<2000*(d+1) by omega))
  have ll := (Nat.mul_le_mul_left (2000*(d+1))
    (show 1≤C.S.R^d*C.q from Nat.mul_pos pos qp)).trans lo
  rw [mul_one] at ll
  have lm : 2000*(C.q*(l*l))≤FM.Multi.charge C.S C.K d C.m := by
    rw [mul_comm C.q]
    exact (Nat.mul_le_mul (by omega : 2000≤2000*(d+1)) (Nat.mul_le_mul_right _ size)).trans lo
  have copy := rectCost_le C.S C.K d C.m
  have prod := productCost_le C.S hk d C.m
  unfold inside GridMul.cost Update.cost GridMul.measureCost
  rw [show 16+(15*C.q+16)+3=15*C.q+35 by omega,add_mul (15*C.q) 35,mul_assoc 15 C.q]
  rw [mul_comm (l*l) C.q] at sq
  dsimp only [d] at ll lm copy prod
  omega

theorem split_power (hp : 2≤p) (hl : 1<l) :
    ((l/2:ℕ):ℝ)^p+((l-l/2:ℕ):ℝ)^p ≤ (2/3:ℝ)*(l:ℝ)^p := by
  have bound (k : ℕ) (hk : 0<k) (h : 3*k≤2*l) :
      (k:ℝ)^p ≤ (k:ℝ)*(2/3)*(l:ℝ)^(p-1) := by
    have sub : (k:ℝ)≤l := by exact_mod_cast (show k≤l by omega)
    have top : (3:ℝ)*k≤2*l := by exact_mod_cast h
    have ratio : (k:ℝ)≤(2/3)*l := by linarith
    calc
      _ = (k:ℝ) * (k*(k:ℝ)^(p-2)) := by
        conv_lhs => rw [show p=p-2+1+1 by ring,Real.rpow_add_one (by positivity : (k:ℝ)≠0),
          Real.rpow_add_one (by positivity : (k:ℝ)≠0)]
        ring
      _ ≤ (k:ℝ)*(((2/3)*l)*(l:ℝ)^(p-2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ratio
          (Real.rpow_le_rpow (by positivity) sub (by linarith)) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by
        rw [show p-1=p-2+1 by ring,Real.rpow_add_one (by positivity : (l:ℝ)≠0)]
        ring
  have ha := bound (l/2) (by omega) (by omega)
  have hb := bound (l-l/2) (by omega) (by omega)
  have sum : ((l/2:ℕ):ℝ)+((l-l/2:ℕ):ℝ)=l := by exact_mod_cast (show l/2+(l-l/2)=l by omega)
  apply (add_le_add ha hb).trans_eq
  rw [←add_mul,←add_mul,sum]
  conv_rhs => rw [show p=p-1+1 by ring,Real.rpow_add_one (by positivity : (l:ℝ)≠0)]
  ring

theorem recurrence (hp : 2≤p) (ha : 0≤A)
    (nodes : ∀ l, 1<l → ((3*inside C l+60:ℕ):ℝ) ≤ A*(l:ℝ)^p)
    (hl : 0<l) (size : l≤2^r) :
    (treeTime C r l:ℝ) ≤ ((leafTime C+11:ℕ):ℝ)*l+3*A*(l:ℝ)^p := by
  have leaf {l : ℕ} (hl : 0<l) (h : l≤1) : ((leafTime C+11:ℕ):ℝ) ≤ ((leafTime C+11:ℕ):ℝ)*l+3*A*(l:ℝ)^p := by
    have e : l=1 := by omega
    rw [e,Nat.cast_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  induction r generalizing l with
  | zero => rw [treeTime];exact leaf hl size
  | succ r ih =>
    rw [treeTime]
    split
    · exact leaf hl (by assumption)
    · rename_i h
      rw [pow_succ] at size
      push_cast
      have h' : 1<l := by omega
      have a := ih (l:=l/2) (by omega) (by omega)
      have b := ih (l:=l-l/2) (by omega) (by omega)
      have e := mul_le_mul_of_nonneg_left (split_power hp h') ha
      have sum : ((l/2:ℕ):ℝ)+((l-l/2:ℕ):ℝ)=l := by exact_mod_cast (show l/2+(l-l/2)=l by omega)
      have node := nodes l h'
      have ea := a
      have eb := b
      push_cast at node ea eb
      linarith only [node,ea,eb,e,congrArg (fun z => ((leafTime C:ℝ)+11)*z) sum]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRate
section
namespace XYSort.RAM.FP.Stack
open Fast FM.Multi
noncomputable section
variable {C : Arena} {l r q K L : ℕ} {p : ℝ}
theorem scalar_rate (C : Arena) (hk : 8^q≤C.K) (hq : 0<q) (hl : 0<L)
    (hm : C.m=depth C.K L) :
    ((leafTime C+20:ℕ):ℝ) ≤
      (scalarFactor C.K:ℝ)*(C.K:ℝ)^exponent q*(L:ℝ)^exponent q := by
  have k : 2≤C.K := (show 2≤8 by decide).trans ((Nat.le_self_pow hq.ne' 8).trans hk)
  have h : (8*C.K)^q ≤ C.K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  have scalar : leafTime C+20≤scalarFactor C.K*(8*C.K)^C.m := by
    have bd : (C.m+1)^2*(2*C.K)^C.m≤(8*C.K)^C.m := by
      rw [show 8*C.K=4*(2*C.K) by omega,mul_pow 4 (2*C.K)]
      have ht : C.m+1 ≤ 2^C.m := Nat.lt_two_pow_self
      have e : (2^C.m)^2=4^C.m := by rw [←pow_mul,Nat.mul_comm C.m,pow_mul];rfl
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left ht 2).trans_eq e)
    let c := (100*C.K*C.K+1300)*(20+3*C.K)
    have hi := Nat.mul_le_mul_left c bd
    have pos : 0<(8*C.K)^C.m := Nat.pow_pos (by omega)
    change 100+2*(c*(C.m+1)^2*(2*C.K)^C.m)+20≤(120+2*c)*(8*C.K)^C.m
    rw [mul_assoc c,add_mul 120,mul_assoc 2 c]
    omega
  apply (Nat.cast_le.mpr scalar).trans
  rw [Nat.cast_mul,hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (padded_rate k hl hq h) (by positivity)

theorem runtime_rate (C : Arena) (hp : 2≤p) (rate : (C.S.R:ℝ)<(C.S.n:ℝ)^p)
    (hk : 8^q≤C.K) (hq : 0<q) (hl : 0<L) (hm : C.m=depth C.K L)
    (ho : 0<l) (size : l≤2^r) :
    (runtime C r l:ℝ) ≤ fixedCost C.S C.K p q*(L:ℝ)^exponent q*(l:ℝ)^p := by
  have h4 := (Nat.pow_le_pow_left (show 4≤8 by decide) q).trans hk
  have k : 2≤C.K := (show 2≤8 by decide).trans ((Nat.le_self_pow hq.ne' 8).trans hk)
  let A := 200*rateCost C.S C.K p q*(L:ℝ)^exponent q
  have nodes (j : ℕ) (hj : 1<j) : ((3*inside C j+60:ℕ):ℝ) ≤ A*(j:ℝ)^p := by
    apply (Nat.cast_le.mpr (node_charge C k (by omega : 0<j))).trans
    rw [Nat.cast_mul,hm]
    apply (mul_le_mul_of_nonneg_left
      (charge_rate_of C.S (by linarith : 0≤p) rate h4 hq (by omega : 0<j) hl)
      (Nat.cast_nonneg 200)).trans_eq
    unfold A exponent
    push_cast
    ring
  have nonneg : 0≤A := by
    have v := nodes 2 (by decide)
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans v) (by positivity)
  have recBound := recurrence hp nonneg nodes ho size
  have leaf := scalar_rate C hk hq hl hm
  have one : (1:ℝ)≤l := by exact_mod_cast ho
  have ple : (l:ℝ)≤(l:ℝ)^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by linarith : (1:ℝ)≤p)
  have el := mul_le_mul leaf ple (by positivity) (by positivity)
  have le : ((leafTime C+11:ℕ):ℝ)*l+9 ≤ ((leafTime C+20:ℕ):ℝ)*l := by
    push_cast
    linarith
  rw [runtime,Nat.cast_add,Nat.cast_add]
  have eq : fixedCost C.S C.K p q*(L:ℝ)^exponent q*(l:ℝ)^p =
      ((scalarFactor C.K:ℝ)*(C.K:ℝ)^exponent q*(L:ℝ)^exponent q)*(l:ℝ)^p+
      3*A*(l:ℝ)^p := by unfold fixedCost A;ring
  rw [eq]
  norm_num only [Nat.cast_ofNat]
  linarith only [recBound,le,el]

end
end XYSort.RAM.FP.Stack
end

-- Solutions.WLSGrid
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
variable {ι κ : Type} {m q a b u i : ℕ}
def promote (k : ℕ) (M : Matrix ι κ ℤ) := M.map (fun x => x*2^k)

def narrow (a b : ℕ) (M : Matrix ι κ ℤ) := M.map (roundShift (a-b-1))

def unitZ (ι : Type) [DecidableEq ι] (b : ℕ) := promote b (1 : Matrix ι ι ℤ)

theorem promote_eq (h : a≤b) (M : Matrix ι κ ℤ) :
    decode b (promote (b-a) M) = decode a M := by
  ext i j
  simp only [decode,promote,map_apply,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have e : (2:ℝ)^b=2^a*2^(b-a) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [e]
  field_simp

theorem narrow_eq (h : b<a) (M : Matrix ι κ ℤ) :
    decode b (narrow a b M) = roundMatrix b (decode a M) := by
  rw [narrow,decode_shift,show b+(a-b-1+1)=a by omega]

theorem unit_eq (ι : Type) [DecidableEq ι] (b : ℕ) : decode b (unitZ ι b)=1 := by
  ext i j
  by_cases eq : i=j <;> simp [decode,unitZ,promote,Matrix.one_apply,eq]

theorem plus_eq (b : ℕ) (A B : Matrix ι κ ℤ) :
    decode b (A+B)=decode b A+decode b B := by
  ext i j
  simp [decode,add_div]

theorem minus_eq (b : ℕ) (A B : Matrix ι κ ℤ) :
    decode b (A-B)=decode b A-decode b B := by
  rw [sub_eq_add_neg,plus_eq,decode_neg,sub_eq_add_neg]

def augment (F : Matrix (Fin m) (Fin q) ℤ) (u : ℕ) : Matrix (Fin m ⊕ Fin q) (Fin q) ℤ :=
  Matrix.of (Sum.elim F (unitZ (Fin q) u))

theorem augment_eq (F : Fin m → Fin q → ℝ) (a : ℕ) :
    decode (inputBits m a) (augment (inputZ F a) (inputBits m a)) = initialMatrix F a := by
  ext (i|i) j
  · rw [initialMatrix,matrix_inl]
    simp only [Pi.one_apply,one_mul]
    rfl
  · rw [initialMatrix,matrix_inr]
    have h := unit_eq (Fin q) (inputBits m a)
    exact congrArg (fun M => M i j) h

theorem grams_ok (m q : ℕ) : GramAccurate (grams m q) :=
  fun i U pd norm inv => Schur.solve_bound i i _ U pd norm inv

def gramZ (a b : ℕ) (M : Matrix ι (Fin q) ℤ) [Fintype ι] :=
  promote (b-(a+a)) (Mᵀ*M)

def initialized (B a : ℕ) (F : Matrix (Fin m) (Fin q) ℤ) : AugZ m q :=
  let u := inputBits m a
  let i := a+6*B+4
  let b := gbits m q i
  let X := augment F u
  let G := gramZ u b X
  let V := recurseZ b (Schur.depth q) q G
  narrow (u+b+u) (entryBits m a) (X*V*Xᵀ)

theorem gram_width (m q B a : ℕ) :
    let u := inputBits m a
    let b := gbits m q (a+6*B+4)
    u+u≤b ∧ entryBits m a < u+b+u ∧ 0<b := by
  unfold gbits Schur.dyadicBits entryBits inputBits
  dsimp
  omega

theorem initialize_eq (B a : ℕ) (F : Fin m → Fin q → ℝ) :
    decode (entryBits m a) (initialized B a (inputZ F a)) = first (grams m q) F B a := by
  obtain ⟨hu,he,hp⟩ := gram_width m q B a
  simp only [initialized]
  rw [narrow_eq he,decode_mul,decode_mul,decode_recurse hp,gramZ,promote_eq hu,decode_mul,
    decode_transpose,augment_eq]
  rfl

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSAdvance
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
variable {m q a b u i v j : ℕ}
theorem inverter_ok (m q a : ℕ) : Inverts (inverter m q a) :=
  fun i U pd norm inv => (Schur.inverseApprox_bound finSumFinEquiv i i _ U pd norm inv).2

def inverseZ (b : ℕ) (M : AugZ m q) : AugZ m q :=
  let e := @finSumFinEquiv m q
  reindex e.symm e.symm (recurseZ b (Schur.depth (m+q)) (m+q) (reindex e e M))

theorem inverseZ_eq (M : AugZ m q) (a i : ℕ) :
    let b := ibits m q a i
    decode b (inverseZ b M) = inverter m q a i (decode b M) := by
  have hb : 0 < ibits m q a i := by unfold ibits Schur.dyadicBits extra;omega
  let e := @finSumFinEquiv m q
  let b := ibits m q a i
  change reindex e.symm e.symm
    (decode b (recurseZ b (Schur.depth (m+q)) (m+q) (reindex e e M))) = _
  rw [decode_recurse hb]
  rfl

def vec (v : ℕ) (d : Fin m → ℤ) : Vec m := fun i => (d i:ℝ)/2^v

def scaling (q v : ℕ) (d : Fin m → ℤ) : AugZ m q :=
  diagonal (Sum.elim d (fun _ => 2^v))

theorem scaling_eq (q v : ℕ) (d : Fin m → ℤ) :
    decode v (scaling q v d) = rowScaling q (vec v d) := by
  ext i j
  by_cases h : i=j
  · subst j
    cases i <;> simp [decode,scaling,rowScaling,vec]
  · simp [decode,scaling,rowScaling,diagonal_apply_ne _ h]

def balanced (Q : AugZ m q) := Q+Qᵀ

theorem balanced_eq (u : ℕ) (Q : AugZ m q) :
    decode (u+1) (balanced Q) = balance (decode u Q) := by
  ext i j
  simp only [decode,balanced,balance,map_apply,Matrix.add_apply,transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Int.cast_add,pow_succ]
  ring

def weighted (Q : AugZ m q) (v : ℕ) (d : Fin m → ℤ) :=
  balanced Q * scaling q v d

def auxiliary (b u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :=
  let t := u+1+v
  let F := weighted Q v d
  unitZ _ b - promote (b-(u+1)) (balanced Q) + promote (b-(t+t)) (F*Fᵀ)

theorem weighted_eq (u v : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) :
    decode (u+1+v) (weighted Q v d) = balance (decode u Q)*rowScaling q (vec v d) := by
  rw [weighted,decode_mul,balanced_eq,scaling_eq]

theorem auxiliary_eq (h : 2*(u+1+v)≤b) (Q : AugZ m q) (d : Fin m → ℤ) :
    decode b (auxiliary b u v Q d) = aux (balance (decode u Q)) (rowScaling q (vec v d)) := by
  simp only [auxiliary]
  rw [plus_eq,minus_eq,unit_eq,promote_eq (by omega : u+1≤b),balanced_eq,
    promote_eq (by omega : u+1+v+(u+1+v)≤b),decode_mul,decode_transpose,weighted_eq,
    transpose_mul,balance_symm,aux,show (rowScaling q (vec v d))ᵀ=rowScaling q (vec v d)
      by simp [rowScaling],pow_two]
  simp only [Matrix.mul_assoc]

def advanceZ (a i u v j : ℕ) (Q : AugZ m q) (d : Fin m → ℤ) : AugZ m q :=
  let b := ibits m q a i
  let t := u+1+v
  let U := inverseZ b (auxiliary b u v Q d)
  let F := weighted Q v d
  narrow (t+b+t) j (Fᵀ * U * F)

theorem advanceZ_eq (Q : AugZ m q) (d : Fin m → ℤ) (a i u v j : ℕ)
    (h : 2*(u+1+v) ≤ ibits m q a i) (out : j < ibits m q a i) :
    decode j (advanceZ a i u v j Q d) =
      advanceMatrix (inverter m q a) i j (balance (decode u Q)) (rowScaling q (vec v d)) := by
  simp only [advanceZ]
  rw [narrow_eq (by omega),decode_mul,decode_mul,decode_transpose,weighted_eq,inverseZ_eq,
    auxiliary_eq h,transpose_mul,balance_symm,show (rowScaling q (vec v d))ᵀ=rowScaling q (vec v d)
      by simp [rowScaling],advanceMatrix]
  simp only [Matrix.mul_assoc]

theorem ibits_width (m q a i u v j : ℕ) (hu : u≤entryBits m (32*i))
    (hv : v≤factorBits m a*i) (hj : j≤entryBits m i) :
    2*(u+1+v) ≤ ibits m q a i ∧ j < ibits m q a i := by
  unfold ibits Schur.dyadicBits extra
  omega

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSDecision
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams Finset
noncomputable section
variable {m q a u H B : ℕ} {Q : AugZ m q}
def rowSum (Q : AugZ m q) (i : Fin m ⊕ Fin q) := ∑ j : Fin m, Q i (.inl j)

theorem rowSum_eq (u : ℕ) (Q : AugZ m q) (i : Fin m ⊕ Fin q) :
    (decode u Q *ᵥ target m q) i = (rowSum Q i:ℝ)/2^u := by
  simp [Matrix.mulVec,dotProduct,target,Fintype.sum_sum_type,decode,rowSum,Finset.sum_div]

def residue (a u : ℕ) (Q : AugZ m q) (i : Fin m) :=
  ((2:ℤ)^u-rowSum Q (.inl i))/2^(u-a) - (m:ℤ)

theorem residual_eq (h : a≤u) (Q : AugZ m q) (i : Fin m) :
    roundResidual m a (readResidual (decode u Q) i) = (residue a u Q i:ℝ)/2^a := by
  rw [readResidual,rowSum_eq,roundResidual,Int.floor_sub_natCast]
  have e : (2:ℝ)^a*(1-(rowSum Q (.inl i):ℝ)/2^u) =
      (↑((2:ℤ)^u-rowSum Q (.inl i)):ℝ) / ↑((2:ℕ)^(u-a)) := by
    push_cast
    rw [show (2:ℝ)^u=2^a*2^(u-a) by rw [←pow_add,Nat.add_sub_of_le h]]
    field_simp
  rw [e,Int.floor_div_natCast,Int.floor_intCast]
  simp [residue]

def exceeds (a : ℕ) (v : ℤ) : Prop := (2:ℤ)^a<3*v

instance (a : ℕ) (v : ℤ) : Decidable (exceeds a v) := by unfold exceeds;infer_instance

def count (a u : ℕ) (Q : AugZ m q) :=
  (univ.filter fun i => exceeds a (residue a u Q i)).card

def good (a u H : ℕ) (Q : AugZ m q) := count a u Q*(2*H)≤m

instance (a u H : ℕ) (Q : AugZ m q) : Decidable (good a u H Q) := by unfold good;infer_instance

theorem good_iff (h : a≤u) (hh : 0<H) (Q : AugZ m q) :
    good a u H Q ↔ Stop (H:ℝ) a (decode u Q) := by
  have pos : 0<(2:ℝ)*(H:ℝ) := by positivity
  have e (i : Fin m) :
      1/(3:ℝ) < roundResidual m a (readResidual (decode u Q) i) ↔ exceeds a (residue a u Q i) := by
    rw [residual_eq h,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm,exceeds]
    exact_mod_cast Iff.rfl
  rw [Stop,le_div_iff₀ pos]
  simp only [e,good,count]
  exact_mod_cast Iff.rfl

def stepZ (a u H : ℕ) (s : Bool) (Q : AugZ m q) : Bool × (Fin m → ℤ) :=
  if s=true ∨ good a u H Q then (true,fun _ => 2^factorBits m a)
  else (false,fun i => 2^factorBits m a + residue a u Q i)

def forget (v : Option (AugMatrix m q) × Vec m) := (v.1.isSome,v.2)

theorem decision_eq (h : a≤u) (hh : 0<H) (Q : AugZ m q) (s : Option (AugMatrix m q)) :
    let t := stepZ a u H s.isSome Q
    (t.1,vec (factorBits m a) t.2) =
      forget (decideStep a (H:ℝ) (eta m) s (decode u Q)) := by
  have e : vec (factorBits m a) (fun _ : Fin m => 2^factorBits m a) = 1 := by
    funext i
    simp [vec]
  cases s with
  | some p => simp [stepZ,decideStep,forget,e]
  | none =>
    by_cases ok : good a u H Q
    · have stop := (good_iff h hh Q).mp ok
      simp [stepZ,decideStep,forget,e,ok,stop]
    · have stop := mt (good_iff h hh Q).mpr ok
      simp [stepZ,decideStep,forget,ok,stop]
      funext i
      rw [residual_eq h]
      simp [vec,factorBits,eta,pow_add]
      field_simp

def answerZ (B u : ℕ) (Q : AugZ m q) (j : Fin q) :=
  roundShift (u-10*B-1) (rowSum Q (.inr j))

theorem answer_eq (h : 10*B<u) (Q : AugZ m q) :
    answerZ B u Q = roundedAnswer B (decode u Q) := by
  funext j
  rw [answerZ,roundedAnswer,readSolution,rowSum_eq,←round_eq,round_eq_div]
  have e : (2:ℝ)*(((2:ℝ)^B)^10*((rowSum Q (.inr j):ℝ)/2^u)) =
      (rowSum Q (.inr j):ℝ)/↑((2:ℕ)^(u-10*B-1)) := by
    push_cast
    rw [←pow_mul,show (2:ℝ)^u=2^(B*10+1)*2^(u-10*B-1) by rw [←pow_add];congr;omega,
      pow_succ]
    field_simp
  rw [e,Int.floor_div_natCast,Int.floor_intCast]
  simp [roundShift]

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSExecute
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q a H r : ℕ}
def weight (m a r : ℕ) := factorBits m a * 2^r

def executeZ (a H : ℕ) : ℕ → Bool → AugZ m q → Bool × (Fin m → ℤ)
  | 0,s,Q => stepZ a (grid m a 0) H s Q
  | r+1,s,Q =>
    let first := executeZ a H r s (narrow (grid m a (r+1)) (grid m a r) Q)
    let mid := advanceZ a (middle a r) (grid m a (r+1)) (weight m a r) (grid m a r) Q first.2
    let last := executeZ a H r first.1 mid
    (last.1,first.2*last.2)

theorem grid_lt (m a r : ℕ) : grid m a r<grid m a (r+1) := by
  have : 0<2^r := by positivity
  unfold grid bits entryBits
  rw [pow_succ]
  omega

theorem mid_width (m q a r : ℕ) :
    2*(grid m a (r+1)+1+weight m a r) ≤ ibits m q a (middle a r) ∧
    grid m a r < ibits m q a (middle a r) := by
  apply ibits_width
  · unfold grid entryBits middle inverseBits bits
    rw [pow_succ];omega
  · apply Nat.mul_le_mul_left
    unfold middle inverseBits;omega
  · unfold grid entryBits middle inverseBits;omega

theorem vec_mul (a r : ℕ) (d e : Fin m → ℤ) :
    vec (weight m a (r+1)) (d*e) = vec (weight m a r) d * vec (weight m a r) e := by
  funext j
  have eq : weight m a (r+1)=weight m a r+weight m a r := by
    unfold weight;rw [pow_succ,←mul_assoc];omega
  simp only [vec,eq,pow_add,Pi.mul_apply,Int.cast_mul,div_mul_div_comm]

def realEngine (m q a H : ℕ) := engine a (H:ℝ) (eta m) (inverter m q a)

def observe (a r : ℕ) (R : Bool × (Fin m → ℤ)) :=
  (R.1,vec (weight m a r) R.2)

theorem executeZ_eq (hh : 0<H) (a r : ℕ) (s : Option (AugMatrix m q)) (Q : AugZ m q) :
    observe a r (executeZ a H r s.isSome Q) =
      forget (execute (realEngine m q a H) a r s (decode (grid m a r) Q)) := by
  induction r generalizing s Q with
  | zero =>
    rw [executeZ,execute]
    have h := decision_eq (by unfold grid bits entryBits;omega : a≤grid m a 0) hh Q s
    simpa only [observe,weight,pow_zero,mul_one,forget,realEngine,engine] using h
  | succ r ih =>
    let K := realEngine m q a H
    let P := decode (grid m a (r+1)) Q
    let X := narrow (grid m a (r+1)) (grid m a r) Q
    let F := executeZ a H r s.isSome X
    let f := execute K a r s (K.truncate (grid m a r) P)
    have left : observe a r F = forget f := by
      have hx := ih s X
      unfold X at hx
      rw [narrow_eq (grid_lt _ _ _)] at hx
      exact hx
    have ls : F.1=f.1.isSome := congrArg Prod.fst left
    have ld : vec (weight m a r) F.2=f.2 := congrArg Prod.snd left
    let Y := advanceZ a (middle a r) (grid m a (r+1)) (weight m a r) (grid m a r) Q F.2
    let G := executeZ a H r F.1 Y
    let g := execute K a r f.1 (K.advance (middle a r) (grid m a r) P f.2)
    have right : observe a r G = forget g := by
      have hy := ih f.1 Y
      rw [←ls] at hy
      unfold Y at hy
      obtain ⟨lo,hi⟩ := mid_width m q a r
      rw [advanceZ_eq _ _ _ _ _ _ _ lo hi,ld] at hy
      exact hy
    have rs : G.1=g.1.isSome := congrArg Prod.fst right
    have rd : vec (weight m a r) G.2=g.2 := congrArg Prod.snd right
    rw [executeZ,execute]
    change (G.1,vec (weight m a (r+1)) (F.2*G.2))=(g.1.isSome,f.2*g.2)
    rw [vec_mul,rs,ld,rd]

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSTrial
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q n B H a T : ℕ}
theorem length_eq (m B H : ℕ) : trialLength m B (H:ℝ)=length m B H := by
  rw [trialLength,eta,div_div_eq_mul_div,div_one]
  unfold length
  exact_mod_cast Nat.ceil_natCast (R:=ℝ) (512*B*H*2^TrialParams.exponent m)

theorem final_width (m q a T B : ℕ) :
    let r := Nat.clog 2 T
    let i := finalBits a T B
    2*(grid m a r+1+weight m a r) ≤ ibits m q a i ∧ entryBits m (a+10*B) < ibits m q a i := by
  dsimp only
  apply ibits_width
  · unfold grid entryBits bits finalBits inverseBits padded
    omega
  · apply Nat.mul_le_mul_left
    unfold finalBits inverseBits padded
    omega
  · unfold entryBits finalBits inverseBits
    omega

def cap (B v : ℕ) (d : Fin m → ℤ) := ∀ i, d i ≤ 2^(6*B+v)

instance (B v : ℕ) (d : Fin m → ℤ) : Decidable (cap B v d) := by unfold cap; infer_instance

theorem cap_iff (B v : ℕ) (d : Fin m → ℤ) :
    cap B v d ↔ ∀ i, vec v d i ≤ ((2:ℝ)^B)^6 := by
  unfold cap
  apply forall_congr'
  intro i
  rw [vec,div_le_iff₀ (by positivity),←pow_mul,←pow_add,Nat.mul_comm B]
  exact_mod_cast Iff.rfl

def attemptZ (a T B H : ℕ) (Q : AugZ m q) : Option (Fin q → ℤ) :=
  let r := Nat.clog 2 T
  let R := executeZ a H r false Q
  let e := entryBits m (a+10*B)
  if R.1=true ∧ cap B (weight m a r) R.2 then
    some (answerZ B e (advanceZ a (finalBits a T B) (grid m a r) (weight m a r) e Q R.2))
  else none

theorem attemptZ_eq (hh : 0<H) (a T B : ℕ) (Q : AugZ m q) :
    attemptZ a T B H Q = XYSort.NormalSolve.attempt (inverter m q a) a T B (H:ℝ)
      (decode (grid m a (Nat.clog 2 T)) Q) := by
  let r := Nat.clog 2 T
  let R := executeZ a H r false Q
  let f := runSteps (inverter m q a) a T (H:ℝ) (decode (grid m a r) Q)
  have obs : observe a r R=forget f := executeZ_eq hh a r none Q
  have stop : R.1=f.1.isSome := congrArg Prod.fst obs
  have mult : vec (weight m a r) R.2=f.2 := congrArg Prod.snd obs
  let e := entryBits m (a+10*B)
  have val : 10*B<e := by unfold e entryBits;omega
  change (if R.1=true ∧ cap B (weight m a r) R.2 then
      some (answerZ B e (advanceZ a (finalBits a T B) (grid m a r) (weight m a r) e Q R.2))
    else none) = (if f.1.isSome ∧ ∀ i, f.2 i ≤ ((2:ℝ)^B)^6 then
      some (roundedAnswer B (last (inverter m q a) a T B (H:ℝ) (decode (grid m a r) Q))) else none)
  obtain ⟨lo,hi⟩ := final_width m q a T B
  simp only [cap_iff,stop,mult,answer_eq val]
  rw [advanceZ_eq Q R.2 a (finalBits a T B) (grid m a r) (weight m a r) e lo hi,mult]
  rfl

def trialZ (n B H : ℕ) (eligible : Bool) (A : Matrix (Fin m) (Fin q) ℤ) : Option (Fin q → ℤ) :=
  if eligible then attemptZ (30*ell n) (length m B H) B H (initialized B (startBits m n B H) A)
  else none

theorem trialZ_eq (F : Fin m → Fin q → ℝ) (hh : 0<H) (n B : ℕ) {eligible : Bool}
    (ok : eligible=true ↔ ∀ i j, |F i j|≤(2:ℝ)^B) :
    trialZ n B H eligible (inputZ F (startBits m n B H)) = actual F n B H := by
  unfold trialZ actual trial
  simp only [length_eq,ok]
  split
  · rw [attemptZ_eq hh]
    exact congrArg (XYSort.NormalSolve.attempt (inverter m q (30*ell n)) _ _ _ _)
      (initialize_eq B (startBits m n B H) F)
  · rfl

theorem actual_spec (F : Fin m → Fin q → ℝ)
    (hn : 32≤n) (hm : 0<m) (hq : q≤m) (hmn : m≤n)
    (hB : ell n≤B) (hh : 0<H) (hhn : H≤n) :
    (∀ y, actual F n B H = some y → Success F B (H:ℝ) y) ∧
    ((∀ i j, |F i j| ≤ (2:ℝ)^B) →
      ∀ v : Fin q → ℝ, (∀ j, |v j| ≤ (2:ℝ)^B) → (∀ i, 1 ≤ ∑ j, F i j * v j) →
      ∃ y, actual F n B H = some y) := by
  have h₁ : (1:ℝ)≤H := by exact_mod_cast hh
  have h₂ : (H:ℝ)≤n := by exact_mod_cast hhn
  exact ⟨fun _ => trial_sound (grams_ok m q) (inverter_ok m q _) hn hm hq hmn hB h₁ h₂,
    trial_succeeds F (grams_ok m q) (inverter_ok m q _) hn hm hq hmn hB h₁ h₂⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSClock
section
namespace XYSort.RAM.FP.WLS
open Stack
theorem Clean.seq {c d : Cmd} (f : Clean c) (g : Clean d) : Clean (.seq c d) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨f.1,g.1⟩,Bool.and_eq_true_iff.mpr ⟨f.2,g.2⟩⟩

end XYSort.RAM.FP.WLS
end

-- Solutions.WLSGuess
section
namespace XYSort.RAM.FP.WLS.Guesses
open NormalSolve Finset MS
noncomputable section
variable {n m q N H b k B : ℕ} {F : Fin m → Fin q → ℝ}
structure Size (m q N H : ℕ) : Prop where
  large : 32≤N
  rows : 0<m
  columns : q≤m
  dim : m≤N
  pos : 0<H
  small : H≤N

theorem first (F : Fin m → Fin q → ℝ) (h : Size m q N H)
    (hb : ell N≤b) (hF : ∀ i j, |F i j| ≤ (2:ℝ)^b) (v : Fin q → ℝ)
    (hv : ∀ j, |v j| ≤ (2:ℝ)^b) (feas : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ k y, guess N k≤2*b ∧ (∀ t<k, actual F N (guess N t) H=none) ∧
      actual F N (guess N k) H=some y ∧ Success F (guess N k) H y := by
  have pos := (parameter_bounds (show 2≤N by have := h.large;omega)).1
  have ex : ∃ k, b ≤ guess N k := by
    refine ⟨b, (Nat.lt_two_pow_self (n:=b)).le.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
  let k := Nat.find ex
  have le : b ≤ guess N k := Nat.find_spec ex
  have hi : guess N k ≤ 2*b := by
    have minimal : ∀ j < k, ¬ b ≤ guess N j := fun _ h => Nat.find_min ex h
    generalize k = d at minimal ⊢
    cases d with
    | zero => simpa [guess] using hb.trans (show b ≤ 2*b by omega)
    | succ j =>
      have less := minimal j (by omega)
      rw [guess,pow_succ,← mul_assoc]
      unfold guess at less
      omega
  have up := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) le
  have spec (i : ℕ) := actual_spec F h.large h.rows h.columns h.dim (guess_start N i) h.pos h.small
  obtain ⟨y,ok⟩ := (spec k).2 (fun i j => (hF i j).trans up) v (fun j => (hv j).trans up) feas
  have e : ∃ t, (actual F N (guess N t) H).isSome = true := ⟨k,by rw [ok];rfl⟩
  let t := Nat.find e
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Nat.find_spec e)
  have tk : t≤k := Nat.find_min' e (by rw [ok];rfl)
  refine ⟨t,z,(Nat.mul_le_mul_left (ell N) (Nat.pow_le_pow_right (by decide : 0<2) tk)).trans hi,
    ?_,hz,(spec t).1 z hz⟩
  intro j hj
  have h' := Nat.find_min e hj
  cases e' : actual F N (guess N j) H with
  | none => rfl
  | some y => exact (h' (by rw [e'];rfl)).elim

def next (R B : ℕ) (s : Data) := s.write R 141 (B+B)

def Start (I : Data → Prop) (B : ℕ) (s : Data) :=
  I s ∧ s.reg 9=0 ∧ s.reg 140=0 ∧ s.reg 141=B

def After (I : Data → Prop) (O : ℕ → (Fin q → ℤ) → Data → Prop) (R B : ℕ) (z : Data) :
    Option (Fin q → ℤ) → Prop
  | none => z.reg 9=0 ∧ z.reg 140=0 ∧ z.reg 141=B ∧ I (next R B z)
  | some y => z.reg 9=0 ∧ z.reg 140=1 ∧ O B y z

def TrialSpec (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (F : Fin m → Fin q → ℝ)
    (I : Data → Prop) (O : ℕ → (Fin q → ℤ) → Data → Prop) (cost : ℕ → ℕ) (N H b : ℕ) :=
  ∀ B, ell N≤B → B≤2*b → ∀ s, Start I B s → ∃ z, Timed P X Y c s z (cost B) ∧
    After I O (radix P n) B z (actual F N B H)

def incr := Cmd.ifLE 140 9 (.bin 141 .add 141 141) .skip

def loop (c : Cmd) := Cmd.whileLE 140 9 (.seq c incr)

theorem loop_clean {c : Cmd} (h : Clean c) : Clean (loop c) := by
  have b : Clean (.seq c incr) := h.seq ⟨rfl,rfl⟩
  simp only [Clean,ClockSafe,ClockDeterministic,loop,Cmd.clockSafe,Cmd.clockDeterministic,
    Bool.and_eq_true] at b ⊢
  exact ⟨b.1,⟨rfl,rfl⟩,b.2⟩

def duration (cost : ℕ → ℕ) (N k : ℕ) := ∑ j∈range k, (cost (guess N j)+4)

variable {P : Program} {X Y : Fin n → ℝ} {c : Cmd} {I : Data → Prop}
  {O : ℕ → (Fin q → ℤ) → Data → Prop} {s : Data} {cost : ℕ → ℕ}
theorem mono_guess {t : ℕ} (h : t≤k) : guess N t≤guess N k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem prefix_run (spec : TrialSpec P X Y c F I O cost N H b)
    (space : 2*b<radix P n) (init : Start I (ell N) s) (hk : guess N k≤2*b)
    (miss : ∀ t<k, actual F N (guess N t) H=none) :
    ∃ z, Advance P X Y (loop c) s z (duration cost N k) ∧ Start I (guess N k) z := by
  induction k with
  | zero =>
    rw [show guess N 0=ell N by simp [guess],show duration cost N 0=0 by simp [duration]]
    exact ⟨s,fun _ _ e => by rwa [zero_add],init⟩
  | succ k ih =>
    have le : guess N k≤2*b := (mono_guess (Nat.le_succ _)).trans hk
    obtain ⟨v,ev,hv⟩ := ih le (fun i hi => miss i (by omega))
    obtain ⟨z,ez,hz⟩ := spec _ (guess_start _ _) le v hv
    rw [miss k (by omega)] at hz
    obtain ⟨r₉,r₁,r₂,iz⟩ := hz
    let y := next (radix P n) (guess N k) z
    have step : Timed P X Y (.bin 141 .add 141 141) z y 1 := by
      unfold y next
      rw [←r₂]
      exact ⟨1,le_rfl,fun _ => .prim _⟩
    have incy : Timed P X Y incr z y 2 := step.yes (by omega)
    have ey : Advance P X Y (loop c) v y (cost (guess N k)+4) :=
      ((ez.seq incy).advance (x:=140) (y:=9) (by rw [hv.2.1,hv.2.2.1])).weaken (by omega)
    rw [duration,sum_range_succ]
    refine ⟨y,ev.trans ey,iz,r₉,r₁,?_⟩
    have eq : guess N (k+1)=guess N k+guess N k := by
      rw [guess,guess,pow_succ];ring
    simp [y,next,Data.write,←eq,Nat.mod_eq_of_lt (hk.trans_lt space)]

theorem loop_correct (spec : TrialSpec P X Y c F I O cost N H b)
    (space : 2*b<radix P n) (init : Start I (ell N) s) (hk : guess N k≤2*b)
    (miss : ∀ t<k, actual F N (guess N t) H=none) {y : Fin q → ℤ}
    (found : actual F N (guess N k) H=some y) :
    ∃ z, Timed P X Y (loop c) s z (duration cost N (k+1)+2) ∧ O (guess N k) y z := by
  obtain ⟨v,ev,hv⟩ := prefix_run spec space init hk miss
  obtain ⟨z,ez,hz⟩ := spec _ (guess_start _ _) hk v hv
  rw [found] at hz
  obtain ⟨r₉,r₁,out⟩ := hz
  have skip : Timed P X Y .skip z z 0 := ⟨0,le_rfl,fun _ => .skip⟩
  have done : Timed P X Y incr z z 2 := skip.no (by omega)
  have iter : Advance P X Y (loop c) v z (cost (guess N k)+4) :=
    ((ez.seq done).advance (x:=140) (y:=9) (by rw [hv.2.1,hv.2.2.1])).weaken (by omega)
  have halt : Timed P X Y (loop c) z z 2 := ⟨2,le_rfl,fun _ => .whileFalse (by omega)⟩
  rw [duration,sum_range_succ]
  exact ⟨z,(ev.trans iter) _ _ halt,out⟩

end
end XYSort.RAM.FP.WLS.Guesses
end

-- Solutions.WLSBlockSpec
section
namespace XYSort.RAM.FP.WLS.Block
open NormalSolve MS Filter
noncomputable section
def Persistent (n : ℕ) (I : Data → Prop) :=
  ∀ s z, I s → Keep s z → Frame n s z → I z

structure Initial (s : Data) (n m q H t : ℕ) : Prop where
  base : Base n s
  flag : s.reg 140=0
  bits : s.reg 141=ell n
  height : s.reg 177=H
  output : s.reg 179=t
  rows : s.reg 186=m
  cols : s.reg 187=q

variable {m q n : ℕ}
def charge (n : ℕ) (D : ℝ) (active : Bool) (cost : ℕ) : ℝ :=
  (n:ℝ)^(if active then (148/100:ℝ) else (1/10:ℝ)) * minorBits n D + (ell n+1)*cost

def Solves (U : Program) (X Y : Fin n → ℝ) (s : Data) (cmd : Cmd)
    (F : Fin m → Fin q → ℝ) (D : ℝ) (t H cost : ℕ) (active : Bool) :=
  ∃ k : ℕ, ∃ z B y, (k:ℝ)≤charge n D active cost ∧ (∀ tape, Exec U X Y tape cmd s k z) ∧
    ell n≤B ∧ B≤2*minorBits n D ∧ Returned n s z t B y ∧ Success F B H y

def Spec (oracle cmd : Cmd) (w n : ℕ) :=
  ∀ (U : Program) (X Y : Fin n → ℝ) (I : Data → Prop)
    {m q : ℕ} (F : Fin m → Fin q → ℝ) (D : ℝ) (t H cost : ℕ) (active : Bool) (s : Data),
    w≤U.factor → Persistent n I → Oracle U X Y oracle I F D H cost → Sizes n m q H D active →
    MinorBound F D → (∃ v : Fin q → ℝ, ∀ i, 1≤∑ j, F i j*v j) →
    t+q*outputWidth (2*minorBits n D) ≤ inputAt n →
    I s → Initial s n m q H t → Solves U X Y s cmd F D t H cost active

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.LocalBits
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W w a d i : ℕ} {s z : Data} {x : ℤ}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem clear_run (base : Base n s) (hw : 0<W) (fit : d+W<radix U n)
    (len : s.reg 80=W) (dst : s.reg 66=d) :
    ∃ z, Exec U X Y tape clear s (PJ.tabTime W 1) z ∧ Stable s z 21 ∧ Frame s z d W ∧
      Code z W d 0 := by
  obtain ⟨z,ez,sz,fz,writes⟩ := PJ.tabulate_run U X Y tape s (.const 4 0) 1
    (fun _ : Fin W => 0) (by decide) (by decide) base hw fit len dst (by
      intro i v tau idx _ _
      exact ⟨_,.prim _,rfl,fun j hj => if_neg (show j≠4 by omega),idx,rfl,Nat.zero_mod _⟩)
  refine ⟨z,ez,sz,fz,fun j hj => ?_⟩
  rw [show z.mem (d+j)=0 from writes ⟨j,hj⟩]
  simp [res]

end XYSort.RAM.Restore.Local
end

-- Solutions.AllOps
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
structure Room (U : Program) (n : ℕ) : Prop where
  big : 50000≤n
  small : 40000*n≤n^2
  mid : 3*n^2≤n^4
  high : 3*n^4≤n^5
  space : 350*n^5 < inputAt n
  rad : inputAt n < radix U n
  log : ell n≤n

theorem mkroom (hn : 50000≤n) (hf : 70≤U.factor) (hl : ell n≤n) : Room U n := by
  have p : 0<n := by omega
  have sq : 40000*n≤n^2 := by rw [sq];gcongr;omega
  refine ⟨hn,sq,?_,?_,?_,radix_power_lt U n (by omega),?_⟩
  · rw [show (4:ℕ)=2+2 by decide,pow_add];gcongr;omega
  · rw [pow_succ' n 4];gcongr;omega
  · unfold inputAt
    exact lt_of_lt_of_le (show 350*n^5<n^6 by rw [pow_succ' n 5];gcongr;omega)
      (Nat.pow_le_pow_right p (by decide))
  · exact hl

def seedOps : List Prim := [
  .bin 202 .mul 0 0,.bin 2 .mul 202 202,.bin 2 .mul 2 0,
  .const 3 325,.bin 203 .mul 3 2,.bin 204 .add 203 2,.bin 205 .add 204 2,.bin 206 .add 205 2,
  .const 3 240,.bin 207 .mul 3 2,.const 3 200,.bin 208 .mul 3 2,.bin 208 .add 208 202,
  .bin 209 .mul 168 168,.bin 210 .add 35 9,.bin 211 .add 81 9,
  .bin 212 .add 168 9,.bin 213 .add 172 9,
  .bin 192 .add 141 9,.bin 193 .add 140 9,.const 194 0,.const 200 1,.bin 201 .add 38 9,
  .const 3 16,.bin 80 .mul 3 0,.bin 80 .add 80 1,.bin 66 .add 206 9]

def start := Cmd.seq (straight seedOps) Restore.Local.clear

def setupOps : List Prim := [
  .bin 180 .sub 200 1,.bin 2 .add 207 180,.load 188 2,
  .bin 2 .add 208 180,.load 187 2,.bin 186 .mul 187 177,.bin 186 .mul 186 209,
  .bin 179 .mul 180 202,.bin 179 .add 205 179,.const 140 0,.bin 141 .add 212 9]

def writeOps : List Prim := [
  .const 2 11,.bin 2 .mul 2 141,.const 3 3,.bin 2 .add 2 3,
  .bin 3 .add 203 180,.store 3 179,.bin 3 .add 204 180,.store 3 2,
  .bin 3 .add 206 188,.store 3 200,.bin 194 .add 194 186]

def postOps : List Prim := [
  .bin 160 .add 211 9,.bin 161 .add 192 9,.bin 162 .add 210 9,.bin 163 .add 193 9,
  .bin 168 .add 212 9,.bin 172 .add 213 9]

def step (body : Cmd) := Cmd.seq (straight setupOps) (.seq body (straight writeOps))

def command (body : Cmd) := Cmd.seq start (.seq (rangeLoop 200 201 1 (step body)) (straight postOps))

theorem clean {body : Cmd} (h : Clean body) : Clean (command body) := by
  refine Clean.seq ⟨rfl,rfl⟩ (Clean.seq ?_ ⟨rfl,rfl⟩)
  have y : Clean (.seq (step body) (.bin 200 .add 200 1)) :=
    Clean.seq (Clean.seq ⟨rfl,rfl⟩ (Clean.seq h ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩
  exact ⟨y.1,Bool.and_eq_true_iff.mpr ⟨rfl,y.2⟩⟩

structure Control (n q k g Q l N : ℕ) (z : Data) : Prop where
  base : Base n z
  height : z.reg 177=Hpar n
  ratio : z.reg 191=PCols.ratioHeight n q
  piv : z.reg 192=k
  wide : z.reg 193=Q
  len : z.reg 201=l
  sq : z.reg 202=n^2
  pa : z.reg 203=325*n^5
  wa : z.reg 204=326*n^5
  xa : z.reg 205=327*n^5
  ea : z.reg 206=328*n^5
  ia : z.reg 207=240*n^5
  qa : z.reg 208=200*n^5+n^2
  factor : z.reg 209=ell n^2
  gaps : z.reg 210=g
  dim : z.reg 211=q
  log : z.reg 212=ell n
  bins : z.reg 213=N

def Unchanged (s z : Data) := ∀ j, (j<2 ∨ j=9 ∨ j=177 ∨ (191≤j ∧ j<194) ∨ (201≤j ∧ j≤213)) → z.reg j=s.reg j

variable {l N : ℕ}
theorem Control.move (h : Control n q k g Q l N s) (keep : Unchanged s z) :
    Control n q k g Q l N z :=
  ⟨⟨(keep _ (by decide)).trans h.base.1,(keep _ (by decide)).trans h.base.2.1,
      (keep _ (by decide)).trans h.base.2.2⟩,
    (keep _ (by decide)).trans h.height,(keep _ (by decide)).trans h.ratio,
    (keep _ (by decide)).trans h.piv,(keep _ (by decide)).trans h.wide,
    (keep _ (by decide)).trans h.len,(keep _ (by decide)).trans h.sq,(keep _ (by decide)).trans h.pa,
    (keep _ (by decide)).trans h.wa,(keep _ (by decide)).trans h.xa,(keep _ (by decide)).trans h.ea,
    (keep _ (by decide)).trans h.ia,(keep _ (by decide)).trans h.qa,(keep _ (by decide)).trans h.factor,
    (keep _ (by decide)).trans h.gaps,(keep _ (by decide)).trans h.dim,(keep _ (by decide)).trans h.log,
    (keep _ (by decide)).trans h.bins⟩

end
end XYSort.RAM.AllBlocks
end

-- Solutions.ScaleBlocks
section
namespace XYSort.RAM.AllBlocks
open Filter Finset
set_option exponentiation.threshold 6000
variable {n : ℕ}
theorem unit_pow (n j : ℕ) :
    unit n^j = (n:ℝ)^((j:ℝ)/1000) := by
  rw [unit,←Real.rpow_mul_natCast (by positivity),one_div,inv_mul_eq_div]

theorem unit_id (n : ℕ) : unit n^1000=(n:ℝ) := by rw [unit_pow]; norm_num

theorem unit_sq (n : ℕ) : unit n^2000=(n:ℝ)^2 := by
  rw [show 2000=1000*2 by decide,pow_mul,unit_id]

structure Growth (n : ℕ) : Prop where
  hn : 120000000 ≤ n
  big : 100000000 ≤ unit n
  log : (ell n:ℝ) ≤ unit n
  hpar : (Hpar n:ℝ) ≤ 2*unit n

theorem growth : ∀ᶠ n : ℕ in atTop, Growth n := by
  filter_upwards [eventually_ge_atTop 120000000,eventually_ge_atTop (100000000^1000),
    eventually_polylog 1 1000 (by decide)] with n hn hc hl
  have large : 100000000 ≤ unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast hc
  have log : (ell n:ℝ) ≤ unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast (show (ell n)^1000≤n by omega)
  refine ⟨hn,large,log,?_⟩
  obtain ⟨pos,_,lt,_⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  have h : (↑(Hpar n-1:ℕ):ℝ)≤unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by unfold unit;positivity)
    rw [unit_id]
    exact_mod_cast lt.le
  have hp : (Hpar n:ℝ)=(↑(Hpar n-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show Hpar n=Hpar n-1+1 from (Nat.sub_add_cancel pos).symm)
  linarith

theorem Growth.one (h : Growth n) : 1≤unit n := (by norm_num : (1:ℝ)≤100000000).trans h.big

theorem Growth.inc (h : Growth n) {i j : ℕ} (le : i≤j) : unit n^i≤unit n^j :=
  pow_le_pow_right₀ h.one le

theorem Growth.scale (h : Growth n) (i : ℕ) : unit n≤unit n^(i+1) :=
  (pow_one (unit n)).symm.le.trans (h.inc (by omega))

end XYSort.RAM.AllBlocks
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

end XYSort.RAM.FP.GB
end

-- Solutions.GramSizing
section
namespace XYSort.RAM.FP.GB
open GramBatch Cross Filter PrefixHash
variable {n k q : ℕ}
theorem hpar_400 (hn : 2^400≤n) : (Hpar n)^400 ≤ n := by
  have hn' : 16≤n := le_trans (by decide : 16≤2^400) hn
  have ht := (rootCeil_bounds hn' (by decide : 8≤1000)).2.2.1
  by_cases sm : Hpar n≤2
  · exact (Nat.pow_le_pow_left sm _).trans hn
  have hi : 2 ≤ Hpar n-1 := by omega
  calc
    _ ≤ (2*(Hpar n-1))^400 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((Hpar n-1)*(Hpar n-1))^400 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hi) _
    _ = (Hpar n-1)^800 := by rw [← sq,←pow_mul]
    _ ≤ (Hpar n-1)^1000 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := ht.le

theorem src_base (hn : 16≤n) :
    sourceLimit n ≤ 176*(ell n)^2*lightR n*(Hpar n)^2 := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount;omega
  have hi := (lightR_range (show 0<n by omega)).1
  have hp : 0<lightR n := Nat.succ_pos _
  have hh : 0<Hpar n := (rootCeil_bounds hn (by decide : 8≤1000)).1
  have term : 8*n*Nat.log 2 (4*n)/lightR n ≤ 16*(ell n)^2*lightR n*(Hpar n)^2 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    apply (Nat.div_mul_le_self _ _).trans
    calc
      _ ≤ 8*(lightR n)^2*(2*ell n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hl
      _ = 16*ell n*(lightR n)^2 := by ring
      _ ≤ 16*(ell n)^2*(lightR n)^2*(Hpar n)^2 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) _))).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      _ = _ := by ring
  unfold sourceLimit volumeLimit
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) term).trans_eq
  ring

set_option maxHeartbeats 1500000 in
theorem src_limit (K : ℕ) (hk : 0<K) : ∀ᶠ n : ℕ in atTop,
    (K*sourceLimit n*(ell n)^2)^200 ≤ n^102 := by
  filter_upwards [eventually_ge_atTop (2^400),
    eventually_polylog ((K*176)^200*4^100) 800 (by positivity)] with n hn hp
  have hn' : 16≤n := le_trans (by decide : 16≤2^400) hn
  have hl := (lightR_range (show 0<n by omega)).2.2
  calc
    _ ≤ (K*(176*(ell n)^2*lightR n*(Hpar n)^2)*(ell n)^2)^200 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (src_base hn'))) _
    _ = (K*176)^200*(ell n)^800*((lightR n)^2)^100*(Hpar n)^400 := by ring
    _ ≤ (K*176)^200*(ell n)^800*(4*n)^100*n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) (hpar_400 hn)
    _ = ((K*176)^200*4^100*(ell n)^800)*n^101 := by ring
    _ ≤ n*n^101 := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

end XYSort.RAM.FP.GB
end

-- Solutions.WLSInputSize
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams Filter
noncomputable section
variable {m q n H B : ℕ} {D : ℝ} {active : Bool}
theorem Sizes.basic (s : Sizes n m q H D active) (hn : 32≤n) :
    0<m ∧ m≤n ∧ 0<H ∧ H≤n ∧ ell n≤minorBits n D := by
  have rows := s.rows.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num : (507/1000:ℝ)≤1))
  rw [Real.rpow_one] at rows
  obtain ⟨pos,_,_,ub⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  rw [←show H= rootCeil n 1000 from s.height] at pos ub
  exact ⟨s.pos.trans_le s.columns,Nat.cast_le.mp rows,pos,
    (Nat.le_self_pow (by decide : 4≠0) _).trans ub,Nat.le_add_right _ _⟩

theorem pow_step (hm : 0<m) : ((2:ℝ)^TrialParams.exponent m)≤16*Real.sqrt m := by
  have h := (eta_range hm).1
  unfold eta at h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at h
  exact h

theorem length_le (hm : 0<m) :
    (length m B H:ℝ)≤8192*B*H*Real.sqrt m := by
  unfold length
  push_cast
  apply (mul_le_mul_of_nonneg_left (pow_step hm) (by positivity : (0:ℝ)≤512*B*H)).trans_eq
  ring

theorem input_bound (hn : 32≤n) (hm : 0<m) (hmn : m≤n) (hh : 0<H) (hb : ell n≤B) :
    (inputWidth n m B H:ℝ)≤2000000*B*H*Real.sqrt m := by
  have hlog : Nat.clog 2 m≤B := (Nat.clog_mono_right 2 (by omega : m≤2*n)).trans hb
  have h₁ := (parameter_bounds (show 2≤n by omega)).1
  have hB : 0<B := by omega
  have ht : 0<length m B H := by unfold length;positivity
  have base : B≤length m B H := by
    unfold length
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact (Nat.le_mul_of_pos_left B (by decide : 0<512)).trans (Nat.le_mul_of_pos_right _ hh)
  have cap : inputWidth n m B H≤200*length m B H := by
    have := (padded_bounds ht).2
    unfold inputWidth inputFrac inputBits startBits bits
    omega
  have hcap : (inputWidth n m B H:ℝ)≤200*(length m B H:ℝ) := by exact_mod_cast cap
  apply hcap.trans
  apply (mul_le_mul_of_nonneg_left (length_le hm) (by positivity : (0:ℝ)≤200)).trans
  have h : (0:ℝ) ≤ B*H*Real.sqrt m := by positivity
  linarith

theorem height_rpow (hn : 32≤n) : (Hpar n:ℝ)≤2*(n:ℝ)^(1/1000:ℝ) := by
  obtain ⟨pos,_,lt,_⟩ := rootCeil_bounds (show 16≤n by omega) (by decide : 8≤1000)
  have hp : (Hpar n:ℝ)=(↑(Hpar n-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show Hpar n=Hpar n-1+1 from (Nat.sub_add_cancel pos).symm)
  have a : (↑(Hpar n-1:ℕ):ℝ)^1000≤n := by exact_mod_cast lt.le
  have le := Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ)≤1/1000)
  rw [←Real.rpow_natCast_mul (by positivity),show ((1000:ℕ):ℝ)*(1/1000)=1 by norm_num,
    Real.rpow_one] at le
  have one := Real.one_le_rpow (by exact_mod_cast (show 1≤n by omega) : (1:ℝ)≤n)
    (by norm_num : (0:ℝ)≤1/1000)
  linarith

theorem input_exponent (hn : 32≤n) (s : Sizes n m q H D active) (lo : ell n≤B)
    (hi : B≤2*minorBits n D) {α β : ℝ} (hm : (m:ℝ)≤(n:ℝ)^α)
    (hd : (minorBits n D:ℝ)≤(n:ℝ)^β)
    (big : (8000000:ℝ)≤(n:ℝ)^(1/1000:ℝ)) :
    (inputWidth n m B H:ℝ)≤(n:ℝ)^(1/1000+β+1/1000+α*(1/2):ℝ) := by
  have ok := s.basic hn
  have he := input_bound hn ok.1 ok.2.1 ok.2.2.1 lo
  have b : (B:ℝ)≤2*(n:ℝ)^β := (show (B:ℝ)≤2*minorBits n D by exact_mod_cast hi).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  have h := height_rpow hn
  rw [←s.height] at h
  have root := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_eq_rpow ((n:ℝ)^α),← Real.rpow_mul (by positivity)] at root
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ _ := he
    _ ≤ 2000000*(2*(n:ℝ)^β)*(2*(n:ℝ)^(1/1000:ℝ))*(n:ℝ)^(α*(1/2)) := by gcongr
    _ = 8000000*(n:ℝ)^β*(n:ℝ)^(1/1000:ℝ)*(n:ℝ)^(α*(1/2)) := by ring
    _ ≤ _ := by rw [Real.rpow_add pos,Real.rpow_add pos,Real.rpow_add pos];gcongr

theorem width_eventual : ∀ᶠ n : ℕ in atTop, WidthOK n := by
  have grows : Tendsto (fun n : ℕ => (n:ℝ)^(1/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 32,grows.eventually (eventually_ge_atTop 8000000)]
    with n hn big
  have pos : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have np : (0:ℝ)<n := by linarith
  intro m q H B D active s lo hi
  have p : (inputWidth n m B H:ℝ)≤(n:ℝ)^(8/10:ℝ) :=
    (input_exponent hn s lo hi s.rows s.bits big).trans
      (Real.rpow_le_rpow_of_exponent_le pos (by norm_num))
  refine ⟨p,?_,fun small bits => (input_exponent hn s lo hi (s.small small) bits big).trans
    (Real.rpow_le_rpow_of_exponent_le pos (by norm_num))⟩
  have hq := (Nat.cast_le.mpr s.columns).trans s.rows
  have mass : (m:ℝ)*q*inputWidth n m B H≤(n:ℝ)^2 := by
    apply (mul_le_mul (mul_le_mul s.rows hq (by positivity) (by positivity))
      p (by positivity) (by positivity)).trans
    rw [←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le pos (by norm_num)
  exact_mod_cast mass

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.AllPrices
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Blocks Filter PCols
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k p m c : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
theorem grow_mono (h : Growth n) {i j : ℕ} (hi : i < j) {x : ℝ}
    (small : x≤100000000) : x * unit n^i ≤ unit n^j := by
  have := h.one
  calc
    _ ≤ unit n*unit n^i := by gcongr;exact small.trans h.big
    _ = unit n^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := h.inc hi

theorem price_active (h : Growth n) (hk : (k:ℝ)≤unit n^507) (hp : (p:ℝ)≤unit n^800)
    (hc : (c:ℝ)≤unit n^507) (hm : 1≤m) :
    (oracleCost n k p m c true:ℝ) ≤ unit n^1408 * (m:ℝ) := by
  have hu := h.one
  have u0 : 0≤unit n := by linarith
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  have he : (perEntry n:ℝ) ≤ unit n^900 :=
    (Nat.floor_le (by positivity : 0≤(n:ℝ)^(9/10:ℝ))).trans_eq (by rw [unit_pow];norm_num)
  have ech : 1≤unit n^900 := one_le_pow₀ hu
  have mc : (1:ℝ) ≤ m*unit n^507 := one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ hu)
  have mx : (1:ℝ) ≤ m*unit n^900 := one_le_mul_of_one_le_of_one_le m1 ech
  have le : (m:ℝ)*c+1 ≤ 2*(m:ℝ)*unit n^507 := by
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)]
  have se : (35:ℝ)+m*(60+perEntry n:ℝ) ≤ 96*m*unit n^900 := by
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left ech (Nat.cast_nonneg m)]
  simp only [oracleCost,if_true]
  push_cast
  calc
    _ ≤ 1000*(2*(m:ℝ)*unit n^507)*unit n^800+100*(m*unit n^900)
        +unit n^507*(96*m*unit n^900) := by gcongr; linarith
    _ = (2000*unit n^1307+100*unit n^900+96*unit n^1407)*m := by ring
    _ ≤ 2196*unit n^1407*m := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [h.inc (by decide : 1307≤1407),h.inc (by decide : 900≤1407)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (grow_mono h (by decide) (by norm_num)) (Nat.cast_nonneg _)

theorem price_other (h : Growth n) (hp : (p:ℝ)≤unit n^800) (hc : c≤m)
    (hm : (m:ℝ) ≤ unit n^10) :
    (oracleCost n k p m c false:ℝ) ≤ unit n^821 := by
  have hu := h.one
  have u0 : 0≤unit n := by linarith
  have c' := (Nat.cast_le.mpr hc).trans hm
  have b : 1≤unit n^10 * unit n^10 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hu)
  simp only [oracleCost,Bool.false_eq_true,if_false,add_zero]
  push_cast
  calc
    _ ≤ 1000*(unit n^10 * unit n^10+unit n^10 * unit n^10)*unit n^800+100*unit n^820 := by
      gcongr
      linarith [show 1≤unit n^820 from one_le_pow₀ hu]
    _ = 2100*unit n^820 := by ring
    _ ≤ _ := grow_mono h (by decide) (by norm_num)

theorem widths (h : Growth n) (w : WidthOK n) (e : Estimate n k F y live) (i : Fin F.ℓ) :
    (live i=true → (price n k F y live i:ℝ) ≤ unit n^1408 * (BlockDraw.count n F i:ℝ)) ∧
    (live i=false → (price n k F y live i:ℝ) ≤ unit n^821) := by
  have s := e.sizes i
  have b := (s.basic (by have := h.hn;omega)).2.2.2.2
  have hp := (w s (b.trans (by omega)) (le_refl _)).1
  rw [show (n:ℝ)^(8/10:ℝ) = unit n^800 by rw [unit_pow];norm_num] at hp
  constructor
  · intro a
    have hc : (F.q i:ℝ)≤unit n^507 := (Nat.cast_le.mpr s.columns).trans
      (s.rows.trans_eq (by rw [unit_pow];norm_num))
    simp only [price,a]
    exact price_active h e.piv hp hc (s.pos.trans_le s.columns)
  intro a
  simp only [price,a]
  exact price_other h hp s.columns ((s.small a).trans_eq (by rw [unit_pow];norm_num))

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllCharges
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Blocks Filter PCols
noncomputable section
set_option exponentiation.threshold 4200
variable {M n k p m c : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
def bill (n k : ℕ) (F : Family M) (y : F.Tape n) (live : Fin F.ℓ → Bool) (i : Fin F.ℓ) :=
  FP.WLS.Block.charge n (minorRatio (F.sampled y i)) (live i) (price n k F y live i)

theorem bill_pos (i : Fin F.ℓ) : 0 ≤ bill n k F y live i := by
  unfold bill FP.WLS.Block.charge;positivity

theorem Growth.pair (h : Growth n) {a b d : ℕ} (ha : a<d) (hb : b<d) :
    unit n^a+unit n^b≤unit n^d := by
  have m : max a b<d := by omega
  apply le_trans _ (grow_mono h m (by norm_num : (2:ℝ)≤100000000))
  rw [two_mul];exact add_le_add (h.inc (le_max_left _ _)) (h.inc (le_max_right _ _))

set_option maxHeartbeats 740000 in
theorem bill_bound (h : Growth n) (w : WidthOK n) (e : Estimate n k F y live)
    (i : Fin F.ℓ) :
    bill n k F y live i ≤
    (if live i=true then unit n^1480 * bits F n y i + unit n^1410 * BlockDraw.count n F i
     else 0) + unit n^823 := by
  have hu := h.one
  have u0 : 0 ≤ unit n := by linarith
  have log : (ell n:ℝ)+1 ≤ 2*unit n := by linarith [h.log]
  have z := widths h w e i
  unfold bill FP.WLS.Block.charge
  cases hi : live i with
  | true =>
    simp only [if_true]
    rw [show (n:ℝ)^(148/100:ℝ)=unit n^1480 by rw [unit_pow];norm_num]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0≤unit n^823))
    refine add_le_add le_rfl ?_
    calc
      _ ≤ 2*unit n*(unit n^1408*(BlockDraw.count n F i:ℝ)) :=
        mul_le_mul log (z.1 hi) (by positivity) (by positivity)
      _ = (2*unit n^1409)*(BlockDraw.count n F i:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (grow_mono h (by decide) (by norm_num)) (by positivity)
  | false =>
    simp only [Bool.false_eq_true,if_false,zero_add]
    rw [show (n:ℝ)^(1/10:ℝ)=unit n^100 by rw [unit_pow];norm_num]
    have b := (e.sizes i).bits.trans_eq (show (n:ℝ)^(52/100:ℝ) = unit n^520 by rw [unit_pow];norm_num)
    calc
      _ ≤ unit n^100*unit n^520+2*unit n*unit n^821 :=
        add_le_add (mul_le_mul_of_nonneg_left b (by positivity))
          (mul_le_mul log (z.2 hi) (by positivity) (by positivity))
      _ = unit n^620+2*unit n^822 := by ring
      _ ≤ 3*unit n^822 := by linarith [h.inc (by decide : 620≤822)]
      _ ≤ _ := grow_mono h (by decide) (by norm_num)

set_option maxHeartbeats 840000 in
theorem sum_charges (h : Growth n) (w : WidthOK n) (e : Estimate n k F y live) :
    (∑ i, bill n k F y live i) ≤ (n:ℝ)^2 := by
  have hu := h.one
  have u0 : 0≤unit n := by linarith
  have num : (F.ℓ:ℝ) ≤ unit n^1001 := by
    calc
      _ ≤ 30002*(n:ℝ) := by exact_mod_cast e.num
      _ ≤ _ := by rw [←unit_id n];exact grow_mono h (by decide) (by norm_num)
  apply le_trans (sum_le_sum (s:=univ) fun i _ => bill_bound h w e i)
  rw [sum_add_distrib,←sum_filter,sum_add_distrib,←mul_sum,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Nat.cast_sum,←Nat.cast_sum]
  rw [←unit_sq n]
  calc
    _ ≤ unit n^1480*unit n^509+unit n^1410*unit n^507+unit n^1001*unit n^823 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left e.prec (by positivity))
        (mul_le_mul_of_nonneg_left e.rows (by positivity))) (mul_le_mul_of_nonneg_right num (by positivity))
    _ = unit n^1989+unit n^1917+unit n^1824 := by ring
    _ ≤ _ := (add_le_add_left (h.pair (by decide : 1989<1990) (by decide : 1917<1990)) _).trans
      (h.pair (by decide) (by decide))

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllSuccess
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
def ptr (n i : ℕ) := 327*n^5+i*n^2

theorem meet_valid (hn : 16≤n) (x : F.Assignment) (B : Fin F.ℓ → ℕ)
    (good : ∀ i, Success (F.sampled y i) (B i) (Hpar n) (x i)) :
    F.meets n x y ∧ ∀ i j, Fits (outputWidth (B i)) (x i j) := by
  constructor
  · intro i
    have cnt := (good i).2
    have same : (univ.filter (fun r => (∑ j, F.sampled y i r j * (x i j:ℝ)) < 1)).card =
        sampleErrors (F.errors x i) (y i) := by
      unfold sampleErrors
      congr 1
      ext r
      rw [Finset.mem_filter,Finset.mem_filter]
      simp [Family.errors,violations,Family.sampled]
    rw [same] at cnt
    have positive : (0:ℝ) < Hpar n := Nat.cast_pos.mpr (rootCeil_bounds hn (by decide : 8≤1000)).1
    rw [le_div_iff₀ (by positivity),mul_comm] at cnt
    exact_mod_cast cnt
  · intro i j
    have hh := (good i).1 j
    have sz : |(x i j:ℝ)| < (2:ℝ)^(outputWidth (B i)-1) := by
      rw [show outputWidth (B i)-1=B i*11+2 by unfold outputWidth;omega,pow_add,pow_mul]
      linarith [show (1:ℝ)≤(2^(B i):ℝ)^11 from one_le_pow₀ (one_le_pow₀ (by norm_num))]
    have h : |x i j| < (2:ℤ)^(outputWidth (B i)-1) := by exact_mod_cast sz
    exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

theorem Estimate.width (e : Estimate n k F y live) (h : Growth n)
    (i : Fin F.ℓ) (B : ℕ) (b : B≤2*bits F n y i) :
    (outputWidth B:ℝ)≤(n:ℝ)^(53/100:ℝ) ∧ outputWidth B≤n := by
  have p : (bits F n y i:ℝ) ≤ unit n^520 := (e.sizes i).bits.trans_eq (by rw [unit_pow];norm_num)
  have b' : (B:ℝ)≤2*(bits F n y i:ℝ) := by exact_mod_cast b
  have z : (outputWidth B:ℝ) ≤ unit n^530 := by
    refine le_trans ?_ (grow_mono h (by decide : 520<530) (by norm_num : (25:ℝ)≤100000000))
    unfold outputWidth;push_cast
    linarith [show (1:ℝ) ≤ unit n^520 from one_le_pow₀ h.one]
  refine ⟨z.trans_eq (by rw [unit_pow];norm_num),?_⟩
  exact_mod_cast z.trans ((h.inc (by decide : 530≤1000)).trans_eq (unit_id n))

theorem Estimate.column (e : Estimate n k F y live) (h : Growth n) (i : Fin F.ℓ) :
    F.q i≤n := by
  have hc : (BlockDraw.count n F i:ℝ)≤unit n^507 := (e.sizes i).rows.trans_eq (by rw [unit_pow];norm_num)
  apply (e.sizes i).columns.trans
  exact_mod_cast hc.trans ((h.inc (by decide : 507≤1000)).trans_eq (unit_id n))

theorem Estimate.sum_widths (e : Estimate n k F y live) (h : Growth n)
    (B : Fin F.ℓ → ℕ) (b : ∀ i,B i≤2*bits F n y i) :
    (∑ i,outputWidth (B i))≤111000000*n*ell n := by
  have num := e.num
  have t := e.total
  have hn := h.hn
  have log := (parameter_bounds (by omega : 2≤n)).1
  have q : n ≤ n*ell n := Nat.le_mul_of_pos_right _ (by omega)
  apply le_trans (sum_le_sum (s:=univ) (g:=fun i => 22*bits F n y i+3)
    (fun i _ => by unfold outputWidth;have := b i;omega))
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_assoc] at t ⊢
  omega

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllSetup
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N : ℕ}
theorem ptr_bound (i : Fin F.ℓ) (num : F.ℓ≤n^2) : ptr n i.val + n^2 ≤ 327*n^5+n^4 := by
  have h := Nat.mul_le_mul_right (n^2) (show i.val+1 ≤ n^2 from i.isLt.trans_le num)
  rw [Nat.add_mul,one_mul,←pow_add,show (2:ℕ)+2=4 by rfl] at h
  unfold ptr;omega

theorem ptr_sep {i j : ℕ} (n : ℕ) (h : i<j) : ptr n i+n^2 ≤ ptr n j := by
  have z := Nat.mul_le_mul_right (n^2) (show i+1≤j from h)
  rw [Nat.add_mul,one_mul] at z
  unfold ptr;omega

theorem persist (r : Room U n) (i : Fin F.ℓ) :
    Persistent n (Holds n q k Q F ids s i) := by
  intro x z h kept mem
  have := r.space
  refine ⟨fun j hj => (mem j (.inl (by omega))).trans (h.low _ hj),
    (kept _ (by unfold Fixed;decide)).trans h.idx,(kept _ (by unfold Fixed;decide)).trans h.lab,
    (kept _ (by unfold Fixed;decide)).trans h.ratio,(kept _ (by unfold Fixed;decide)).trans h.piv,
    (kept _ (by unfold Fixed;decide)).trans h.wide,(kept _ (by unfold Fixed;decide)).trans h.pos⟩

set_option maxHeartbeats 1900000 in
theorem setup_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (r : Room U n) (b : BlockDraw.Bounds n F) (i : Fin F.ℓ) (label : ids i≤16*n)
    (src : Ready n q k g Q F ids s) (c : Control n q k g Q F.ℓ N z)
    (low : ∀ j, j<320*n^5 → z.mem j=s.mem j)
    (idx : z.reg 200=1+i.val) (off : z.reg 194=BlockDraw.off n F i.val) :
    ∃ v, Exec U X Y tape (straight setupOps) z 11 v ∧
      Control n q k g Q F.ℓ N v ∧ v.reg 200=1+i.val ∧ v.mem=z.mem ∧
      Holds n q k Q F ids s i v ∧
      Initial v n (BlockDraw.count n F i) (F.q i) (Hpar n) (ptr n i.val) := by
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  have hi := i.isLt.trans_le b.num
  obtain ⟨q1,q2,q3⟩ := BlockDraw.bounds_q (by omega) b i
  have sub : (1+i.val+radix U n-1)%radix U n=i.val := by
    rw [show 1+i.val+radix U n-1=i.val+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have ia : z.mem (240*n^5+i.val)=ids i := (low _ (by omega)).trans (src.labels i)
  have qa : z.mem (200*n^5+n^2+i.val)=F.q i := (low _ (by omega)).trans (src.cols i)
  have endp := ptr_bound i b.num
  unfold ptr at endp
  change F.q i*Hpar n*ell n^2≤n^2 at q3
  refine ⟨_,straight_exec U X Y setupOps tape z,?_,idx,rfl,?_,?_⟩
  · apply c.move
    intro j hj
    simp only [setupOps,calculate,Prim.eval,Data.write,if_false,
      show j≠180 by omega,show j≠2 by omega,show j≠188 by omega,show j≠187 by omega,show j≠186 by omega,show j≠179 by omega,show j≠140 by omega,show j≠141 by omega]
  · refine ⟨low,?_,?_,c.ratio,c.piv,c.wide,off⟩
    all_goals
      simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Nat.zero_mod,setupOps,c.base.2.1,idx,sub,c.ia,ia,
        Nat.mod_eq_of_lt (show 240*n^5+i.val < radix U n by omega),
      Nat.mod_eq_of_lt (show ids i < radix U n by omega)]
  · refine ⟨c.base,rfl,?_,c.height,?_,?_,?_⟩
    all_goals
      simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Nat.zero_mod,add_zero,setupOps,c.base.2.1,c.base.2.2,idx,sub,c.qa,qa,c.height,c.factor,c.xa,c.sq,c.log,
        ptr,BlockDraw.count,blockSampleCount,
        Nat.mod_eq_of_lt (show 200*n^5+n^2+i.val < radix U n by omega),
      Nat.mod_eq_of_lt (show F.q i < radix U n by omega),
      Nat.mod_eq_of_lt (show F.q i*Hpar n < radix U n by omega),
      Nat.mod_eq_of_lt (show F.q i*Hpar n*ell n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show i.val*n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show 327*n^5+i.val*n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show ell n < radix U n by omega)]

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllWrite
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N : ℕ} {i : Fin F.ℓ} {B : ℕ}
def Saved (n : ℕ) (F : Family M) (ids : Fin F.ℓ → ℕ) (i : Fin F.ℓ) (B : ℕ)
    (s z : Data) := ∀ j, z.mem j =
      if j=328*n^5+ids i then 1+i.val else
      if j=326*n^5+i.val then outputWidth B else
      if j=325*n^5+i.val then ptr n i.val else s.mem j

set_option maxHeartbeats 1200000 in
theorem write_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (r : Room U n) (b : BlockDraw.Bounds n F) (i : Fin F.ℓ) (label : ids i≤16*n)
    (width : outputWidth B≤n) (c : Control n q k g Q F.ℓ N s)
    (idx : s.reg 200=1+i.val) (off : s.reg 194=BlockDraw.off n F i.val)
    (lab : s.reg 188=ids i) (cnt : s.reg 186=BlockDraw.count n F i) (val : s.reg 141=B)
    (pa : s.reg 179=ptr n i.val) (ix : s.reg 180=i.val) :
    ∃ z, Exec U X Y tape (straight writeOps) s 11 z ∧
      Control n q k g Q F.ℓ N z ∧ z.reg 200=1+i.val ∧
      z.reg 194=BlockDraw.off n F (i.val+1) ∧ Saved n F ids i B s z := by
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  have hi := i.isLt.trans_le b.num
  have endp := b.endpos i
  have total := BlockDraw.cap_bound n
  unfold outputWidth at width
  refine ⟨_,straight_exec U X Y writeOps tape s,?_,idx,?_,?_⟩
  · apply c.move
    intro j hj
    simp only [writeOps,calculate,Prim.eval,Data.store,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠194 by omega]
  · rw [BlockDraw.off_next]
    simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Data.store,writeOps,off,cnt,
      Nat.mod_eq_of_lt (show BlockDraw.off n F i.val+BlockDraw.count n F i < radix U n by omega)]
  · intro j
    simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Data.store,writeOps,ix,idx,c.wa,c.pa,c.ea,pa,lab,val,outputWidth,
      Nat.mod_eq_of_lt (show 11 < radix U n by omega),
      Nat.mod_eq_of_lt (show 3 < radix U n by omega),
      Nat.mod_eq_of_lt (show 11*B < radix U n by omega),
      Nat.mod_eq_of_lt (show 11*B+3 < radix U n by omega),
      Nat.mod_eq_of_lt (show 325*n^5+i.val < radix U n by omega),
      Nat.mod_eq_of_lt (show 326*n^5+i.val < radix U n by omega),
      Nat.mod_eq_of_lt (show 328*n^5+ids i < radix U n by omega)]

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllStored
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {i : Fin F.ℓ} {B : ℕ} {x : Fin (F.q i) → ℤ} {d : Data}
structure Done (n : ℕ) (F : Family M) (y : F.Tape n) (ids : Fin F.ℓ → ℕ)
    (j : ℕ) (z : Data) : Prop where
  rows : ∀ i : Fin F.ℓ, i.val<j →
    ∃ B, ∃ x : Fin (F.q i) → ℤ, B≤2*bits F n y i ∧
      Success (F.sampled y i) B (Hpar n) x ∧
      z.mem (325*n^5+i.val)=ptr n i.val ∧ z.mem (326*n^5+i.val)=outputWidth B ∧
      z.mem (328*n^5+ids i)=1+i.val ∧ Dense z (ptr n i.val) B x
  empty : ∀ b, b≤16*n → (¬∃ i,ids i=b) → z.mem (328*n^5+b)=0

theorem Done.move (h : Done n F y ids a s) (eq : z.mem=s.mem) : Done n F y ids a z := by
  refine ⟨?_,fun b hb m => (congrFun eq _).trans (h.empty b hb m)⟩
  intro i hi
  obtain ⟨B,x,b,ok,u,v,w,c⟩ := h.rows i hi
  rw [eq]
  exact ⟨B,x,b,ok,u,v,w,fun j l hl => (congrFun eq _).trans (c j l hl)⟩

theorem Estimate.space (e : Estimate n k F y live) (h : Growth n)
    (b : B≤2*bits F n y i) : F.q i*outputWidth B≤n^2 := by
  rw [sq];exact Nat.mul_le_mul (e.column h i) (e.width h i B b).2

theorem dense_move {q t B : ℕ} {x : Fin q → ℤ} (hx : Dense s t B x)
    (mem : ∀ j, t≤j → j<t+q*outputWidth B → z.mem j=s.mem j) :
    Dense z t B x := by
  intro j l hl
  have h := Nat.mul_le_mul_right (outputWidth B) j.isLt
  rw [Nat.succ_mul] at h
  exact (mem _ (by omega) (by omega)).trans (hx j l hl)

set_option maxHeartbeats 1000000 in
theorem Done.extend (r : Room U n) (h : Growth n) (e : Estimate n k F y live)
    (num : F.ℓ≤n^2) (labels : ∀ i, ids i≤16*n) (inj : Function.Injective ids)
    (done : Done n F y ids i.val s)
    (b : B≤2*bits F n y i) (ok : Success (F.sampled y i) B (Hpar n) x)
    (ret : Returned n s v (ptr n i.val) B x) (wr : Saved n F ids i B v z) :
    Done n F y ids (i.val+1) z ∧ ∀ j, j<320*n^5 → z.mem j=s.mem j := by
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  have hi := i.isLt.trans_le num
  have li := labels i
  have p := ptr_bound i num
  have lo : 327*n^5 ≤ ptr n i.val := Nat.le_add_right _ _
  have size := e.space h b
  have rwold (j : ℕ) (hj : j<329*n^5)
      (hmem : j<ptr n i.val ∨ 328*n^5≤j)
      (u : j≠325*n^5+i.val) (v' : j≠326*n^5+i.val) (w : j≠328*n^5+ids i) :
      z.mem j=s.mem j := by
    rw [wr,if_neg w,if_neg v',if_neg u]
    exact ret.frame j (.inl (by omega)) (by omega)
  refine ⟨⟨?_,?_⟩,fun j hj => rwold j (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|now
    · obtain ⟨A,y,ba,sy,ma,mb,mc,code⟩ := done.rows j prev
      have lj := labels j
      have neq : ids j≠ids i := fun eq => prev.ne (congrArg Fin.val (inj eq))
      have tj : 327*n^5≤ptr n j.val := Nat.le_add_right _ _
      have before := ptr_sep n prev
      have sz := e.space h ba
      refine ⟨A,y,ba,sy,?_,?_,?_,dense_move code ?_⟩
      · exact (rwold _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans ma
      · exact (rwold _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans mb
      · exact (rwold _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans mc
      · intro u hu hv
        exact rwold u (by omega) (by omega) (by omega) (by omega) (by omega)
    · have eq : j=i := Fin.ext now
      subst j
      refine ⟨B,x,b,ok,?_,?_,?_,dense_move ret.value ?_⟩
      · rw [wr,if_neg (by omega),if_neg (by omega),if_pos rfl]
      · rw [wr,if_neg (by omega),if_pos rfl]
      · rw [wr,if_pos rfl]
      · intro u hu hv
        rw [wr,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · intro u hu m
    have neq : ids i≠u := fun eq => m ⟨i,eq⟩
    exact (rwold _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (done.empty u hu m)

theorem Done.final (r : Room U n) (h : Growth n) (e : Estimate n k F y live)
    (num : F.ℓ≤n^2) (hfin : Done n F y ids F.ℓ z) :
    ∃ x w, F.meets n x y ∧ Table n F ids z x w := by
  choose B x good using fun i => hfin.rows i i.isLt
  have b := fun i => (good i).1
  obtain ⟨meet,fit⟩ := meet_valid (by have := r.big;omega) x B (fun i => (good i).2.1)
  refine ⟨x,fun i => outputWidth (B i),meet,?_,fun i => (good i).2.2.2.1,?_,hfin.empty,fit,
    fun i => by unfold outputWidth;omega, e.sum_widths h B b,fun i => (e.width h i _ (b i)).1⟩
  · intro i
    rw [(good i).2.2.1]
    have p := ptr_bound i num
    have := r.high
    have sz := e.space h (b i)
    exact ⟨Nat.le_add_right _ _,by omega,(good i).2.2.2.2.2⟩
  · intro i
    rw [(good i).2.2.2.2.1,add_comm 1]

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllState
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N l : ℕ}
structure Bounded (n q k g Q N : ℕ) : Prop where
  dim : q≤n^4
  col : k≤n^4
  gap : g≤n^4
  width : Q≤n^4
  bins : N≤n^4

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllStep
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N : ℕ} {oracle body : Cmd}
structure Inv (n q k g Q N : ℕ) (F : Family M) (y : F.Tape n) (ids : Fin F.ℓ → ℕ)
    (s : Data) (a : ℕ) (z : Data) : Prop where
  ctl : Control n q k g Q F.ℓ N z
  low : Low n s z
  off : z.reg 194=BlockDraw.off n F a
  done : Done n F y ids a z

def ixCost (n k : ℕ) (F : Family M) (y : F.Tape n) (live : Fin F.ℓ → Bool) (i : ℕ) :=
  if h : i<F.ℓ then ⌊bill n k F y live ⟨i,h⟩⌋₊ + 22 else 0

set_option maxHeartbeats 1600000 in
theorem step_run (U : Program) (X Y : Fin n → ℝ)
    (r : Room U n) (h : Growth n) (b : BlockDraw.Bounds n F)
    (src : Ready n q k g Q F ids s)
    (spec : Spec oracle body w n) (hf : w≤U.factor)
    (av : Available U X Y oracle q k Q F y ids live s) (red : F.Reduces P R)
    (e : Estimate n k F y live) (labels : ∀ i,ids i≤16*n) (inj : Function.Injective ids)
    (j : ℕ) (hj : j<F.ℓ) (z : Data) (τ : ℕ → Fin (radix U n))
    (idx : z.reg 200=1+j) (last : z.reg 201=1+F.ℓ-1) (one : z.reg 1=1)
    (iv : Inv n q k g Q N F y ids s j z) :
    ∃ t v, Exec U X Y τ (step body) z t v ∧ 0≤t ∧ t≤ ixCost n k F y live j ∧
      v.reg 200=1+j ∧ v.reg 201=1+F.ℓ-1 ∧ v.reg 1=1 ∧
      Inv n q k g Q N F y ids s (j+1) (v.write (radix U n) 200 (1+j+1)) := by
  let i : Fin F.ℓ := ⟨j,hj⟩
  obtain ⟨a,ea,ca,idxa,ma,ha,ini⟩ :=
    setup_run U X Y τ r b i (labels i) src iv.ctl iv.low idx iv.off
  have lim := ptr_bound i b.num
  have high := r.high
  have room := r.space
  have sp := e.space h (i:=i) (B:=2*bits F n y i) le_rfl
  obtain ⟨u,ok⟩ := red.feasible i
  have window : ptr n i.val+F.q i*outputWidth (2*bits F n y i)≤ inputAt n := by omega
  obtain ⟨t,v,B,x,ht,run,_,hb,ret,correct⟩ :=
    spec U X Y _ _ _ _ _ _ _ a hf (persist r i) (av i) (e.sizes i)
      (minorRatio_bound _) ⟨u,fun j => ok (y i j)⟩ window ha ini
  have keep := ret.keep
  have cv : Control n q k g Q F.ℓ N v :=
    ca.move (fun t ht => keep t (by unfold Fixed;omega))
  obtain ⟨f,ef,cf,idf,pos,wr⟩ :=
    write_run U X Y (dropTape (dropTape τ 11) t) r b i (labels i) (e.width h i B hb).2 cv
      ((keep _ (by unfold Fixed;decide)).trans idxa)
      ((keep _ (by unfold Fixed;decide)).trans ha.pos)
      ((keep _ (by unfold Fixed;decide)).trans ha.lab)
      ((keep _ (by unfold Fixed;decide)).trans ini.rows) ret.bits
      ((keep _ (by unfold Fixed;decide)).trans ini.output)
      ((keep _ (by unfold Fixed;decide)).trans ha.idx)
  obtain ⟨done,low⟩ := Done.extend r h e b.num labels inj (iv.done.move ma) hb correct ret wr
  refine ⟨_,f,.seq ea (.seq (run _) ef),Nat.zero_le _,?_,idf,by rw [cf.len];omega,
    cf.base.2.1,?_,?_,pos,done.move rfl⟩
  · rw [ixCost,dif_pos hj]
    have le : t≤⌊bill n k F y live ⟨j,hj⟩⌋₊ := Nat.le_floor ht
    omega
  · exact cf.move (fun j hj => if_neg (show j≠200 by omega))
  · exact fun j hj => (low j hj).trans ((congrFun ma j).trans (iv.low _ hj))

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllInit
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N l : ℕ}
set_option maxHeartbeats 2100000 in
theorem start_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (r : Room U n) (b : Bounded n q k g Q N) (num : F.ℓ ≤ n^2)
    (src : Ready n q k g Q F ids s) (sn : s.reg 172=N) :
    ∃ z, Exec U X Y tape start s (27+PJ.tabTime (16*n+1) 1) z ∧
      Control n q k g Q F.ℓ N z ∧ z.reg 194=0 ∧ z.reg 200=1 ∧ Low n s z ∧
      ∀ j, j≤16*n → z.mem (328*n^5+j)=0 := by
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  obtain ⟨bq,bk,bg,bQ,bN⟩ := b
  have h7 := Nat.pow_le_pow_left h6 2
  have pre : ∃ z, Exec U X Y tape (straight seedOps) s 27 z ∧
      Control n q k g Q F.ℓ N z ∧ z.reg 194=0 ∧ z.reg 200=1 ∧ z.mem=s.mem ∧
      z.reg 80=16*n+1 ∧ z.reg 66=328*n^5 := by
    suffices ∃ z, Exec U X Y tape (straight seedOps) s 27 z ∧
        (z.reg 192=k ∧ z.reg 193=Q ∧ z.reg 201=F.ℓ ∧ z.reg 202=n^2 ∧ z.reg 203=325*n^5 ∧
        z.reg 204=326*n^5 ∧ z.reg 205=327*n^5 ∧ z.reg 206=328*n^5 ∧ z.reg 207=240*n^5 ∧
        z.reg 208=200*n^5+n^2 ∧ z.reg 209=ell n^2 ∧ z.reg 210=g ∧ z.reg 211=q ∧
        z.reg 212=ell n ∧ z.reg 213=N ∧ z.reg 194=0 ∧ z.reg 200=1 ∧
        z.reg 80=16*n+1 ∧ z.reg 66=328*n^5) ∧ Base n z ∧ z.reg 177=Hpar n ∧
        z.reg 191=PCols.ratioHeight n q ∧ z.mem=s.mem by
      obtain ⟨z,ez,⟨u,v,w,p,a,b,c,d,e,f,j,x,y,t,o,rest⟩,bz,hz,rz,mz⟩ := this
      exact ⟨z,ez,⟨bz,hz,rz,u,v,w,p,a,b,c,d,e,f,j,x,y,t,o⟩,rest.1,rest.2.1,mz,rest.2.2⟩
    refine ⟨_,straight_exec U X Y seedOps tape s,?_,src.base,src.height,src.ratio,rfl⟩
    simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Nat.zero_mod,add_zero,and_self,seedOps,
          Nat.mod_eq_of_lt (show 1 < radix U n by omega),Nat.mod_eq_of_lt (show 16 < radix U n by omega),Nat.mod_eq_of_lt (show 16*n < radix U n by omega),Nat.mod_eq_of_lt (show 16*n+1 < radix U n by omega),
          src.base.1,src.base.2.1,src.base.2.2,src.piv,src.wide,src.len,src.gaps,src.dim,src.log,sn,
          show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
          show ell n*ell n=ell n^2 by ring,
          show 325*n^5+n^5=326*n^5 by omega,show 326*n^5+n^5=327*n^5 by omega,
          show 327*n^5+n^5=328*n^5 by omega,
          Nat.mod_eq_of_lt (show n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show n^4 < radix U n by omega),
      Nat.mod_eq_of_lt (show n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 325 < radix U n by omega),
      Nat.mod_eq_of_lt (show 325*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 326*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 327*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 328*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 240 < radix U n by omega),
      Nat.mod_eq_of_lt (show 240*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 200 < radix U n by omega),
      Nat.mod_eq_of_lt (show 200*n^5 < radix U n by omega),
      Nat.mod_eq_of_lt (show 200*n^5+n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show ell n^2 < radix U n by omega),
      Nat.mod_eq_of_lt (show g < radix U n by omega),
      Nat.mod_eq_of_lt (show q < radix U n by omega),
      Nat.mod_eq_of_lt (show ell n < radix U n by omega),
      Nat.mod_eq_of_lt (show N < radix U n by omega),
      Nat.mod_eq_of_lt (show k < radix U n by omega),
      Nat.mod_eq_of_lt (show Q < radix U n by omega),
      Nat.mod_eq_of_lt (show F.ℓ < radix U n by omega)]
  obtain ⟨a,ea,ca,off,idx,ma,len,addr⟩ := pre
  obtain ⟨z,ez,sz,fz,out⟩ := Restore.Local.clear_run U X Y (dropTape tape 27)
    ca.base (by omega : 0<16*n+1) (by omega : 328*n^5+(16*n+1)<radix U n) len addr
  refine ⟨z,.seq ea ez,ca.move (fun j hj => sz j (by omega)),(sz _ (by decide)).trans off,
    (sz _ (by decide)).trans idx,fun j hj => (fz j (.inl (by omega))).trans (congrFun ma j),?_⟩
  intro j hj
  have val := out j (by omega)
  simpa [res] using val

theorem post_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (r : Room U n) (b : Bounded n q k g Q N) (c : Control n q k g Q l N s) :
    ∃ z, Exec U X Y tape (straight postOps) s 6 z ∧ Final n q k g Q N z ∧ z.mem=s.mem := by
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  obtain ⟨bq,bk,bg,bQ,bN⟩ := b
  refine ⟨_,straight_exec U X Y postOps tape s,?_,rfl⟩
  constructor
  · exact c.base
  all_goals
    simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,Nat.zero_mod,add_zero,and_self,postOps,c.base.2.2,c.piv,c.wide,c.gaps,c.dim,c.log,c.bins,
      Nat.mod_eq_of_lt (show g < radix U n by omega),
      Nat.mod_eq_of_lt (show q < radix U n by omega),
      Nat.mod_eq_of_lt (show ell n < radix U n by omega),
      Nat.mod_eq_of_lt (show N < radix U n by omega),
      Nat.mod_eq_of_lt (show k < radix U n by omega),
      Nat.mod_eq_of_lt (show Q < radix U n by omega)]

end
end XYSort.RAM.AllBlocks
end

-- Solutions.AllRun
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Filter
noncomputable section
set_option exponentiation.threshold 4000
variable {M n k q Q g w a : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
  {s z v : Data} {ids : Fin F.ℓ → ℕ} {U : Program} {P R : Fin M → IndexPair n}
variable {N : ℕ} {oracle body : Cmd}
theorem loop_time (h : Growth n) (w : WidthOK n) (e : Estimate n k F y live)
    (num : F.ℓ≤n^2) :
    rangeCost (ixCost n k F y live) F.ℓ ≤ 26*n^2 := by
  have eq : (∑ i ∈ range F.ℓ, ixCost n k F y live i) =
      ∑ i : Fin F.ℓ, (⌊bill n k F y live i⌋₊ + 22) := by
    symm
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
      (fun i _ j _ eq => Fin.ext eq) ?_ ?_
    · intro i hi
      exact ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
    · intro i _
      rw [ixCost,dif_pos i.isLt]
  have hlt : ((∑ i, ⌊bill n k F y live i⌋₊ : ℕ):ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_sum]
    exact (sum_le_sum (s:=univ) (fun i _ => Nat.floor_le (bill_pos i))).trans (sum_charges h w e)
  have tot : (∑ i, ⌊bill n k F y live i⌋₊)≤n^2 := by exact_mod_cast hlt
  rw [rangeCost,eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

set_option maxHeartbeats 1600000 in
theorem run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (h : Growth n) (width : WidthOK n) (hf : 70≤U.factor)
    (b : BlockDraw.Bounds n F) (bound : Bounded n q k g Q N)
    (src : Ready n q k g Q F ids s) (sn : s.reg 172=N)
    (spec : Spec oracle body w n) (f : w≤U.factor)
    (av : Available U X Y oracle q k Q F y ids live s) (red : F.Reduces P R)
    (e : Estimate n k F y live) (labels : ∀ i,ids i≤16*n) (inj : Function.Injective ids) :
    ∃ t≤30*n^2, ∃ z, Exec U X Y tape (command body) s t z ∧ Low n s z ∧
      Final n q k g Q N z ∧ ∃ x w, F.meets n x y ∧ Table n F ids z x w := by
  have hn := h.hn
  have log : ell n≤n := by exact_mod_cast h.log.trans ((h.scale 999).trans_eq (unit_id n))
  have r := mkroom (by omega) hf log
  have h0 := r.big
  have h1 := r.small
  have h2 := r.mid
  have h3 := r.high
  have h4 := r.space
  have h5 := r.rad
  have h6 := r.log
  have num := b.num
  obtain ⟨a,ea,ca,off,idx,low,zero⟩ := start_run U X Y tape r bound num src sn
  let dt := 27+PJ.tabTime (16*n+1) 1
  have st : Inv n q k g Q N F y ids s 0 a :=
    ⟨ca,low,off.trans (BlockDraw.off_zero _ _).symm,
      ⟨fun i hi => False.elim (by omega),fun i hi _ => zero i hi⟩⟩
  obtain ⟨t,v,ev,_,tv,_,_,_,state⟩ :=
    exec_range_bounds (cur:=200) (last:=201) (one:=1) (base:=1) (m:=F.ℓ) U X Y
      (dropTape tape dt) a (step body) (Inv n q k g Q N F y ids s)
      (fun _ => 0) (ixCost n k F y live) (by decide) (by decide)
      (by omega) (by omega) idx (by rw [ca.len];omega) ca.base.2.1 st
      (step_run U X Y r h b src spec f av red e labels inj)
  obtain ⟨z,ez,final,mz⟩ := post_run U X Y (dropTape (dropTape tape dt) t) r bound state.ctl
  refine ⟨_,?_,z,.seq ea (.seq ev ez),fun j hj => (congrFun mz j).trans (state.low _ hj),
    final,(state.done.move mz).final r h e num⟩
  have := loop_time h width e num
  unfold PJ.tabTime
  omega

end
end XYSort.RAM.AllBlocks
end

-- Solutions.RecoveryTime
section
namespace XYSort.Cross
open Filter Finset PrefixHash
private theorem root_twentyfourth {n p : ℕ} (hn : 16777216 ≤ n) (hp : 48 ≤ p) :
    rootCeil n p ^ 24 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 24).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p - 1))^24 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^24 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p - 1)^48 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The retained source count keeps the cubic update cost quadratic in n. -/
theorem source_cube : ∀ᶠ n : ℕ in atTop, (sourceLimit n)^3 ≤ n^2 := by
  filter_upwards [eventually_ge_atTop 16777216, eventually_polylog (320^12*4^6) 24 (by positivity),
    eventually_polylog (32^6) 6 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have vol : (2*volumeLimit n)^3 ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    unfold volumeLimit
    calc
      _ ≤ ((2*(32*(5*ell n)*ell n*lightR n*(Hpar n)^2))^3)^4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))))) _) _
      _ = (320^12*(ell n)^24)*((lightR n)^2)^6*(Hpar n)^24 := by ring
      _ ≤ (320^12*(ell n)^24)*(4*n)^6*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _))
          (root_twentyfourth hn (by decide : 48 ≤ 1000))
      _ = ((320^12*4^6)*(ell n)^24)*n^7 := by ring
      _ ≤ n*n^7 := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  let t := 8*n*Nat.log 2 (4*n) / lightR n
  have big : (2*t)^3 ≤ n^2 := by
    have ht : t*lightR n ≤ 8*n*(2*ell n) :=
      (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hl)
    have hpos : 0 < lightR n := Nat.succ_pos _
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (lightR n)^6)
    calc
      _ = (2*(t*lightR n))^6 := by ring
      _ ≤ (2*(8*n*(2*ell n)))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _
      _ = (32^6*(ell n)^6)*n^6 := by ring
      _ ≤ n*n^6 := Nat.mul_le_mul_right _ hs
      _ = n^4*n^3 := by ring
      _ ≤ n^4*((lightR n)^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1 _)
      _ = _ := by ring
  change (volumeLimit n + t)^3 ≤ _
  rcases le_total (volumeLimit n) t with h | h
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*t) _).trans big
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*volumeLimit n) _).trans vol

end XYSort.Cross
namespace XYSort.RAM.PJ
end XYSort.RAM.PJ
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
theorem Phase.factor (h : Phase S K n U) : 70≤U.factor := (le_max_left _ _).trans h.hf

theorem Phase.big (h : Phase S K n U) : 5000≤n := (by decide : 5000 ≤ 2^1000).trans h.hn

end XYSort.RAM.FP.GB
end

-- Solutions.RatioPins
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N : ℕ} {s z : Data} {C : Config}
theorem setup_safe (K : ℕ) : ClockSafe (setup K) := rfl

theorem setup_det (K : ℕ) : ClockDeterministic (setup K) := rfl

end XYSort.RAM.Ratio
end

-- Solutions.RatioGuard
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p a : ℕ} {C : Config} {x D : ℤ} {s : Data}
theorem check_safe : ClockSafe check := rfl

theorem check_det : ClockDeterministic check := rfl

end XYSort.RAM.Ratio
end

-- Solutions.RatioDivider
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {C : Config} {x D : ℤ} {s : Data}
theorem divider_safe (K : ℕ) : ClockSafe (divider K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨DV.divide_safe _,DV.adjust_safe⟩⟩

theorem divider_det (K : ℕ) : ClockDeterministic (divider K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨DV.divide_det _,DV.adjust_det⟩⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioFinish
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {C : Config} {x D : ℤ} {s z : Data}
theorem finish_safe (K : ℕ) : ClockSafe (finish K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨divider_safe _,rfl⟩⟩

theorem finish_det (K : ℕ) : ClockDeterministic (finish K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨divider_det _,rfl⟩⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioRun
section
namespace XYSort.RAM.Ratio
open FP MS PJ
theorem run_safe (K : ℕ) : ClockSafe (run K) :=
  Bool.and_eq_true_iff.mpr ⟨setup_safe _,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨check_safe,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨finish_safe _,rfl⟩,rfl⟩⟩⟩⟩

theorem run_det (K : ℕ) : ClockDeterministic (run K) :=
  Bool.and_eq_true_iff.mpr ⟨setup_det _,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨check_det,Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨finish_det _,rfl⟩,rfl⟩⟩⟩⟩⟩

end XYSort.RAM.Ratio
end

-- Solutions.PColRun
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
    {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
theorem run_safe (K : ℕ) : ClockSafe (run K) := by
  have a : ClockSafe (cell K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Ratio.run_safe K,rfl⟩⟩
  have b : ClockSafe (column K) := Bool.and_eq_true_iff.mpr ⟨a,rfl⟩
  have c : ClockSafe (choose K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨b,rfl⟩,rfl⟩⟩
  have d : ClockSafe (sweep K) := Bool.and_eq_true_iff.mpr ⟨c,rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,d⟩⟩

theorem run_det (K : ℕ) : ClockDeterministic (run K) := by
  have a : ClockDeterministic (cell K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Ratio.run_det K,rfl⟩⟩
  have b : ClockDeterministic (column K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨a,rfl⟩⟩
  have c : ClockDeterministic (choose K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨b,rfl⟩⟩,rfl⟩⟩⟩
  have d : ClockDeterministic (sweep K) := Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨c,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,d⟩⟩⟩

end XYSort.RAM.PCols.Trial
end

-- Solutions.GapColLift
section
namespace XYSort.RAM.GCols
open MS PJ.GP FP
variable {n S c a p B u off R : ℕ} {s z : Data}
theorem lift_safe : ClockSafe lift := by rfl

theorem lift_det : ClockDeterministic lift := by rfl

end XYSort.RAM.GCols
end

-- Solutions.PColBridge
section
namespace XYSort.RAM.PCols
open MS FP WLS Trial Finset
variable {n M k : ℕ} {s v w z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
theorem oracle_safe (K : ℕ) : ClockSafe (oracle K) := Bool.and_eq_true_iff.mpr
  ⟨GCols.lift_safe,Bool.and_eq_true_iff.mpr ⟨Trial.run_safe K,rfl⟩⟩

theorem oracle_det (K : ℕ) : ClockDeterministic (oracle K) := Bool.and_eq_true_iff.mpr
  ⟨GCols.lift_det,Bool.and_eq_true_iff.mpr ⟨Trial.run_det K,rfl⟩⟩

end XYSort.RAM.PCols
end

-- Solutions.RestoreSetup
section
namespace XYSort.RAM.Restore
open FP MS PJ
variable {n K Q q k g : ℕ} {s z : Data}
theorem setup_safe (K : ℕ) : ClockSafe (setup K) := rfl

theorem setup_det (K : ℕ) : ClockDeterministic (setup K) := rfl

end XYSort.RAM.Restore
end

-- Solutions.RestoreLimit
section
namespace XYSort.RAM.Restore
open Filter Cross FP PCols
variable {K n q Q : ℕ}
noncomputable section
theorem precision_limit (K : ℕ) (hk : 2≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ q Q : ℕ, q≤sourceLimit n →
      ∀ w : ℕ, (w:ℝ)≤(n:ℝ)^(53/100:ℝ) →
        ratioHeight n q+w+20 ≤ (cfg K n Q).W := by
  have tend : Tendsto (fun n : ℕ => (n:ℝ)^(7/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,GB.src_limit 1000 (by decide),
    tend.eventually (eventually_ge_atTop 2)] with n hn limit two
  intro q Q hq w hw
  have nn : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have he : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have hs : 0<sourceLimit n := by
    have hr : 0<Hpar n := (rootCeil_bounds hn (by decide : 8≤1000)).1
    have hr' : 0<roundCount n := Nat.succ_pos _
    have hl : 0<lightR n := Nat.succ_pos _
    unfold sourceLimit volumeLimit
    positivity
  have bd : ratioHeight n q+20≤1000*sourceLimit n*(ell n)^2 := by
    have pos := Nat.mul_pos hs he
    have mul := Nat.mul_le_mul_right (ell n) hq
    have left := Nat.le_mul_of_pos_left (ell n) hs
    have right := Nat.mul_le_mul_left (sourceLimit n) (Nat.le_self_pow (by decide : 2≠0) (ell n))
    unfold ratioHeight
    rw [Nat.mul_assoc,Nat.add_mul,one_mul,Nat.mul_assoc 1000]
    omega
  have bound := Fast.power_ratio (by decide : 0<200) ((Nat.pow_le_pow_left bd 200).trans limit)
  norm_num at bound
  have h : ((ratioHeight n q+20:ℕ):ℝ)≤(n:ℝ)^(53/100:ℝ) :=
    by simpa using bound.trans (Real.rpow_le_rpow_of_exponent_le nn (by norm_num : (51/100:ℝ)≤53/100))
  have lower : (n:ℝ)^(6/10:ℝ) ≤ ((cfg K n Q).W:ℝ) := by
    have p := rootCeil_bounds hn (by decide : 8≤10)
    have le : n^6 ≤ (cfg K n Q).W^10 := by
      calc
        _ ≤ ((rootCeil n 10)^10)^6 := Nat.pow_le_pow_left p.2.1 _
        _ = ((rootCeil n 10)^6)^10 := by rw [←pow_mul,←pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (Fast.depth_bounds hk (Nat.pow_pos p.1)).2.1 _
    apply le_of_pow_le_pow_left₀ (show (10:ℕ)≠0 by decide) (by positivity)
    rw [←Real.rpow_mul_natCast (by positivity),show (6/10:ℝ)*(↑(10:ℕ))=↑(6:ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast le
  have z : (2:ℝ)*(n:ℝ)^(53/100:ℝ)≤(n:ℝ)^(6/10:ℝ) := by
    apply (mul_le_mul_of_nonneg_right two (by positivity : (0:ℝ)≤(n:ℝ)^(53/100:ℝ))).trans
    change (n:ℝ)^(7/100:ℝ)*(n:ℝ)^(53/100:ℝ)≤_
    rw [←Real.rpow_add (by positivity),show (7/100:ℝ)+53/100=6/10 by norm_num]
  rw [show ratioHeight n q+w+20=ratioHeight n q+20+w by omega]
  exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.cast_add _ _).le.trans
    ((add_le_add h hw).trans ((two_mul _).symm.le.trans (z.trans lower))))

end
end XYSort.RAM.Restore
end

-- Solutions.RestoreProduct
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b i N : ℕ} {C : Config} {s z : Data} {x y : ℤ}
theorem scalar_safe (K : ℕ) : ClockSafe (scalar K) := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,FM.multiply_safe K⟩⟩

theorem scalar_det (K : ℕ) : ClockDeterministic (scalar K) := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,FM.multiply_det K⟩⟩

def Config.mulTime (C : Config) := (100*C.K*C.K+1000)*(C.d+1)*C.wide

def Config.unit (C : Config) := C.mulTime+100*(C.W+1)

end XYSort.RAM.Restore
end

-- Solutions.RestoreTerm
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l r j i m : ℕ} {C : Config} {s z : Data} {x y u : ℤ}
theorem term_safe (K : ℕ) : ClockSafe (term K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨scalar_safe K,rfl⟩⟩

theorem term_det (K : ℕ) : ClockDeterministic (term K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨scalar_det K,rfl⟩⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreSum
section
namespace XYSort.RAM.Restore
open MS FP PJ Finset
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
theorem sumLoop_safe (K : ℕ) : ClockSafe (sumLoop K) :=
  Bool.and_eq_true_iff.mpr ⟨term_safe K,rfl⟩

theorem sumLoop_det (K : ℕ) : ClockDeterministic (sumLoop K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨term_det K,rfl⟩⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreRow
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
theorem row_safe (K : ℕ) : ClockSafe (row K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨sumLoop_safe K,rfl⟩⟩⟩

theorem row_det (K : ℕ) : ClockDeterministic (row K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨sumLoop_det K,rfl⟩⟩⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreBlock
section
namespace XYSort.RAM.Restore
open MS FP PJ
theorem block_safe (K : ℕ) : ClockSafe (block K) :=
  Bool.and_eq_true_iff.mpr ⟨row_safe K,rfl⟩

theorem block_det (K : ℕ) : ClockDeterministic (block K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨row_det K,rfl⟩⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreRun
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g : ℕ}
theorem run_safe (K : ℕ) : ClockSafe (run K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨block_safe K,Bool.and_eq_true_iff.mpr ⟨rfl,block_safe K⟩⟩⟩⟩

theorem run_det (K : ℕ) : ClockDeterministic (run K) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨block_det K,Bool.and_eq_true_iff.mpr ⟨rfl,block_det K⟩⟩⟩⟩

end XYSort.RAM.Restore
end

-- Solutions.PackedFinish
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap Gap Signed Endpt Finset
variable {n q g k M : ℕ} {s z : Data} {u : Fin q → ℤ} {d : Fin g → ℤ}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+g) → ℤ}
theorem restore_safe : ClockSafe restore := by rfl

theorem restore_det : ClockDeterministic restore := by rfl

end XYSort.RAM.Packed
end

-- Solutions.RestoreFinish
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F} {C : Config}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
theorem finish_safe (H : ℕ) : ClockSafe (finish H) :=
  Bool.and_eq_true_iff.mpr ⟨run_safe H,Packed.restore_safe⟩

theorem finish_det (H : ℕ) : ClockDeterministic (finish H) :=
  Bool.and_eq_true_iff.mpr ⟨run_det H,Packed.restore_det⟩

end
end XYSort.RAM.Restore
end

-- Solutions.RestoreRate
section
namespace XYSort.RAM.Restore
set_option exponentiation.threshold 1100
open Filter Fast Cross
variable {K n q k g Q : ℕ}
def coefficient (K : ℕ) := 100*K*K+1200

theorem scalar_bound {C : Config} (hk : 4^20≤C.K) :
    C.unit^20 ≤ (coefficient C.K)^20*C.W^21 := by
  have h : 2≤C.K := (by decide : 2≤4^20).trans hk
  have w : C.W≤C.wide := Nat.pow_le_pow_left (by omega : C.K≤2*C.K) _
  have p : 0<C.W := Nat.pow_pos (by omega)
  have z : C.wide≤(C.d+1)*C.wide := Nat.le_mul_of_pos_left C.wide (Nat.succ_pos C.d)
  have a : C.unit ≤ coefficient C.K*((C.d+1)*C.wide) := by
    unfold Config.unit Config.mulTime coefficient
    rw [Nat.mul_assoc _ (C.d+1),Nat.add_mul (100*C.K*C.K) 1200,Nat.add_mul (100*C.K*C.K) 1000]
    omega
  have b : (C.d+1)*C.wide ≤ (4*C.K)^C.d := by
    rw [show 4*C.K=2*(2*C.K) by omega,mul_pow 2 (2*C.K)]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have c : (4*C.K)^20 ≤ C.K^21 := by
    rw [mul_pow,pow_succ' C.K 20]
    exact Nat.mul_le_mul_right _ hk
  refine (Nat.pow_le_pow_left a 20).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  refine (Nat.pow_le_pow_left b 20).trans ?_
  rw [←pow_mul,Nat.mul_comm C.d 20,pow_mul]
  exact (Nat.pow_le_pow_left c C.d).trans_eq (by unfold Config.W;rw [←pow_mul,←pow_mul,Nat.mul_comm])

theorem W_bound (hk : 2≤K) (hn : 16≤n) :
    (cfg K n Q).W^10 ≤ (K^10*2^60)*n^6 := by
  obtain ⟨hp,_,hi,_⟩ := rootCeil_bounds hn (by decide : 8≤10)
  have ten : (rootCeil n 10)^10≤2^10*n := by
    by_cases small : rootCeil n 10≤2
    · exact (Nat.pow_le_pow_left small _).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact (Nat.pow_le_pow_left (show rootCeil n 10≤2*(rootCeil n 10-1) by omega) 10).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_left _ hi.le)
  have pad := (depth_bounds hk (Nat.pow_pos hp : 0<(rootCeil n 10)^6)).2.2
  apply (Nat.pow_le_pow_left pad 10).trans
  rw [mul_pow,←pow_mul,Nat.mul_comm 6,pow_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ten 6).trans_eq (by rw [mul_pow,←pow_mul]))

theorem unit_cube (hk : 4^20≤K)
    (size : coefficient K^600*(K^10*2^60)^63≤n) (hn : 16≤n) :
    (cfg K n Q).unit^3≤n^2 := by
  let C := cfg K n Q
  have w := W_bound (Q:=Q) ((by decide : 2≤4^20).trans hk) hn
  have a := scalar_bound (C:=C) hk
  apply (Nat.pow_le_pow_iff_left (by decide : 200≠0)).mp
  calc
    _ = (C.unit^20)^30 := by rw [←pow_mul,←pow_mul]
    _ ≤ (coefficient K^20*C.W^21)^30 := Nat.pow_le_pow_left a _
    _ = coefficient K^600*(C.W^10)^63 := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
    _ ≤ coefficient K^600*((K^10*2^60)*n^6)^63 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
    _ = coefficient K^600*(K^10*2^60)^63*n^378 := by
      rw [mul_pow,←Nat.mul_assoc,←pow_mul]
    _ ≤ n*n^378 := Nat.mul_le_mul_right _ size
    _ ≤ (n^2)^200 := by
      rw [←pow_succ',←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)

theorem cube_small {x : ℕ} (hn : 1≤n) (hx : x^3≤n^2) : x≤n :=
  (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp (hx.trans (Nat.pow_le_pow_right hn (by decide)))

theorem reconstruction_time (C : Config) (hn : 1≤n) (hq : q^3≤n^2) (hk : k≤q)
    (hg : g≤12*n) (hu : C.unit^3≤n^2) : C.cost n q k g≤200000000000*n^2 := by
  have lq := cube_small hn hq
  have lu := cube_small hn hu
  have terms : q*k*C.unit≤n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hq ((Nat.pow_le_pow_left hk 3).trans hq)) hu).trans_eq
      (by ring)
  have rows : (q+g)*(100*(Packed.width n+1))≤156000001300*n^2 := by
    exact (Nat.mul_le_mul (by omega : q+g≤13*n)
      (by unfold Packed.width;omega : 100*(Packed.width n+1)≤12000000100*n)).trans_eq (by ring)
  have gg : g*C.unit≤12*n^2 := (Nat.mul_le_mul hg lu).trans_eq (by ring)
  have pos : 0<n^2 := by positivity
  change 1000+_+(q*k+g)*C.unit≤_
  rw [Nat.add_mul (q*k)]
  omega

set_option maxHeartbeats 1600000 in
theorem eventually_room (K : ℕ) (hk : 8^1000≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Program, 70≤U.factor → Fast.factor K≤U.factor+1 →
      ∀ q k g Q : ℕ, q≤sourceLimit n → k≤q → g≤12*n → 0<Q → Q≤n^3 →
      (cfg K n Q).Room n q k g (radix U n) ∧ (cfg K n Q).W≤n ∧
      (cfg K n Q).cost n q k g≤200000000000*n^2 := by
  filter_upwards [eventually_ge_atTop 2000000000,eventually_ge_atTop K,
    eventually_ge_atTop (coefficient K^600*(K^10*2^60)^63),source_cube] with n hn hK size hs
  intro U hf fac q k g Q hq hkq hg hp hQ
  let C := cfg K n Q
  have h4 : 4^20≤K := (Nat.pow_le_pow_left (by decide : 4≤8) 20).trans
    ((Nat.pow_le_pow_right (by decide : 0<8) (by decide : 20≤1000)).trans hk)
  have h2 : 2≤K := (by decide : 2≤4^20).trans h4
  have hd : 0<C.d := by unfold C cfg depth;simp
  have nq := (Nat.pow_le_pow_left hq 3).trans hs
  have nu := unit_cube (Q:=Q) h4 size (by omega)
  have lq := cube_small (by omega) nq
  have lu : C.unit≤n := cube_small (by omega) nu
  have w : C.W≤n := by unfold Config.unit at lu;omega
  have pos : 0<n := by omega
  have W2 : 2≤C.W := h2.trans (Nat.le_self_pow hd.ne' _)
  have broad : C.wide≤n^2 := by
    have h : 2*K≤K*K := Nat.mul_le_mul_right _ h2
    exact (Nat.pow_le_pow_left h C.d).trans ((by rw [mul_pow] : (K*K)^C.d=K^C.d*K^C.d).le.trans
      ((Nat.mul_le_mul w w).trans_eq (sq _).symm))
  have p25 := Nat.pow_le_pow_right pos (by decide : 2≤5)
  have p35 := Nat.pow_le_pow_right pos (by decide : 3≤5)
  have p36 := Nat.pow_le_pow_right pos (by decide : 3≤6)
  have p212 := Nat.pow_le_pow_right pos (by decide : 2≤12)
  have p12 := Nat.le_self_pow (by decide : 2≠0) n
  have p1 := Nat.mul_le_mul_right n hn
  rw [←sq] at p1
  have p := Nat.mul_le_mul_right (n^2) hn
  rw [←pow_succ',show 2+1=3 by rfl] at p
  have cap (i : ℕ) (hi : i≤69) (c : ℕ) (hc : c≤n) : c*n^i<radix U n :=
    (Nat.mul_le_mul_right _ hc).trans_lt (by rw [←pow_succ'];exact radix_power_lt U n (by omega))
  obtain ⟨sm,rm⟩ := room_polynomial h2 hd (show K^C.d≤(n+1)^1 by rw [pow_one];exact w.trans (by omega))
    (show 1*factor K≤U.factor+1 by simpa using fac)
  obtain ⟨el,ell'⟩ := Request.ell_space (by omega : 32≤n)
  have bl : Packed.base n≤4*n := el.le
  refine ⟨⟨by omega,h2,hd,hp,W2,cap 12 (by decide) 2 (by omega),sm,rm,
      cap 5 (by decide) 345 (by omega),?_,⟨hkq,by omega,hg⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    w,reconstruction_time C (by omega) nq hkq hg nu⟩
  · have lim : 2*K*(2*K)≤4*n^2 := (Nat.mul_le_mul (by omega : 2*K≤2*n)
      (by omega : 2*K≤2*n)).trans_eq (by ring)
    change 3*C.wide+2*((2*K)*(2*K))+2*C.W≤n^5
    omega
  · exact (Nat.mul_le_mul (Nat.mul_le_mul lq (hkq.trans lq)) hQ).trans_eq (by ring)
  · change k*Q+Q≤_
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul (by omega : k+1≤n^2) hQ).trans_eq (by ring)
  · exact (Nat.mul_le_mul (hkq.trans lq) w).trans ((sq _).symm.le.trans p25)
  · exact (Nat.mul_le_mul hg w).trans ((by ring : 12*n*n=12*n^2).le.trans (by omega))
  · exact (Nat.mul_le_mul_left _ ell').trans ((by unfold Packed.width;ring :
      Packed.width n*(4*n)=480000000*n^2).le.trans (by omega))
  · unfold Packed.width
    rw [show 12*n*(120000000*n)=1440000000*n^2 by ring]
    omega
  · apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ w) bl).trans
    rw [show 2*n*n*(4*n)=8*n^3 by ring]
    exact (Nat.mul_le_mul_right _ (by omega : 8≤n)).trans (by
      rw [←pow_succ'];exact Nat.pow_le_pow_right pos (by decide))
  · exact bl.trans (by omega)
  · omega

end XYSort.RAM.Restore
end

-- Solutions.LocalScan
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W m : ℕ} {s z : Data}
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
theorem safe : ClockSafe command := by unfold ClockSafe; rfl

theorem det : ClockDeterministic command := by unfold ClockDeterministic; rfl

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreReady
section
namespace XYSort.RAM.Restore
set_option exponentiation.threshold 1100
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns Filter
open scoped Classical
noncomputable section
variable {n M K l q k d g H B : ℕ} {s z a : Data} {U : Program} {P Q : Fin M → IndexPair n}
theorem large (H : ℕ) (hk : 8^1000≤H) : ∀ᶠ n : ℕ in atTop, Large H n := by
  have low : 2≤H := (show 2≤8^1 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0<8) (by decide : 1≤1000)).trans hk)
  filter_upwards [eventually_ge_atTop 120000000,eventually_room H hk,precision_limit H low]
    with n hn room prec
  exact ⟨hn,room,prec⟩

end
end XYSort.RAM.Restore
end

-- Solutions.RestoreAssemble
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "H₀" => physical n A c₀ R e
local notation "C₀" => (cfg H n B)
theorem assemble_safe (H : ℕ) {core : Cmd} (safe : ClockSafe core) : ClockSafe (assemble H core) :=
  Bool.and_eq_true_iff.mpr ⟨setup_safe H,Bool.and_eq_true_iff.mpr ⟨safe,finish_safe H⟩⟩

theorem assemble_det (H : ℕ) {core : Cmd} (det : ClockDeterministic core) : ClockDeterministic (assemble H core) :=
  Bool.and_eq_true_iff.mpr ⟨setup_det H,Bool.and_eq_true_iff.mpr ⟨det,finish_det H⟩⟩

end
end XYSort.RAM.Restore
end

-- Solutions.LocalShiftScan
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W j a N m Q u : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ} {mode : Bool}
theorem safe : ClockSafe command := by rfl

theorem det : ClockDeterministic command := by rfl

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalExecute
section
namespace XYSort.RAM.Restore.Local
open MS FP Blocks Finset Cut.Columns
open scoped Classical
variable {n W r q : ℕ} {s : Data}
variable {M l : ℕ} {G J good : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes G) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {u : J → ℕ}
    {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
    {e : Order (Bins.plan L α u rep r) n}
    {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
local notation "B" => (Bins.plan L α u rep r)
local notation "D" => (GCols.guide n L e)
variable {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ} {rank : J → ℕ}
theorem full_safe : ClockSafe full := Bool.and_eq_true_iff.mpr ⟨safe,Step.safe⟩

theorem full_det : ClockDeterministic full := Bool.and_eq_true_iff.mpr ⟨det,Step.det⟩

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreComplete
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good J : Finset (Fin M)} {δ : Fin M → ℝ} {L : Bins.Layout (Bins.enumTimes F) δ}
  {α : Fin M → Fin M → ℚ} {u : J → ℕ}
  {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
  {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
  {e : Order (Bins.plan L α u rep r) n}
  {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ} {rank : J → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "A₀" => (Bins.plan L α u rep r)
local notation "H₀" => physical n A₀ c₀ R e
local notation "C₀" => (cfg H n B)
theorem complete_safe (H : ℕ) : ClockSafe (complete H) := assemble_safe H Local.full_safe

theorem complete_det (H : ℕ) : ClockDeterministic (complete H) := assemble_det H Local.full_det

end
end XYSort.RAM.Restore
end

-- Solutions.WLSPlan
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve
noncomputable section
namespace Plan
variable {D : Plan} {n r b j R t a : ℕ} {s z v : Data} {flag : Bool} {right : Bool}
  {M : SquareZ D.L}
theorem Valid.limit (h : D.Valid r b) : b+D.span≤D.limit := by have := h.2.2;omega

end Plan
end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSWork
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree Filter
noncomputable section
theorem Config.two (C : Config) : 2≤C.K :=
  (show 2≤8 by decide).trans ((Nat.le_self_pow (by decide : 1000≠0) _).trans C.large)

def Cheap (C : Config) (k n : ℕ) :=
  ∀ {m q H B D active}, Sizes n m q H D active → ell n≤B → B≤2*minorBits n D →
  (ell n+1:ℝ)*((k:ℝ)*work C n m q B H + 6) ≤
    (n:ℝ)^(if active then (148/100:ℝ) else (1/10:ℝ)) * minorBits n D

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSFormula
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
abbrev Expr := Context → ℕ

def Poly (f : Expr) := ∃ d : ℕ, ∀ x, f x≤(x.n+1)^d

def Short (f : Expr) := ∃ k : ℕ, ∀ x, f x≤k*ell x.n

variable {f g h : Expr} {x : Context} {s z v : Data} {i : ℕ}
theorem Context.log (x : Context) : 2≤ell x.n :=
  (parameter_bounds (show 2≤x.n by have := x.large;omega)).1

theorem Poly.smaller (hf : Poly f) (le : ∀ x, g x≤f x) : Poly g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x => (le x).trans (hd x)⟩

theorem Poly.rad (hf : Poly f) :
    ∃ d : ℕ, ∀ (x : Context) (P : Program), d≤P.factor → f x < radix P x.n := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x P le => (hd x).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (le.trans (Nat.le_succ _))).trans_lt (radix_lower P _))⟩

theorem Poly.const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,fun x => (Nat.lt_two_pow_self (n:=c)).le.trans
    (Nat.pow_le_pow_left (show 2≤x.n+1 by have := x.large;omega) c)⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun x => (Nat.mul_le_mul (hd x) (he x)).trans_eq (pow_add _ _ _).symm⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e+1,fun x => ?_⟩
  rw [pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right _ (by have := x.large;omega : 2≤x.n+1))
  rw [two_mul]
  exact Nat.add_le_add ((hd x).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    ((he x).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

theorem Poly.n : Poly Context.n := ⟨1,by simp⟩

theorem Poly.logSize : Poly (fun x => ell x.n) :=
  ((Poly.const 2).mul Poly.n).smaller fun x =>
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=2*x.n)).le

theorem Short.smaller (hf : Short f) (le : ∀ x, g x≤f x) : Short g := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun x => (le x).trans (hd x)⟩

theorem Short.const (c : ℕ) : Short (fun _ => c) :=
  ⟨c,fun x => Nat.le_mul_of_pos_right _ (by have := x.log;omega)⟩

theorem Short.add (hf : Short f) (hg : Short g) : Short (fun x => f x+g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,fun x => (Nat.add_le_add (hd x) (he x)).trans_eq (add_mul _ _ _).symm⟩

theorem Short.poly (hf : Short f) : Poly f := by
  obtain ⟨d,hd⟩ := hf
  exact ((Poly.const d).mul Poly.logSize).smaller hd

theorem Short.expo (hf : Short f) (b : ℕ) : Poly (fun x => b^f x) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨(b*d)*2,fun x => ?_⟩
  have lp : 2^ell x.n≤(x.n+1)^2 := by
    have h := x.large
    have a : 0<2*x.n := by omega
    have u : 2^ell x.n≤2*(2*x.n) := (Projection.padded_bounds a).2
    nlinarith
  calc
    _ ≤ (2^b)^(d*ell x.n) := (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le (f x)).trans
      (Nat.pow_le_pow_right (by positivity) (hd x))
    _ = (2^ell x.n)^(b*d) := by rw [←pow_mul,←pow_mul];congr 1;ring
    _ ≤ ((x.n+1)^2)^(b*d) := Nat.pow_le_pow_left lp _
    _ = _ := by rw [←pow_mul,mul_comm 2]

theorem Poly.clog (hf : Poly f) {b : ℕ} (hb : 2≤b) : Short (fun x => Nat.clog b (f x)) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d,fun x => Nat.clog_le_of_le_pow ((hd x).trans ?_)⟩
  rw [mul_comm,pow_mul]
  apply Nat.pow_le_pow_left
  have u : 2*x.n≤2^ell x.n := Nat.le_pow_clog (by decide) _
  exact (show x.n+1≤2*x.n by have := x.large;omega).trans (u.trans (Nat.pow_le_pow_left hb _))

def Unchanged (s z : Data) (i : ℕ) := z.mem=s.mem ∧ ∀ j< i, z.reg j=s.reg j

theorem Unchanged.src (h : Unchanged s z i) (hi : 300≤ i) (src : Src x s) : Src x z := by
  obtain ⟨⟨b,c,d⟩,r,H,t,B,m,q⟩ := src
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rw [h.2 _ (by omega)] <;> assumption

theorem Unchanged.next (a : Unchanged s v i) (b : Unchanged v z (i+1)) : Unchanged s z i :=
  ⟨b.1.trans a.1,fun j hj => (b.2 _ (by omega)).trans (a.2 _ hj)⟩

theorem Unchanged.trans (a : Unchanged s v i) (b : Unchanged v z i) : Unchanged s z i :=
  ⟨b.1.trans a.1,fun j hj => (b.2 _ hj).trans (a.2 _ hj)⟩

theorem Unchanged.write (s : Data) (R i a : ℕ) : Unchanged s (s.write R i a) i :=
  ⟨rfl,fun _ hj => if_neg (ne_of_lt hj)⟩

structure Calc (f : Expr) : Prop where
  poly : Poly f
  run : ∀ i, 300≤ i → ∃ (c : Cmd) (k w : ℕ), Clean c ∧
    ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y c s z (k*ell x.n) ∧ Unchanged s z i ∧ z.reg i=f x

theorem Calc.eq (hf : Calc f) (e : ∀ x, f x=g x) : Calc g := (funext e) ▸ hf

theorem ord (hi : 43≤ i) : clockOrdinary i=true := by
  simp [clockOrdinary];omega

theorem Calc.const (a : ℕ) : Calc (fun _ => a) := by
  obtain ⟨w,hw⟩ := (Poly.const a).rad
  refine ⟨Poly.const _,fun i hi => ⟨.const i a,1,w,⟨?_,rfl⟩,?_⟩⟩
  · exact ord (by omega)
  intro x P X Y le s _
  exact ⟨s.write (radix P x.n) i a,⟨1,by have := x.log;omega,fun _ => .prim _⟩,
    .write _ _ _ _,by simp [Data.write,Nat.mod_eq_of_lt (hw x P le)]⟩

theorem Calc.reg (hf : Poly f) (j : ℕ) (hj : clockOrdinary j=true)
    (get : ∀ x s, Src x s → s.reg j=f x) : Calc f := by
  obtain ⟨w,hw⟩ := hf.rad
  refine ⟨hf,fun i hi => ⟨.bin i .add j 9,1,w,
    ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨hj,rfl⟩⟩,?_⟩⟩
  intro x P X Y le s src
  refine ⟨s.write (radix P x.n) i (s.reg j+s.reg 9),⟨1,by have := x.log;omega,fun _ => .prim _⟩,
    .write _ _ _ _,?_⟩
  simp [Data.write,src.base.2.2,get x s src,Nat.mod_eq_of_lt (hw x P le)]

theorem Calc.n : Calc Context.n := Calc.reg Poly.n 0 rfl fun _ _ h => h.base.1

theorem Calc.m : Calc Context.m := Calc.reg (Poly.n.smaller Context.rows) 186 rfl fun _ _ h => h.m

theorem Calc.H : Calc Context.H := Calc.reg (Poly.n.smaller Context.height) 177 rfl fun _ _ h => h.H

theorem Calc.B : Calc Context.B :=
  Calc.reg (((Poly.const 2).mul Poly.n).smaller Context.bits) 183 rfl fun _ _ h => h.B

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalc
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
variable {f g h : Expr} {x : Context} {s z : Data} {i j : ℕ}
theorem cleanIf {c d : Cmd} (hi : clockOrdinary i=true) (hj : clockOrdinary j=true)
    (a : Clean c) (b : Clean d) : Clean (.ifLE i j c d) :=
  ⟨(a.seq b).1,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hi,hj⟩,(a.seq b).2⟩⟩

theorem Calc.binary (hf : Calc f) (hg : Calc g) (hh : Poly h)
    (cmd : ℕ → Cmd) (cl : ∀ i, 300≤ i → Clean (cmd i))
    (ok : ∀ i, 300≤ i → ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ),
      h x<radix P x.n → ∀ s : Data, Src x s → s.reg i=f x → s.reg (i+1)=g x →
      ∃ z, Timed P X Y (cmd i) s z 3 ∧ Unchanged s z i ∧ z.reg i=h x) : Calc h := by
  obtain ⟨w,hw⟩ := hh.rad
  refine ⟨hh,fun i hi => ?_⟩
  obtain ⟨a,k,u,ca,ea⟩ := hf.run i hi
  obtain ⟨b,l,v,cb,eb⟩ := hg.run (i+1) (by omega)
  refine ⟨.seq a (.seq b (cmd i)),k+l+3,w+u+v,ca.seq (cb.seq (cl i hi)),?_⟩
  intro x P X Y le s src
  obtain ⟨y,ey,sy,ry⟩ := ea x P X Y (by omega) s src
  obtain ⟨z,ez,sz,rz⟩ := eb x P X Y (by omega) y (sy.src hi src)
  have keep := sy.next sz
  obtain ⟨t,et,st,rt⟩ := ok i hi x P X Y (hw x P (by omega)) z (keep.src hi src)
    ((sz.2 _ (by omega)).trans ry) rz
  exact ⟨t,(ey.seq (ez.seq et)).weaken (by have := x.log;rw [add_mul,add_mul];omega),
    keep.trans st,rt⟩

theorem Calc.op (hf : Calc f) (hg : Calc g) (hh : Poly h) (o : Op)
    (val : ∀ x R, o.eval R (f x) (g x)=h x) : Calc h := by
  refine hf.binary hg hh (fun i => .bin i o i (i+1)) (fun i hi =>
    ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨ord (by omega),ord (by omega)⟩⟩) ?_
  intro i _ x P X Y cap s _ r₁ r₂
  refine ⟨s.write (radix P x.n) i (o.eval (radix P x.n) (s.reg i) (s.reg (i+1))),
    ⟨1,by decide,fun _ => .prim _⟩,.write _ _ _ _,?_⟩
  simp [Data.write,r₁,r₂,val,Nat.mod_eq_of_lt cap]

theorem Calc.add (hf : Calc f) (hg : Calc g) : Calc (fun x => f x+g x) :=
  hf.op hg (hf.poly.add hg.poly) .add fun _ _ => rfl

theorem Calc.mul (hf : Calc f) (hg : Calc g) : Calc (fun x => f x*g x) :=
  hf.op hg (hf.poly.mul hg.poly) .mul fun _ _ => rfl

theorem Calc.div (hf : Calc f) (hg : Calc g) : Calc (fun x => f x/g x) :=
  hf.op hg (hf.poly.smaller fun x => Nat.div_le_self _ _) .div fun _ _ => rfl

theorem Calc.pow (hf : Calc f) (c : ℕ) : Calc (fun x => f x^c) := by
  induction c with
  | zero => exact (Calc.const 1).eq fun x => (pow_zero _).symm
  | succ c ih => exact (ih.mul hf).eq fun x => (pow_succ _ _).symm

theorem Calc.sub (hf : Calc f) (hg : Calc g) : Calc (fun x => f x-g x) := by
  refine hf.binary hg (hf.poly.smaller fun x => Nat.sub_le _ _)
    (fun i => .ifLE (i+1) i (.bin i .sub i (i+1)) (.const i 0))
    (fun i hi => cleanIf (ord (by omega)) (ord (by omega))
      ⟨ord (by omega),Bool.and_eq_true_iff.mpr ⟨ord (by omega),ord (by omega)⟩⟩
      ⟨ord (by omega),rfl⟩) ?_
  intro i _ x P X Y cap s _ r₁ r₂
  by_cases h : s.reg (i+1)≤s.reg i
  · let z := s.write (radix P x.n) i (s.reg i+radix P x.n-s.reg (i+1))
    have v : Timed P X Y (.bin i .sub i (i+1)) s z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    refine ⟨z,(v.yes h).weaken (by decide),.write _ _ _ _,?_⟩
    have eq : s.reg i+radix P x.n-s.reg (i+1)=f x-g x+radix P x.n := by omega
    simp only [z,Data.write,if_true,eq,Nat.add_mod_right,Nat.mod_eq_of_lt cap]
  · let z := s.write (radix P x.n) i 0
    have v : Timed P X Y (.const i 0) s z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    exact ⟨z,v.no h,.write _ _ _ _,by simp [z,Data.write];omega⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcLog
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
namespace LogLoop
def setup (i b : ℕ) := Cmd.seq (.const (i+1) 1) (.seq (.const (i+2) 0) (.const (i+3) b))

def step (i : ℕ) := Cmd.seq (.bin (i+1) .mul (i+1) (i+3)) (.bin (i+2) .add (i+2) 1)

def loop (i : ℕ) := Cmd.whileLE (i+1) i (step i)

def run (i b : ℕ) :=
  Cmd.seq (setup i b) (.seq (loop i) (.bin i .add (i+2) 9))

variable {i k b n h : ℕ} {s v z : Data}
theorem clean (hi : 300≤ i) (b : ℕ) : Clean (run i b) := by
  simp [Clean,ClockSafe,ClockDeterministic,run,setup,loop,step,Cmd.clockSafe,
    Cmd.clockDeterministic,Prim.clockSafe,Prim.clockDeterministic,clockOrdinary]
  all_goals omega

structure State (i b h k : ℕ) (z : Data) : Prop where
  bound : z.reg i=h-1
  power : z.reg (i+1)=b^k
  index : z.reg (i+2)=k
  base : z.reg (i+3)=b

variable (P : Program) (X Y : Fin n → ℝ)
theorem go (hi : 300≤ i) (hb : 2≤b)
    (fit : b+b^Nat.clog b h+Nat.clog b h<radix P n)
    (one : s.reg 1=1) (init : State i b h 0 s) (hk : k≤Nat.clog b h) :
    ∃ z, Advance P X Y (loop i) s z (4*k) ∧ Unchanged s z i ∧ State i b h k z := by
  induction k with
  | zero => exact ⟨s,fun _ _ ex => by rwa [mul_zero,zero_add],⟨rfl,fun _ _ => rfl⟩,init⟩
  | succ k ih =>
    obtain ⟨v,ev,sv,rv⟩ := ih (by omega)
    have small : b^k<h := (Nat.lt_clog_iff_pow_lt hb).mp hk
    have cond : v.reg (i+1)≤v.reg i := by rw [rv.power,rv.bound];omega
    let w := v.write (radix P n) (i+1) (v.reg (i+1)*v.reg (i+3))
    let z := w.write (radix P n) (i+2) (w.reg (i+2)+w.reg 1)
    have body : Timed P X Y (step i) v z 2 :=
      ⟨1+1,le_rfl,fun _ => .seq (.prim _) (.prim _)⟩
    have pw := Nat.pow_le_pow_right (by omega : 0<b) hk
    have val : v.reg 1=1 := (sv.2 1 (by omega)).trans one
    refine ⟨z,(ev.trans (body.advance cond)).weaken (by omega),
      (sv.next (.write _ _ _ _)).trans ⟨rfl,fun _ hj => if_neg (by omega)⟩,?_⟩
    constructor <;> simp [z,w,Data.write,show i≠0 by omega,rv.bound,rv.power,rv.base,
      rv.index,val,←pow_succ,Nat.mod_eq_of_lt (show b^(k+1)<radix P n by omega),
      Nat.mod_eq_of_lt (show k+1<radix P n by omega)]

theorem execute (hi : 300≤ i) (hb : 2≤b)
    (fit : b+b^Nat.clog b h+Nat.clog b h<radix P n) (one : s.reg 1=1)
    (zero : s.reg 9=0) (arg : s.reg i=h-1) :
    ∃ z, Timed P X Y (run i b) s z (4*Nat.clog b h+6) ∧ Unchanged s z i ∧
      z.reg i=Nat.clog b h := by
  let v := ((s.write (radix P n) (i+1) 1).write (radix P n) (i+2) 0).write (radix P n) (i+3) b
  have init : Timed P X Y (setup i b) s v 3 :=
    ⟨1+(1+1),le_rfl,fun _ => .seq (.prim _) (.seq (.prim _) (.prim _))⟩
  have sv : Unchanged s v i := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [v,Data.write,show j≠i+1 by omega,show j≠i+2 by omega,show j≠i+3 by omega]
  have st : State i b h 0 v := by
    constructor <;> simp [v,Data.write,arg,Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show b<radix P n by omega)]
  obtain ⟨w,ew,sw,rw'⟩ := go P X Y hi hb fit ((sv.2 _ (by omega)).trans one) st le_rfl
  have top : h≤b^Nat.clog b h := Nat.le_pow_clog hb _
  have pos : 0<b^Nat.clog b h := Nat.pow_pos (by omega)
  have stop : Timed P X Y (loop i) w w 2 :=
    ⟨2,le_rfl,fun _ => .whileFalse (by rw [rw'.power,rw'.bound];omega)⟩
  let z := w.write (radix P n) i (w.reg (i+2)+w.reg 9)
  have close : Timed P X Y (.bin i .add (i+2) 9) w z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  refine ⟨z,(init.seq ((ew _ _ stop).seq close)).weaken (by omega),
    (sv.trans sw).trans (.write _ _ _ _),?_⟩
  simp [z,Data.write,rw'.index,(sv.trans sw).2 9 (by omega),zero,
    Nat.mod_eq_of_lt (show Nat.clog b h<radix P n by omega)]

end LogLoop
variable {f : Expr} {b : ℕ}
theorem Calc.clog (hf : Calc f) (hb : 2≤b) : Calc (fun x => Nat.clog b (f x)) := by
  have h := hf.poly.clog hb
  obtain ⟨w,hw⟩ := (((Poly.const b).add (h.expo b)).add h.poly).rad
  refine ⟨h.poly,fun i hi => ?_⟩
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,k,v,ca,ea⟩ := (hf.sub (.const 1)).run i hi
  refine ⟨.seq a (LogLoop.run i b),k+4*u+6,v+w,ca.seq (LogLoop.clean hi b),?_⟩
  intro x P X Y le s src
  obtain ⟨y,ey,sy,ry⟩ := ea x P X Y (by omega) s src
  have base := (sy.src hi src).base
  obtain ⟨z,ez,sz,rz⟩ := LogLoop.execute P X Y hi hb (hw x P (by omega)) base.2.1 base.2.2 ry
  exact ⟨z,(ey.seq ez).weaken (by have := x.log;have h := hu x;dsimp only at h;rw [add_mul,add_mul,mul_assoc];omega),
    sy.trans sz,rz⟩

theorem Calc.exp2 (hf : Calc f) (h : Short f) : Calc (fun x => 2^f x) :=
  (Calc.const 1).op hf (h.expo 2) .shl (fun _ _ => by simp [Op.eval,Nat.shiftLeft_eq])

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcVars
section
namespace XYSort.RAM.FP.WLS.Block
open MS Projection NormalSolve TrialParams
noncomputable section
def Context.a (x : Context) := 30*ell x.n

def Context.f (x : Context) := inputFrac x.n x.m x.B x.H

namespace Calc
theorem ell' : Calc fun x => ell x.n := ((const 2).mul n).clog (by decide)

theorem a : Calc Context.a := (const 30).mul ell'

theorem a_short : Short Context.a := ⟨30,fun _ => le_rfl⟩

theorem exp_m : Calc fun x => TrialParams.exponent x.m :=
  (const 3).add (((m.clog (by decide : 2≤2)).add (const 1)).div (const 2))

theorem exp_short : Short fun x => TrialParams.exponent x.m :=
  (Short.const 3).add (((m.poly.clog (by decide : 2≤2)).add (.const 1)).smaller
    fun _ => Nat.div_le_self _ _)

theorem T : Calc Context.T := (((const 512).mul B).mul H).mul (exp_m.exp2 exp_short)

theorem h : Calc Context.h := T.clog (by decide)

theorem h_short : Short Context.h := T.poly.clog (by decide)

theorem pad : Calc fun x => padded x.T := h.exp2 h_short

variable {f g u : Expr}
theorem entry (hf : Calc f) : Calc fun x => entryBits x.m (f x) :=
  (hf.add (((const 2).mul m).clog (by decide : 2≤2))).add (const 2)

theorem entry_short (hf : Short f) : Short fun x => entryBits x.m (f x) :=
  (hf.add (((const 2).mul m).poly.clog (by decide : 2≤2))).add (.const 2)

theorem inp (hf : Calc f) : Calc fun x => inputBits x.m (f x) :=
  (hf.add (m.clog (by decide : 2≤2))).add (const 4)

theorem bit (hf : Calc f) : Calc fun x => bits x.a (f x) :=
  a.add ((const 64).mul hf)

theorem grid' (hf : Calc f) (sf : Short f) : Calc fun x => grid x.m x.a (f x) :=
  (hf.exp2 sf).bit.entry

theorem unit : Calc fun x => factorBits x.m x.a := a.add exp_m

theorem unit_short : Short fun x => factorBits x.m x.a := a_short.add exp_short

theorem initial : Calc Context.i := pad.bit

theorem frac : Calc Context.f := initial.inp

theorem width : Calc Context.p := (B.add frac).add (const 2)

end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcBoard
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree
noncomputable section
namespace Context
end Context
open Context
namespace Calc
variable {f g u : Expr}
theorem bias' : Calc fun x => (bias x.m x.a (grid x.m x.a 0)).toNat := by
  let u := fun x : Context => grid x.m x.a 0
  have eu : Calc u := (const 0).grid' (.const 0)
  have su : Short u := entry_short (a_short.add (.const (64*2^0)))
  have g := (eu.sub a)
  have sg := su.smaller (g:=fun x => u x-x.a) (fun x => Nat.sub_le _ _)
  refine (((eu.exp2 su).add ((unit.exp2 unit_short).mul (g.exp2 sg))).sub
    ((m.mul (g.exp2 sg)).add ((g.sub (const 1)).exp2
      (sg.smaller (fun _ => Nat.sub_le _ _))))).eq ?_
  intro x
  unfold bias
  change _ = ((2:ℤ)^u x+(_-_)*2^(u x-x.a)-2^(u x-x.a-1)).toNat
  rw [sub_mul,←add_sub_assoc,sub_sub]
  norm_cast
  rw [Int.subNatNat_eq_coe,Int.toNat_sub]

theorem cutoff' : Calc fun x => (cutoff x.m x.a).toNat := by
  refine ((unit.exp2 unit_short).add ((a.exp2 a_short).div (const 3))).eq ?_
  intro x
  unfold cutoff
  norm_cast

end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSSupply
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack
noncomputable section
abbrev Bindings := List (ℕ × Expr)

def Good (bs : Bindings) :=
  (bs.map Prod.fst).Nodup ∧ ∀ j∈bs.map Prod.fst, 97≤j ∧ (j≤175 ∨ 181≤j ∧ j≤185 ∧ j≠183)

def Loadable : Bindings → Prop
  | [] => True
  | (_,f)::xs => Calc f ∧ Loadable xs

def Loaded (x : Context) (R : ℕ) (s : Data) : Bindings → Prop
  | [] => True
  | (i,f)::xs => Reads s R i (f x) ∧ Loaded x R s xs

def SetUp (x : Context) (R : ℕ) (s z : Data) (bs : Bindings) :=
  z.mem=s.mem ∧ (∀ j<300, j∉bs.map Prod.fst → z.reg j=s.reg j) ∧ Loaded x R z bs

def Supply (bs : Bindings) :=
  ∃ (c : Cmd) (k w : ℕ), Clean c ∧
    ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y c s z (k*ell x.n) ∧ SetUp x (radix P x.n) s z bs

variable {bs : Bindings} {x : Context} {s v z : Data} {R i j : ℕ} {f : Expr}
theorem Loaded.move (h : Loaded x R s bs) (st : ∀ j∈bs.map Prod.fst, z.reg j=s.reg j) :
    Loaded x R z bs := by
  induction bs with
  | nil => trivial
  | cons p tail ih =>
    obtain ⟨i,f⟩ := p
    exact ⟨⟨h.1.1,(st i (by simp)).trans h.1.2.1,h.1.2.2⟩,
      ih h.2 (fun j hj => st _ (List.mem_cons_of_mem _ hj))⟩

theorem SetUp.keep (h : SetUp x R s z bs) (good : Good bs) : Keep s z := by
  intro j hj
  unfold Fixed at hj
  apply h.2.1 j (by omega)
  intro mem
  have := good.2 _ mem
  omega

theorem SetUp.src (h : SetUp x R s z bs) (good : Good bs) (src : Src x s) : Src x z := by
  obtain ⟨⟨a,b,c⟩,r,H,t,B,m,q⟩ := src
  have get (j : ℕ) (hj : j<97 ∨ j=176 ∨ j=177 ∨ j=179 ∨ j=183 ∨ j=186 ∨ j=187) :
      z.reg j=s.reg j := h.2.1 j (by omega) (by intro mem;have := good.2 j mem;omega)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> rw [get _ (by decide)] <;> assumption

theorem supply (good : Good bs) (doable : Loadable bs) : Supply bs := by
  induction bs with
  | nil =>
    exact ⟨.skip,0,0,⟨rfl,rfl⟩,fun _ _ _ _ _ s _ =>
      ⟨s,⟨0,Nat.zero_le _,fun _ => .skip⟩,rfl,fun _ _ _ => rfl,trivial⟩⟩
  | cons p tail ih =>
    obtain ⟨i,f⟩ := p
    obtain ⟨ni,gd⟩ := List.nodup_cons.mp good.1
    have valid : Good tail := ⟨gd,fun _ h => good.2 _ (List.mem_cons_of_mem _ h)⟩
    have bd := good.2 i (by simp)
    obtain ⟨a,k,u,ca,ea⟩ := ih valid doable.2
    obtain ⟨b,l,v,cb,eb⟩ := doable.1.run 300 le_rfl
    obtain ⟨w,hw⟩ := doable.1.poly.rad
    have ci : Clean (.bin i .add 300 9) := ⟨ord (by omega),rfl⟩
    refine ⟨.seq a (.seq b (.bin i .add 300 9)),k+l+1,u+v+w,ca.seq (cb.seq ci),?_⟩
    intro x P X Y le s src
    obtain ⟨y,ey,sy⟩ := ea x P X Y (by omega) s src
    obtain ⟨t,et,st,rt⟩ := eb x P X Y (by omega) y (sy.src valid src)
    let z := t.write (radix P x.n) i (t.reg 300+t.reg 9)
    have ez : Timed P X Y (.bin i .add 300 9) t z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
    have fix (j : ℕ) (hj : j<300) (ne : j≠i) : z.reg j=y.reg j :=
      (if_neg ne : z.reg j=t.reg j).trans (st.2 j hj)
    have hi := hw x P (by omega)
    have zero := (st.src le_rfl (sy.src valid src)).base.2.2
    refine ⟨z,(ey.seq (et.seq ez)).weaken (by have := x.log;rw [add_mul,add_mul];omega),
      st.1.trans sy.1,?_,⟨Or.inr bd.1,?_,hi⟩,sy.2.2.move ?_⟩
    · intro j hj notin
      simp only [List.map,List.mem_cons,not_or] at notin
      exact (fix j hj notin.1).trans (sy.2.1 _ hj notin.2)
    · simp [z,Data.write,rt,zero,Nat.mod_eq_of_lt hi]
    · intro j hj
      exact fix j (by have := valid.2 j hj;omega) (by intro eq;rw [eq] at hj;exact ni hj)

theorem Keep.refl (s : Data) : Keep s s := fun _ _ => rfl

theorem Keep.trans (a : Keep s v) (b : Keep v z) : Keep s z :=
  fun j hj => (b j hj).trans (a j hj)

theorem Keep.of_stable (st : Stable s z j) (low : j<177) : Keep s z :=
  fun _ hj => st _ (by unfold Fixed at hj;omega)

theorem Frame.refl (n : ℕ) (s : Data) : Frame n s s := fun _ _ => rfl

theorem Frame.trans {n : ℕ} (a : Frame n s v) (b : Frame n v z) : Frame n s z :=
  fun j hj => (b j hj).trans (a j hj)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSDemand
section
namespace XYSort.RAM.FP.WLS.Block
open Projection NormalSolve TrialParams
noncomputable section
variable {n m q H B T i : ℕ}
theorem precision_demand (hn : 32≤n) (hm : m≤n) (hq : q≤m) (ht : 0<T)
    (hi : i≤100*(ell n*T)) :
    8*ibits m q (30*ell n) i+16 ≤ 1000000*ell n^3*T ∧
    8*gbits m q i+16 ≤ 1000000*ell n^3*T := by
  let u := ell n
  change i≤100*(u*T) at hi
  have hu : 2≤u := (parameter_bounds (by omega : 2≤n)).1
  have c : Nat.clog 2 m≤u := Nat.clog_mono_right _ (by omega : m≤2*n)
  have e : Nat.clog 2 (2*m)≤u := Nat.clog_mono_right _ (by omega : 2*m≤2*n)
  have d : Schur.depth (m+q)≤u := Nat.clog_mono_right _ (by omega : m+q≤2*n)
  have d' : Schur.depth q≤u := Nat.clog_mono_right _ (by omega : q≤2*n)
  have f : factorBits m (30*ell n) ≤ 35*u := by unfold factorBits TrialParams.exponent;omega
  have a := Nat.le_mul_of_pos_right u ht
  have b : u*T≤u*(u*T) := Nat.le_mul_of_pos_left _ (by omega)
  have r : u*(u*T) ≤ u^3*T := by
    rw [←mul_assoc,←sq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
  have r' := Nat.mul_le_mul f hi
  change _ ≤ 35*u*(100*(u*T)) at r'
  rw [show 35*u*(100*(u*T))=3500*(u*(u*T)) by ring] at r'
  have input : extra m (30*ell n) i≤20000*(u^3*T) := by unfold extra entryBits;omega
  have input' : 2*inputBits m i+entryBits m i≤20000*(u^3*T) := by
    unfold inputBits entryBits;omega
  have margin (j : ℕ) (hj : j≤u) : 16*(i+i+1)*(j+1)^2≤20000*(u^3*T) := by
    have lim : 16*(i+i+1)≤16*(201*(u*T)) := by omega
    have le := Nat.mul_le_mul lim (Nat.pow_le_pow_left (by omega : j+1≤2*u) 2)
    rw [show 16*(201*(u*T))*(2*u)^2=12864*(u^3*T) by ring] at le
    omega
  have hi' := (Schur.dyadic_size (m+q) i i (extra m (30*ell n) i)).2
  have hg' := (Schur.dyadic_size q i i (2*inputBits m i+entryBits m i)).2
  have ha := margin _ d
  have ha' := margin _ d'
  unfold ibits gbits
  rw [mul_assoc 1000000]
  change _ ≤ 1000000*(u^3*T) ∧ _ ≤ 1000000*(u^3*T)
  omega

theorem level_demand (C : Config) (hn : 32≤n) (hm : m≤n) (hq : q≤m) (B H r : ℕ) :
    8*(plan C n m q B H).level r+16 ≤ 1000000*ell n^3*2^r := by
  have hu := (parameter_bounds (by omega : 2≤n)).1
  have lo := Nat.le_mul_of_pos_right (ell n) (Nat.two_pow_pos r)
  have hi := Nat.le_mul_of_pos_left (2^r) (by omega : 0<ell n)
  have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le r 1)
  exact (precision_demand hn hm hq (Nat.two_pow_pos r)
    (i:=middle (30*ell n) (r-1)) (by unfold middle inverseBits bits;omega)).1

theorem budget_le_pad (hn : 32≤n) (m : ℕ) (hb : ell n≤B) (hh : 0<H) :
    B≤padded (length m B H) := by
  have hu := (parameter_bounds (by omega : 2≤n)).1
  have ht : B≤length m B H :=
    ((Nat.le_mul_of_pos_left _ (by decide : 0<512)).trans (Nat.le_mul_of_pos_right _ hh)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ht.trans (padded_bounds (show 0<length m B H by omega)).1

theorem first_demand (C : Config) (hn : 32≤n) (hm : m≤n) (hq : q≤m) (hb : ell n≤B) (hh : 0<H) :
    8*(first C n m q B H).b+16 ≤ 1000000*ell n^3*2^(plan C n m q B H).height := by
  have hu := (parameter_bounds (by omega : 2≤n)).1
  have p := budget_le_pad hn m hb hh
  have ht : 0<padded (length m B H) := by omega
  have lo := Nat.le_mul_of_pos_right (ell n) ht
  have hi := Nat.le_mul_of_pos_left (padded (length m B H)) (by omega : 0<ell n)
  have ht2 := Nat.mul_le_mul_right (padded (length m B H)) hu
  exact (precision_demand hn hm hq ht (i:=startBits m n B H+6*B+4)
    (by unfold startBits bits;omega)).2

theorem last_demand (C : Config) (hn : 32≤n) (hm : m≤n) (hq : q≤m) (hb : ell n≤B) (hh : 0<H) :
    8*(last C n m q B H).b+16 ≤ 1000000*ell n^3*2^(plan C n m q B H).height := by
  have hu := (parameter_bounds (by omega : 2≤n)).1
  have p := budget_le_pad hn m hb hh
  have ht : 0<padded (length m B H) := by omega
  have lo := Nat.le_mul_of_pos_right (ell n) ht
  have hi := Nat.le_mul_of_pos_left (padded (length m B H)) (by omega : 0<ell n)
  have ht2 := Nat.mul_le_mul_right (padded (length m B H)) hu
  exact (precision_demand hn hm hq ht (i:=finalBits (30*ell n) (length m B H) B)
    (by unfold finalBits inverseBits;omega)).1

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSTrialRoom
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
def Space (C : Config) (w n : ℕ) :=
  ∀ (P : Program), w≤P.factor →
  ∀ (x : Context), x.n=n → x.r=0 → x.t+x.q*x.w≤ inputAt x.n →
  ∀ {d : ℝ} {active : Bool}, Sizes x.n x.m x.q x.H d active →
  ell x.n≤x.B → x.B≤2*minorBits x.n d → Room C x (radix P n)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSAsk
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
variable {x : Context} {s a b z : Data} {n t B q : ℕ}
def askPins : Bindings :=
  [(181,fun x => inputAt x.n),(182,Context.p),(184,Context.f),(185,fun x => inputScratch x.n)]

theorem pins_good : Good askPins := by
  unfold Good askPins
  simp only [List.map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · decide
  · intro i hi;omega

theorem ask_supply : Supply askPins :=
  supply pins_good ⟨Calc.n.pow 50,Calc.width,Calc.frac,Calc.n.pow 52,trivial⟩

theorem base_of_keep (bs : Base n s) (h : Keep s z) : Base n z :=
  ⟨(h _ (by unfold Fixed;decide)).trans bs.1,(h _ (by unfold Fixed;decide)).trans bs.2.1,
    (h _ (by unfold Fixed;decide)).trans bs.2.2⟩

theorem Returned.before {y : Fin q → ℤ} (r : Returned n a z t B y) (h : Keep s a)
    (m : Frame n s a) : Returned n s z t B y :=
  ⟨h.trans r.keep,r.flag,r.bits,fun i hi sep => (r.frame i hi sep).trans (m i hi),r.value⟩

theorem prepend {y : Option (Fin x.q → ℤ)} (h : Keep s a) (f : Frame x.n s a)
    (v : Outcome x a z y) : Outcome x s z y := by
  cases y with
  | none => exact ⟨h.trans v.1,v.2.1,v.2.2.1,f.trans v.2.2.2⟩
  | some y => exact Returned.before v h f

structure Params (x : Context) (s : Data) : Prop where
  base : Base x.n s
  H : s.reg 177=x.H
  t : s.reg 179=x.t
  m : s.reg 186=x.m
  q : s.reg 187=x.q

theorem Params.move (p : Params x s) (h : Keep s z) : Params x z :=
  ⟨base_of_keep p.base h,(h _ (by unfold Fixed;decide)).trans p.H,
    (h _ (by unfold Fixed;decide)).trans p.t,(h _ (by unfold Fixed;decide)).trans p.m,
    (h _ (by unfold Fixed;decide)).trans p.q⟩

def beginAsk := Cmd.seq (.const 176 0) (.bin 183 .add 141 9)

def reject := Cmd.seq (.const 140 0) (.bin 141 .add 183 9)

def dispatch (body : Cmd) := Cmd.seq (.const 176 0) (.ifLE 189 9 body reject)

theorem dispatch_clean {body : Cmd} (h : Clean body) : Clean (dispatch body) := by
  apply Clean.seq (by exact ⟨rfl,rfl⟩)
  simp only [Clean,ClockSafe,ClockDeterministic,Cmd.clockSafe,Cmd.clockDeterministic,
    Bool.and_eq_true] at h ⊢
  repeat' first | exact h.1 | exact h.2 | constructor

variable (U : Program) (X Y : Fin x.n → ℝ)
theorem beginAsk_run (p : Params x s) (b : s.reg 141=x.B) (r : x.r=0) (fit : x.B<radix U x.n) :
    ∃ z, Timed U X Y beginAsk s z 2 ∧ Keep s z ∧ z.mem=s.mem ∧ Src x z := by
  let a := s.write (radix U x.n) 176 0
  let z := a.write (radix U x.n) 183 (a.reg 141+a.reg 9)
  have ea : Timed U X Y (.const 176 0) s a 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed U X Y (.bin 183 .add 141 9) a z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have h : Keep s z := by
    intro j hj
    unfold Fixed at hj
    simp only [z,a,Data.write,if_false,show j≠176 by omega,show j≠183 by omega]
  have q := p.move h
  refine ⟨z,ea.seq ez,h,rfl,q.base,?_,q.H,q.t,?_,q.m,q.q⟩
  · exact (Nat.zero_mod _).trans r.symm
  · simp [z,a,Data.write,b,p.base.2.2,Nat.mod_eq_of_lt fit]

theorem reject_run (p : Params x s) (b : s.reg 183=x.B) (fit : x.B<radix U x.n) :
    ∃ z, Timed U X Y reject s z 2 ∧ Outcome x s z none := by
  let a := s.write (radix U x.n) 140 0
  let z := a.write (radix U x.n) 141 (a.reg 183+a.reg 9)
  have ea : Timed U X Y (.const 140 0) s a 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ez : Timed U X Y (.bin 141 .add 183 9) a z 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  refine ⟨z,ea.seq ez,?_,Nat.zero_mod _,?_,fun _ _ => rfl⟩
  · intro j hj
    unfold Fixed at hj
    simp only [z,a,Data.write,if_false,show j≠140 by omega,show j≠141 by omega]
  · simp [z,a,Data.write,b,p.base.2.2,Nat.mod_eq_of_lt fit]

theorem ask_of_load (load : Loaded x (radix U x.n) s askPins) (src : Src x s) :
    Ask s x.n x.B x.m x.q x.H :=
  ⟨src.base,src.H,load.1.2.1,load.2.1.2.1,src.B,load.2.2.1.2.1,load.2.2.2.1.2.1,src.m,src.q⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSDriver
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
variable {x : Context} {C : Config} {s z : Data} {U : Program} {X Y : Fin x.n → ℝ}
    {m q n k w u a B cost : ℕ} {M : Fin x.m → Fin x.q → ℝ} {D : ℝ}
    {body oracle fill : Cmd} {I : Data → Prop}
theorem dispatch_run (run : OneTrial C body k w) (hf : w≤U.factor)
    (room : Room C x (radix U x.n)) (pos : 0<x.H) (fit : x.B<radix U x.n)
    (p : Params x s) (b : s.reg 183=x.B)
    (test : s.reg 189=0 ↔ FitsInput M x.B)
    (rect : FitsInput M x.B → Rect s x.p (inputAt x.n) (x.q*x.p) x.p (inputZ M x.i)) :
    ∃ z, Timed U X Y (dispatch body) s z (k*work C x.n x.m x.q x.B x.H+5) ∧
      Outcome x s z (actual M x.n x.B x.H) := by
  let y := s.write (radix U x.n) 176 0
  have ey : Timed U X Y (.const 176 0) s y 1 := ⟨1,le_rfl,fun _ => .prim _⟩
  have ky : Keep s y := Keep.of_stable (j:=176)
    (fun j hj => if_neg (by omega)) (by decide)
  have fy : Frame x.n s y := fun _ _ => rfl
  have py := p.move ky
  have by' : y.reg 183=x.B := b
  have y9 := py.base.2.2
  have y189 : y.reg 189=s.reg 189 := rfl
  by_cases ok : FitsInput M x.B
  · have src : Src x y :=
      ⟨py.base,(Nat.zero_mod _).trans room.rank.symm,py.H,py.t,by',py.m,py.q⟩
    obtain ⟨z,ez,hz⟩ := run x U X Y hf room y src M ⟨ok,rect ok⟩
    have guard : y.reg 189≤y.reg 9 := by rw [y189,test.mpr ok,y9]
    exact ⟨z,(ey.seq (ez.yes guard)).weaken (by omega),prepend ky fy hz⟩
  · have miss : actual M x.n x.B x.H=none := by
      rw [←trialZ_eq (eligible:=false) M pos x.n x.B
        ⟨fun h => by contradiction,fun h => (ok h).elim⟩]
      rfl
    obtain ⟨z,ez,hz⟩ := reject_run U X Y py by' fit
    have guard : ¬y.reg 189≤y.reg 9 := by have := mt test.mp ok;omega
    rw [miss]
    exact ⟨z,(ey.seq (ez.no guard)).weaken (by omega),prepend ky fy hz⟩

def driver (fill oracle body : Cmd) :=
  Cmd.seq beginAsk (.seq fill (.seq oracle (dispatch body)))

theorem driver_clean (cf : Clean fill) (co : Clean oracle) (cb : Clean body) :
    Clean (driver fill oracle body) :=
  Clean.seq ⟨rfl,rfl⟩ (cf.seq (co.seq (dispatch_clean cb)))

def FillDriver (fill : Cmd) (u a : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), a≤P.factor →
    ∀ s, Src x s → ∃ z, Timed P X Y fill s z (u*ell x.n) ∧ SetUp x (radix P x.n) s z askPins

theorem work_le (C : Config) (n m q B H : ℕ) :
    ell n+1 ≤ work C n m q B H := by
  have e := Nat.le_self_pow (show 2≠0 by decide) (ell n+1)
  unfold work
  dsimp only
  omega

set_option maxHeartbeats 1250000 in
theorem driver_run (run : OneTrial C body k w) (hf : w≤U.factor)
    (load : FillDriver fill u a) (ha : a≤U.factor)
    (room : Room C x (radix U x.n)) (pos : 0<x.H) (fit : x.B<radix U x.n)
    (p : Params x s) (b : s.reg 141=x.B)
    (pers : Persistent x.n I) (prev : I s)
    (ask : Oracle U X Y oracle I M D x.H cost) (hi : x.B≤2*minorBits x.n D) :
    ∃ z, Timed U X Y (driver fill oracle body) s z
      ((k+u+7)*work C x.n x.m x.q x.B x.H+cost) ∧ Outcome x s z (actual M x.n x.B x.H) := by
  obtain ⟨y,ey,ky,my,src⟩ := beginAsk_run U X Y p b room.rank fit
  obtain ⟨v,ev,sv⟩ := load x U X Y ha y src
  have kv := ky.trans (sv.keep pins_good)
  have fv : Frame x.n s v := fun i _ => congrFun (sv.1.trans my) _
  have pv := ask_of_load U sv.2.2 (sv.src pins_good src)
  obtain ⟨r,er,kr,fr,r183,test,rect⟩ := ask x.B room.lo hi v (pers _ _ prev kv fv) pv
  have keep := kv.trans kr
  obtain ⟨z,ez,hz⟩ := dispatch_run (X:=X) (Y:=Y) run hf room pos fit (p.move keep) r183 test rect
  refine ⟨z,(ey.seq (ev.seq (er.seq ez))).weaken ?_,prepend keep (fv.trans fr) hz⟩
  have small := work_le C x.n x.m x.q x.B x.H
  have less := Nat.mul_le_mul_left u ((Nat.le_succ _).trans small)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSWhile
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve Guesses
noncomputable section
variable {C : Config} {s z : Data} {U : Program} {n m q k w u a H t B cost : ℕ}
  {X Y : Fin n → ℝ} {M : Fin m → Fin q → ℝ} {D : ℝ}
  {body oracle fill : Cmd} {I : Data → Prop} {active : Bool}
theorem Sizes.bits_le (params : Sizes n m q H D active) (hn : 32≤n) : minorBits n D≤n := by
  have le := params.bits.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤n by omega)) (by norm_num : (52/100:ℝ)≤1))
  rw [Real.rpow_one] at le
  exact Nat.cast_le.mp le

def Continues (n : ℕ) (s z : Data) := Keep s z ∧ Frame n s z

theorem Continues.after {a : Data} (prev : Continues n s a)
    (out : Keep a z) (f : Frame n a z) (R B : ℕ) : Continues n s (Guesses.next R B z) := by
  refine ⟨?_,prev.2.trans f⟩
  intro j hj
  unfold Fixed at hj
  exact (show (Guesses.next R B z).reg j=z.reg j from if_neg (by omega)).trans
    ((out _ hj).trans (prev.1 _ hj))

theorem loop_spec {d : ℕ} (run : OneTrial C body k w) (hf : w≤U.factor)
    (load : FillDriver fill u a) (ha : a≤U.factor)
    (space : Space C d n) (hf' : d≤U.factor) (hn : 32≤n)
    (fit : 2*minorBits n D<radix U n)
    (pers : Persistent n I) (prev : I s)
    (ask : Oracle U X Y oracle I M D H cost) (params : Sizes n m q H D active)
    (dest : t+q*outputWidth (2*minorBits n D) ≤ inputAt n)
    (init : Initial s n m q H t) :
    TrialSpec U X Y (driver fill oracle body) M (Continues n s)
      (fun B y z => Returned n s z t B y) (fun B => (k+u+7)*work C n m q B H+cost)
      n H (minorBits n D) := by
  intro B lo hi v start
  obtain ⟨c,_,_,b⟩ := start
  obtain ⟨_,rows,pos,hg,_⟩ := params.basic hn
  have hb := params.bits_le hn
  let x : Context := ⟨n,m,q,H,B,t,0,hn,rows,params.columns,hg,by omega,by
    change t≤ inputAt n;omega,Nat.zero_le _⟩
  have p : Params x s := ⟨init.base,init.height,init.output,init.rows,init.cols⟩
  have top : x.t+x.q*x.w≤ inputAt x.n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (show outputWidth B≤outputWidth (2*minorBits n D) by unfold outputWidth;omega)) t).trans dest
  have room := space U hf' x rfl rfl top params lo hi
  obtain ⟨z,ez,hz⟩ := driver_run run hf load ha room pos (hi.trans_lt fit)
    (p.move c.1) b pers (pers _ _ prev c.1 c.2) ask hi
  refine ⟨z,ez,?_⟩
  change Outcome x v z (actual M n B H) at hz
  cases success : actual M n B H with
  | none =>
    rw [success] at hz
    exact ⟨(base_of_keep init.base (c.1.trans hz.1)).2.2,hz.2.1,hz.2.2.1,
      c.after hz.1 hz.2.2.2 _ _⟩
  | some y =>
    rw [success] at hz
    have ready := Returned.before hz c.1 c.2
    exact ⟨(base_of_keep init.base ready.keep).2.2,ready.flag,ready⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSWorkCost
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve WLS.Tree Filter FM.Multi
noncomputable section
variable {m q n r l H B : ℕ} {A : Arena} {D : Plan}
def score (A : Arena) (l : ℕ) :=
  3*Stack.inside A l+60+runtime A (Schur.depth l) l

def coeff (C : Config) : ℝ :=
  1+|fixedCost C.S C.K (12/5) 1000|+200*|rateCost C.S C.K (12/5) 1000|

theorem coeff_one (C : Config) : 1≤coeff C := by unfold coeff;exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem score_rate (C : Config) (same : A.S=C.S) (eq : A.K=C.K)
    (bits : A.m=Fast.depth A.K (8*A.b+16)) (hl : 0<l) :
    (score A l:ℝ)≤coeff C*((8*A.b+16:ℕ):ℝ)^(1001/1000:ℝ)*(l:ℝ)^(12/5:ℝ) := by
  have rate : (A.S.R:ℝ)<(A.S.n:ℝ)^(12/5:ℝ) := by rw [same]; exact C.fast
  have hk : 8^1000≤A.K := eq.symm ▸ C.large
  have hk' := (Nat.pow_le_pow_left (show 4≤8 by decide) 1000).trans hk
  have k : 2≤A.K := by rw [eq];exact C.two
  have base := node_charge A k hl
  have stage := charge_rate_of A.S (by norm_num : (0:ℝ)≤12/5) rate hk' (by decide) hl
    (by omega : 0<8*A.b+16)
  rw [Arena.d,bits] at base
  have top := (Nat.cast_le (α:=ℝ)).mpr base
  rw [Nat.cast_mul] at top
  have recCost := runtime_rate A (by norm_num : (2:ℝ)≤12/5) rate hk (by decide)
    (by omega : 0<8*A.b+16) bits hl (Nat.le_pow_clog (by decide : 1<2) l)
  rw [score,Nat.cast_add]
  apply (add_le_add (top.trans (mul_le_mul_of_nonneg_left stage (by positivity))) recCost).trans
  rw [Stack.exponent,same,eq]
  norm_num only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,show (1000:ℝ)+1=1001 by norm_num]
  rw [show ∀ a b c d : ℝ, 200*(a*c*d)+b*c*d=(200*a+b)*c*d by intros;ring]
  have cost : 200*rateCost C.S C.K (12/5) 1000+fixedCost C.S C.K (12/5) 1000≤coeff C := by
    unfold coeff
    linarith only [le_abs_self (rateCost C.S C.K (12/5) 1000),
      le_abs_self (fixedCost C.S C.K (12/5) 1000)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost (by positivity)) (by positivity)

theorem score_size (hk : 2≤A.K) (hl : 0<l) :
    100+setupTime A l+paintTime A l+mulTime A l+mapTime A l+scanTime l+
      invertTime A l+updateTime A l ≤ 10*score A l := by
  have pos : 0<A.q := Nat.pow_pos (by omega)
  have le := (Nat.le_mul_of_pos_right l hl).trans (Nat.le_mul_of_pos_right _ pos)
  rw [mul_comm (l*l)] at le
  unfold score Stack.inside updateTime formTime postTime invertTime setupTime paintTime
    Emit.time mulTime mapTime scanTime Update.cost
  rw [show 16+(15*A.q+16)+3=15*A.q+35 by omega,add_mul (15*A.q) 35,mul_assoc 15 A.q,
    mul_comm (l*l) A.q]
  omega

theorem score_first (hk : 2≤A.K) (hl : 0<l) (hq : 0<q) :
    stage A l+projectTime A l q ≤ 100*(score A l+score A q) := by
  have x := score_size hk hl
  have y := score_size hk hq
  unfold stage projectTime gramInvTime
  omega

theorem score_last (hk : 2≤A.K) (hl : 0<l) :
    stage A l+updateTime A l ≤ 10*score A l := by
  unfold stage
  have := score_size hk hl
  omega

theorem score_leaf (hk : 2≤D.K) (hm : 0<D.m) :
    D.costs.leaf+6 ≤ 100*(score (D.board 0 0) D.m+score (D.board 0 0) D.L) := by
  have hs : 0<D.L := by unfold Plan.L;omega
  have k : 2≤(D.board 0 0).K := hk
  have a := score_size k hs
  have b := score_size k hm
  have e : D.m+D.q=D.L := rfl
  change D.bootTime 0+D.leafCost+6≤_
  rw [Plan.bootTime,show Plan.fields.length=28 by rfl,Plan.leafCost,leafNodeTime,e,
    WLS.leafTime,leafCoreTime]
  omega

theorem score_step (hk : 2≤D.K) (hl : 0<D.L) :
    D.costs.left r+D.costs.right r+D.costs.join r+18 ≤
      100*(score (D.board (r+1) 0) D.L+score (D.board r 0) D.L) := by
  have a := score_size (A:=D.board (r+1) 0) hk hl
  have b := score_size (A:=D.board r 0) hk hl
  have e : D.sendTime r=paintTime (D.board r 0) D.L+17 := rfl
  simp only [Plan.costs,Plan.bootTime,show Plan.fields.length=28 by rfl,Plan.leftCost,
    Plan.rightCost,Plan.joinCost,e]
  omega

theorem score_tree {x : ℝ} (hk : 2≤D.K) (hm : 0<D.m) (hr : r≤D.height)
    (bound : ∀ i≤D.height, ∀ j, 0<j → j≤D.L →
      (score (D.board i 0) j:ℝ)≤x*2^i) :
    (D.costs.time r:ℝ)≤200*(r+1:ℝ)*(x*2^r) := by
  have hs : 0<D.L := by unfold Plan.L;omega
  have size (i) (hi : i≤D.height) := bound i hi D.L hs le_rfl
  induction r with
  | zero =>
    have low := bound 0 hr D.m hm (Nat.le_add_right _ _)
    have high := size 0 hr
    have start := (Nat.cast_le (α:=ℝ)).mpr (score_leaf hk hm)
    rw [Cost.time]
    push_cast at start low high ⊢
    linarith
  | succ r ih =>
    have step := (Nat.cast_le (α:=ℝ)).mpr (score_step (r:=r) hk hs)
    have high := size (r+1) hr
    have low := size r (by omega)
    have nonneg := (Nat.cast_nonneg _).trans low
    have prev := ih (by omega)
    rw [Cost.time]
    push_cast at step high low ⊢
    rw [pow_succ] at high ⊢
    linarith only [step,high,low,nonneg,prev]

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSWorkBound
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve WLS.Tree Filter AllBlocks
noncomputable section
variable {m q n r l H B h j : ℕ} {A : Arena} {D : Plan}
def lead (C : Config) (n l : ℕ) : ℝ :=
  coeff C*(1000000*(ell n:ℝ)^3*unit n^2)*(l:ℝ)^(12/5:ℝ)

theorem score_bound (C : Config) (same : A.S=C.S) (eq : A.K=C.K)
    (bits : A.m=Fast.depth A.K (8*A.b+16)) (hj : 0<j) (jl : j≤l)
    (demand : 8*A.b+16≤1000000*ell n^3*2^r) (cap : 2^r≤n) (short : 1000000*ell n^3≤n) :
    (score A j:ℝ)≤lead C n l*2^r := by
  let L := 8*A.b+16
  have le : L≤n^2 := demand.trans ((Nat.mul_le_mul short cap).trans_eq (sq n).symm)
  have p : (0:ℝ)<L := by exact_mod_cast (show 0<L by unfold L;omega)
  have loss := Real.rpow_le_rpow (by positivity) (show (L:ℝ)≤(n:ℝ)^2 by exact_mod_cast le)
    (by norm_num : (0:ℝ)≤1/1000)
  rw [←Real.rpow_natCast_mul (by positivity)] at loss
  have mult : (L:ℝ)^(1001/1000:ℝ)≤1000000*(ell n:ℝ)^3*2^r*unit n^2 := by
    have lim : (L:ℝ)≤1000000*(ell n:ℝ)^3*2^r := by exact_mod_cast demand
    rw [show (1001:ℝ)/1000=1+1/1000 by norm_num,Real.rpow_add p,Real.rpow_one]
    refine mul_le_mul lim ?_ (by positivity) (by positivity)
    rw [unit_pow]
    norm_num at loss ⊢
    exact loss
  have co : 0≤coeff C := zero_le_one.trans (coeff_one _)
  apply (score_rate C same eq bits hj).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left mult co)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr jl) (by norm_num : (0:ℝ)≤12/5))
    (by positivity) (by positivity)).trans_eq
  unfold lead
  ring

theorem lead_low (C : Config) (g : Growth n) (hl : 0<l) :
    (ell n:ℝ)+1 ≤ lead C n l ∧ (l:ℝ) ≤ lead C n l := by
  have hn := g.hn
  have he : (2:ℝ)≤ell n := by exact_mod_cast (parameter_bounds (by omega : 2≤n)).1
  have one : (1:ℝ)≤l := by exact_mod_cast hl
  have ea : (ell n:ℝ)+1≤1000000*(ell n:ℝ)^3 := by
    have a : (ell n:ℝ)≤(ell n:ℝ)^3 :=
      le_self_pow₀ (by linarith) (by decide : 3≠0)
    linarith
  have eb : (ell n:ℝ)+1≤1000000*(ell n:ℝ)^3*unit n^2 := ea.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ g.one))
  have ex := eb.trans (le_mul_of_one_le_left (by positivity) (coeff_one C))
  have y : (l:ℝ)≤(l:ℝ)^(12/5:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤12/5)
  unfold lead
  exact ⟨ex.trans (le_mul_of_one_le_right (by linarith) (one.trans y)),
    y.trans (le_mul_of_one_le_left (by positivity) (by linarith))⟩

theorem emit_bound (C : Config) (g : Growth n) (hl : 0<l) (hq : q≤l) (hb : B≤2^h) :
    (Emit.time q 1 (outputWidth B):ℝ) ≤ 700*(lead C n l*2^h) := by
  obtain ⟨he,le⟩ := lead_low C g hl
  have ql : (q:ℝ)≤lead C n l := (Nat.cast_le.mpr hq).trans le
  have po : (0:ℝ)≤lead C n l := (Nat.cast_nonneg _).trans le
  have hi : (outputWidth B:ℝ)≤14*(2:ℝ)^h := by
    exact_mod_cast (show outputWidth B≤14*2^h by unfold outputWidth;have := Nat.two_pow_pos h;omega)
  have cost := mul_le_mul ql hi (Nat.cast_nonneg _) po
  have one : 1≤lead C n l*2^h := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (ell n)])
    (one_le_pow₀ (by norm_num))
  unfold Emit.time
  push_cast
  linarith only [cost,one]

set_option maxHeartbeats 1600000 in
theorem work_bound (C : Config) (g : Growth n) (hm : 0<m) (hmn : m≤n) (hq : 0<q) (hqm : q≤m)
    (hb : ell n≤B) (hh : 0<H) (cap : padded (length m B H)≤n) (short : 1000000*ell n^3≤n) :
    (work C n m q B H:ℝ)≤2000*((ell n:ℝ)+1)*(lead C n (m+q)*padded (length m B H)) := by
  have hn : 32≤n := le_trans (by decide) g.hn
  let G := first C n m q B H
  let F := last C n m q B H
  let D := plan C n m q B H
  let l := m+q
  let x := lead C n l
  let y := x*2^D.height
  have hl : 0<l := by unfold l;omega
  have ql : q≤l := by unfold l;omega
  have c : 2^D.height≤n := cap
  have hd : D.height≤ell n :=
    Nat.clog_mono_right 2 (show length m B H≤2*n from by
      have := Nat.le_pow_clog (by decide : 1<2) (length m B H)
      change length m B H≤2^D.height at this
      omega)
  have hd' : (D.height:ℝ)≤ell n := Nat.cast_le.mpr hd
  have level (i : ℕ) (hi : i≤D.height) (j : ℕ) (hj : 0<j) (le : j≤l) :
      (score (D.board i 0) j:ℝ)≤x*2^i :=
    score_bound C rfl rfl rfl hj le (level_demand C hn hmn hqm B H i)
      ((Nat.pow_le_pow_right (by decide) hi).trans c) short
  have main : (score G l:ℝ)≤y := score_bound C rfl rfl rfl hl le_rfl
    (first_demand C hn hmn hqm hb hh) c short
  have sub : (score G q:ℝ)≤y := score_bound C rfl rfl rfl hq ql
    (first_demand C hn hmn hqm hb hh) c short
  have fin : (score F l:ℝ)≤y := score_bound C rfl rfl rfl hl le_rfl
    (last_demand C hn hmn hqm hb hh) c short
  have top : (score (D.board D.height 0) l:ℝ)≤y := level _ le_rfl _ hl le_rfl
  have inv := (Nat.cast_le (α:=ℝ)).mpr (score_first (A:=G) C.two hl hq)
  have term := (Nat.cast_le (α:=ℝ)).mpr (score_last (A:=F) C.two hl)
  have setup : (paintTime (D.board D.height 0) l:ℝ)≤10*(score (D.board D.height 0) l:ℝ) := by
    exact_mod_cast (show paintTime (D.board D.height 0) l≤10*score (D.board D.height 0) l by
      have := score_size (A:=D.board D.height 0) C.two hl;omega)
  have tree : (D.costs.time D.height:ℝ)≤200*(D.height+1:ℝ)*y := score_tree C.two hm le_rfl level
  have emit : (Emit.time q 1 (outputWidth B):ℝ) ≤ 700*y :=
    emit_bound (h:=D.height) C g hl ql (budget_le_pad hn m hb hh)
  have low : (ell n:ℝ)+1≤x := (lead_low C g hl).1
  have pos : (0:ℝ)≤ell n := Nat.cast_nonneg _
  have ly : (ell n:ℝ)+1≤y := low.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have py : 0≤y := by linarith
  have bound := mul_le_mul_of_nonneg_right hd' py
  have add := mul_nonneg pos py
  have log := mul_le_mul_of_nonneg_left ly (by positivity : (0:ℝ)≤ell n+1)
  have pad : (padded (length m B H):ℝ)=2^D.height := by unfold padded;push_cast;rfl
  rw [pad]
  change (( (ell n+1)^2+stage G l+stage F l+paintTime (D.board D.height 0) l+
    projectTime G l q+updateTime F l+(D.costs.time D.height+2)+Emit.time q 1 (outputWidth B) : ℕ):ℝ)
      ≤2000*((ell n:ℝ)+1)*y
  push_cast at inv term ⊢
  linarith only [inv,main,sub,term,fin,setup,top,tree,emit,bound,add,log,ly,pos]

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCheap
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Filter AllBlocks
noncomputable section
set_option exponentiation.threshold 5500
variable {m q n H B a b c : ℕ} {D : ℝ} {active : Bool}
theorem sizes_cost (g : Growth n) (s : Sizes n m q H D active) (lo : ell n≤B)
    (hi : B≤2*minorBits n D) (rows : (m:ℝ)≤unit n^a) (half : a≤2*b)
    (mul : 12*a≤5*c) (small : b≤254) :
    ((m+q:ℕ):ℝ)^(12/5:ℝ) ≤ 8*unit n^c ∧
    (padded (length m B H):ℝ) ≤ 65536*(minorBits n D:ℝ)*unit n^(1+b) ∧
    padded (length m B H)≤n := by
  have hn : 32≤n := le_trans (by decide) g.hn
  obtain ⟨pm,_,ph,_,_⟩ := s.basic hn
  have pos : 0<unit n := zero_lt_one.trans_le g.one
  have exp : (unit n^a)^(12/5:ℝ) ≤ unit n^c := by
    rw [←Real.rpow_natCast_mul pos.le,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le g.one (by
      have hx : 12*(a:ℝ)≤5*c := by exact_mod_cast mul
      linarith)
  have twice : (2:ℝ)^(12/5:ℝ)≤8 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num)
      (by norm_num : (12/5:ℝ)≤3)
    norm_num at h
    exact h
  have width : ((m+q:ℕ):ℝ)≤2*unit n^a := by
    have ql := (Nat.cast_le (α:=ℝ)).mpr s.columns
    push_cast
    linarith
  have price := Real.rpow_le_rpow (by positivity) width (by norm_num : (0:ℝ)≤12/5)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at price
  refine ⟨price.trans (mul_le_mul twice exp (by positivity) (by norm_num)),?_⟩
  have root : Real.sqrt m ≤ unit n^b := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,rows.trans (by rw [←pow_mul,mul_comm b 2];exact g.inc half)⟩
  have hb : (B:ℝ)≤2*(minorBits n D:ℝ) := by exact_mod_cast hi
  have hh : (H:ℝ)≤2*unit n := by rw [s.height];exact g.hpar
  have pb : 0<B := by have := (parameter_bounds (by omega : 2≤n)).1;omega
  have len : 0<length m B H := by unfold length;positivity
  have pad := (Nat.cast_le (α:=ℝ)).mpr (padded_bounds len).2
  push_cast at pad
  have up : (padded (length m B H):ℝ) ≤ 65536*(minorBits n D:ℝ)*unit n^(1+b) := calc
    _ ≤ 2*(8192*B*H*Real.sqrt m) := pad.trans
      (mul_le_mul_of_nonneg_left (length_le pm) (by norm_num))
    _ ≤ 2*(8192*(2*(minorBits n D:ℝ))*(2*unit n)*unit n^b) := by gcongr
    _ = _ := by rw [pow_add,pow_one];ring
  refine ⟨up, Nat.cast_le (α:=ℝ) |>.mp (up.trans ?_)⟩
  have bits : (minorBits n D:ℝ)≤unit n^520 := by
    rw [unit_pow]
    convert s.bits using 2
    norm_num
  have scale : 65536≤unit n := (by norm_num : (65536:ℝ)≤100000000).trans g.big
  calc
    _ ≤ unit n * unit n^520 * unit n^(1+b) := by gcongr
    _ = unit n^(521+(1+b)) := by rw [pow_add _ 521, pow_succ' _ 520]
    _ ≤ unit n^1000 := g.inc (by omega)
    _ = _ := unit_id n

def overhead (C : Config) (k : ℕ) :=
  4*((k:ℝ)+6)*2000*coeff C*1000000*8*65536

set_option maxHeartbeats 1500000 in
theorem cheap_size (C : Config) (k : ℕ) (g : Growth n) (s : Sizes n m q H D active)
    (lo : ell n≤B) (hi : B≤2*minorBits n D) (rows : (m:ℝ)≤unit n^a)
    (half : a≤2*b) (mul : 12*a≤5*c) (small : b≤254)
    (short : 1000000*ell n^3≤n) (log : (ell n:ℝ)^5≤unit n) (big : overhead C k≤unit n) :
    (ell n+1:ℝ)*((k:ℝ)*work C n m q B H+6) ≤
      unit n^(5+c+b)*(minorBits n D:ℝ) := by
  obtain ⟨width,pad,cap⟩ := sizes_cost g s lo hi rows half mul small
  have hn : 32≤n := le_trans (by decide) g.hn
  obtain ⟨pm,hm,ph,_,_⟩ := s.basic hn
  have time := work_bound C g pm hm s.pos s.columns lo ph cap short
  have co := coeff_one C
  have cp : 0<coeff C := by linarith
  have pos : 0<unit n := zero_lt_one.trans_le g.one
  have el : (2:ℝ)≤ell n := by exact_mod_cast (parameter_bounds (by omega : 2≤n)).1
  have tiny : 1≤work C n m q B H := by
    have hh : 1≤(ell n+1)^2 := Nat.pow_pos (by omega)
    unfold work;dsimp only;omega
  have wt : (k:ℝ)*work C n m q B H+6≤((k:ℝ)+6)*work C n m q B H := by
    have : (1:ℝ)≤work C n m q B H := by exact_mod_cast tiny
    linarith
  have time' := wt.trans (mul_le_mul_of_nonneg_left time (by positivity))
  unfold lead at time'
  calc
    _ ≤ ((ell n:ℝ)+1)*(((k:ℝ)+6)*
        (2000*((ell n:ℝ)+1)*(coeff C*(1000000*(ell n:ℝ)^3*unit n^2)*
        ((m+q:ℕ):ℝ)^(12/5:ℝ)*(padded (length m B H):ℝ)))) :=
      mul_le_mul_of_nonneg_left time' (by positivity)
    _ ≤ (2*(ell n:ℝ))*(((k:ℝ)+6)*
        (2000*(2*(ell n:ℝ))*(coeff C*(1000000*(ell n:ℝ)^3*unit n^2)*
        (8*unit n^c)*(65536*(minorBits n D:ℝ)*unit n^(1+b))))) := by
      have add : (ell n:ℝ)+1≤2*ell n := by linarith
      gcongr
    _ = overhead C k*(ell n:ℝ)^5*unit n^2*unit n^c*unit n^(1+b)*(minorBits n D:ℝ) := by
      unfold overhead
      ring
    _ ≤ unit n*unit n*unit n^2*unit n^c*unit n^(1+b)*(minorBits n D:ℝ) := by gcongr
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_one];ring

theorem cheap_eventual (C : Config) (k : ℕ) : ∀ᶠ n : ℕ in atTop, Cheap C k n := by
  have grows : Tendsto unit atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth,eventually_polylog 1000000 3 (by decide),
    eventually_polylog 1 5000 (by decide),grows.eventually (eventually_ge_atTop (overhead C k))]
    with n g short log big
  have ll : (ell n:ℝ)^5≤unit n := by
    apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (zero_le_one.trans g.one)
    rw [←pow_mul,unit_id]
    exact_mod_cast (show ell n^(5*1000)≤n by simpa using log)
  intro m q H B D active s lo hi
  cases active
  · have row : (m:ℝ)≤unit n^10 := by
      rw [unit_pow]
      convert s.small rfl using 2
      norm_num
    apply (cheap_size (b:=5) (c:=24) C k g s lo hi row (by decide) (by decide) (by decide)
      short ll big).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [unit_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by have := g.hn;exact_mod_cast (show 1≤n by omega))
      (by norm_num)
  · have row : (m:ℝ)≤unit n^507 := by simpa [unit_pow] using s.rows
    apply (cheap_size (b:=254) (c:=1217) C k g s lo hi row (by decide) (by decide) (by decide)
      short ll big).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [unit_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by have := g.hn;exact_mod_cast (show 1≤n by omega))
      (by norm_num)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSArenaRoom
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Filter AllBlocks Fast
noncomputable section
variable {n l m q a b : ℕ} {C : Config} {P : Program}
theorem power_gap (hn : 100≤n) (i j : ℕ) (lt : i<j) : 100*n^i ≤ n^j :=
  (Nat.mul_le_mul_right _ hn).trans ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right (by omega) lt))

theorem cube_rank (C : Config) : C.S.R≤C.S.n^3 := by
  have hi : (1:ℝ)≤C.S.n := by have := C.S.hn;exact_mod_cast (show 1≤C.S.n by omega)
  have h := C.fast.le.trans (Real.rpow_le_rpow_of_exponent_le hi (by norm_num : (12/5:ℝ)≤3))
  norm_num at h
  exact_mod_cast h

theorem cells (hn : 100≤n) (hnk : C.K≤n) (hns : C.S.n≤n) (hnr : C.S.R≤n)
    (hl : 0<l) (hl' : l≤2*n) (hb : 8*b+16≤n^2) :
    GridMul.size C.S C.K (Fast.depth C.S.n l) (Fast.depth C.K (8*b+16)) ≤ n^25 := by
  let d := Fast.depth C.S.n l
  let e := Fast.depth C.K (8*b+16)
  have dim : C.S.n^d≤n^3 :=
    (depth_bounds C.S.hn hl).2.2.trans ((Nat.mul_le_mul hns (by nlinarith : l≤n^2)).trans_eq
      (pow_succ' _ _).symm)
  have digits : C.K^e≤n^3 :=
    (depth_bounds C.two (by omega : 0<8*b+16)).2.2.trans
      ((Nat.mul_le_mul hnk hb).trans_eq (pow_succ' _ _).symm)
  have rank : C.S.R^d≤n^9 := calc
    _ ≤ (C.S.n^3)^d := Nat.pow_le_pow_left (cube_rank C) _
    _ = (C.S.n^d)^3 := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ (n^3)^3 := Nat.pow_le_pow_left dim _
    _ = _ := by rw [←pow_mul]
  have scale : (2*C.K)^e≤n^6 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul ((Nat.pow_le_pow_left C.two e).trans digits) digits).trans_eq
      (pow_add _ _ _).symm
  have area : C.S.R^d*C.K^e≤n^12 := (Nat.mul_le_mul rank digits).trans_eq (pow_add _ _ _).symm
  have tile : (2*C.K)^e*C.S.R^d≤n^15 :=
    (Nat.mul_le_mul scale rank).trans_eq (pow_add _ _ _).symm
  have reg : C.S.R*C.S.R≤n^2 := (Nat.mul_le_mul hnr hnr).trans_eq (sq n).symm
  have k : 2*C.K*(2*C.K)≤4*n^2 := by nlinarith
  have p₂ := power_gap hn 2 25 (by decide)
  have p₆ := power_gap hn 6 25 (by decide)
  have p₁₂ := power_gap hn 12 25 (by decide)
  have p₁₅ := power_gap hn 15 25 (by decide)
  unfold GridMul.size FM.Multi.workspace
  rw [mul_left_comm _ 3 (C.S.R^d)]
  dsimp only [d,e] at *
  omega

set_option maxHeartbeats 1200000 in
theorem bounds_room (hn : 100≤n) (hnk : C.K≤n) (hns : C.S.n≤n) (hnr : C.S.R≤n)
    (hp : 70+3*productFactor C.S C.K≤P.factor)
    (hl : 0<l) (hl' : l≤2*n) (ha : firstAt n≤a) (stop : a+span n≤limit n)
    (hb : 8*b+16≤n^2) :
    (arena C n l a b).Room (radix P n) a (Schur.depth l+2) l ∧
      (arena C n l a b).q≤n^9 := by
  let e := Fast.depth C.K (8*b+16)
  obtain ⟨positive,low,high⟩ := depth_bounds C.two (by omega : 0<8*b+16)
  have high' : C.K*(8*b+16)≤n^3 := (Nat.mul_le_mul hnk hb).trans_eq (pow_succ' _ _).symm
  have digits : C.K^e≤n^3 := high.trans high'
  have scale : (2*C.K)^e≤n^6 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul ((Nat.pow_le_pow_left C.two e).trans digits) digits).trans_eq
      (pow_add _ _ _).symm
  have hl2 : l≤n^2 := by nlinarith
  have block : l*l*C.K^e≤n^7 :=
    (Nat.mul_le_mul ((Nat.mul_le_mul hl2 hl2).trans_eq (pow_add _ _ _).symm) digits).trans_eq
      (pow_add _ _ _).symm
  have k : 2*C.K*(2*C.K)≤4*n^2 := by nlinarith
  have dim : C.S.n*l≤n^3 := (Nat.mul_le_mul hns hl2).trans_eq (pow_succ' _ _).symm
  have top : a+span n<radix P n := stop.trans_lt (radix_power_lt P n (by omega : 69≤P.factor+1))
  have sq : n^3≤(n+1)^3 := Nat.pow_le_pow_left (by omega) _
  refine ⟨⟨⟨C.two,positive,low,hl,top,?_,?_⟩,hl,le_rfl,?_,?_⟩,
    digits.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩
  · change 3+l*l*C.K^e+12*C.K^e+3*(2*C.K)^e+2*(2*C.K*(2*C.K))≤n^20
    have p := power_gap hn 0 20 (by decide)
    rw [pow_zero] at p
    have p₂ := power_gap hn 2 20 (by decide)
    have p₃ := power_gap hn 3 20 (by decide)
    have p₆ := power_gap hn 6 20 (by decide)
    have p₇ := power_gap hn 7 20 (by decide)
    omega
  · intro i hi le
    change i≤l at le
    refine ⟨enough_of_bounds (K:=C.K) C.S C.two hi (by omega : 0<8*b+16)
      ((Nat.mul_le_mul_left _ le).trans (dim.trans sq)) (high'.trans sq) (by omega),?_⟩
    have ws := cells (b:=b) hn hnk hns hnr hi (le.trans hl') hb
    have := power_gap hn 25 30 (by decide)
    change a+n^25+GridMul.size C.S C.K (Fast.depth C.S.n i) (Fast.depth C.K (8*b+16))≤a+n^30
    omega
  · change n^53+C.K^e≤a
    unfold firstAt at ha
    have := power_gap hn 53 55 (by decide)
    have := power_gap hn 3 55 (by decide)
    omega
  · have dep : Schur.depth l≤l := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
    change a+(4*(Schur.depth l+2)+10)*n^20≤a+n^25
    have le := Nat.mul_le_mul_right (n^20) (show 4*(Schur.depth l+2)+10≤10*n by omega)
    rw [mul_assoc,←pow_succ',show 20+1=21 by rfl] at le
    have := power_gap hn 21 25 (by decide)
    omega

theorem arena_eventual (C : Config) : ∃ w : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (P : Program),
    w≤P.factor → ∀ {m q H B D active}, Sizes n m q H D active → ell n≤B → B≤2*minorBits n D →
    ∀ a b : ℕ, firstAt n≤a → a+span n≤limit n →
    8*b+16≤1000000*ell n^3*2^(plan C n m q B H).height →
    (arena C n (m+q) a b).Room (radix P n) a (Schur.depth (m+q)+2) (m+q) ∧
      (arena C n (m+q) a b).q ≤ n^9 := by
  refine ⟨70+3*productFactor C.S C.K,?_⟩
  filter_upwards [growth,eventually_polylog 1000000 3 (by decide),eventually_ge_atTop C.K,
    eventually_ge_atTop C.S.n,eventually_ge_atTop C.S.R] with n g short hk hs hr
  intro P hp m q H B D active s lo hi a b start stop hb
  have hn := g.hn
  have row : (m:ℝ)≤unit n^507 := by simpa [unit_pow] using s.rows
  have cap : 2^(plan C n m q B H).height≤n :=
    (sizes_cost (b:=254) (c:=1217) g s lo hi row (by decide) (by decide) (by decide)).2.2
  have ms := (s.basic (by omega)).2.1
  have qs := s.columns
  have pq := s.pos
  exact bounds_room (by omega) hk hs hr hp (by omega) (by omega) start stop
    (hb.trans ((Nat.mul_le_mul short cap).trans_eq (sq n).symm))

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSSpace
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve WLS.Tree Filter AllBlocks
noncomputable section
variable {C : Config} {x : Context} {d : ℝ} {active : Bool}
theorem Context.numeric (x : Context) (hm : 0<x.m) (hh : 0<x.H) :
    DataOK x.m x.q x.a x.H ∧ 0≤bias x.m x.a (grid x.m x.a 0) := by
  have he : 2*x.n≤2^ell x.n := Nat.le_pow_clog (by decide) _
  have hb : x.m≤2^ell x.n := by have := x.rows;omega
  have hH : x.H≤2^ell x.n := by have := x.height;omega
  have hl := x.log
  refine ⟨⟨hm,x.cols,hh,?_⟩,?_⟩
  · have big : (2*x.m+1)*(1000*x.H)≤2^x.a := calc
      _ ≤ (3*2^ell x.n)*(1000*2^ell x.n) :=
        Nat.mul_le_mul (by omega : 2*x.m+1≤3*2^ell x.n) (Nat.mul_le_mul_left _ hH)
      _ = 3000*2^ell x.n*2^ell x.n := by ring
      _ ≤ 2^12*2^ell x.n*2^ell x.n := by gcongr;decide
      _ ≤ _ := by rw [←pow_add,←pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold Context.a;omega)
    exact_mod_cast big
  · have h : (x.m:ℤ)≤2^factorBits x.m x.a := by
      exact_mod_cast hb.trans (Nat.pow_le_pow_right (by decide)
        (by unfold factorBits Context.a;omega : ell x.n≤factorBits x.m x.a))
    let u := grid x.m x.a 0
    have sub : (2:ℤ)^(u-x.a-1)≤2^u := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold bias
    exact sub_nonneg.mpr (sub.trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h) (by positivity))))

theorem block_limits (C : Config) (x : Context) (hn : 10000≤x.n) (ht : 2^x.h≤x.n) :
    firstAt x.n+span x.n≤lastAt x.n ∧ lastAt x.n+span x.n≤stackAt x.n ∧
    (D C x).limit≤limit x.n ∧ (D C x).page x.h+256<firstAt x.n := by
  have gap := power_gap (by omega : 100≤x.n)
  have a := gap 55 60 (by decide)
  have b := gap 30 60 (by decide)
  have c := gap 60 64 (by decide)
  have d := gap 30 64 (by decide)
  have e := gap 64 69 (by decide)
  have f := gap 30 69 (by decide)
  have g := gap 31 69 (by decide)
  have j := gap 54 55 (by decide)
  have k := gap 2 55 (by decide)
  have m : 256*x.n+256≤x.n^2 := by nlinarith
  have hh : x.h≤x.n := Nat.lt_two_pow_self.le.trans ht
  have len := Nat.mul_le_mul_right (x.n^30) hh
  rw [←pow_succ',show 30+1=31 by rfl] at len
  change x.n^55+x.n^30≤x.n^60 ∧ x.n^60+x.n^30≤x.n^64 ∧
    x.n^64+4*x.h*x.n^30+x.n^30≤x.n^69 ∧ x.n^54+256*2^x.h+256<x.n^55
  rw [mul_assoc 4]
  omega

set_option maxHeartbeats 2600000 in
theorem space_eventual (C : Config) : ∃ w : ℕ, ∀ᶠ n : ℕ in atTop, Space C w n := by
  obtain ⟨w,ok⟩ := arena_eventual C
  obtain ⟨u,hu⟩ := Calc.bias'.poly.rad
  obtain ⟨v,hv⟩ := Calc.cutoff'.poly.rad
  refine ⟨70+w+u+v,?_⟩
  filter_upwards [ok,growth,width_eventual] with n room grow wide
  intro P hP x eq rank dest d active s lo hi
  subst n
  have hn := grow.hn
  have budget := (wide s lo hi).2.1
  obtain ⟨pm,hm,ph,hh,_⟩ := s.basic x.large
  have row : (x.m:ℝ)≤unit x.n^507 := by simpa [unit_pow] using s.rows
  have cap : 2^x.h≤x.n :=
    (sizes_cost (b:=254) (c:=1217) grow s lo hi row (by decide) (by decide) (by decide)).2.2
  obtain ⟨firstEnd,lastEnd,endD,table⟩ := block_limits C x (by omega) cap
  have top : limit x.n<radix P x.n := radix_power_lt P _ (by omega : 69≤P.factor+1)
  have trans : stackAt x.n+span x.n≤limit x.n := by
    have len : stackAt x.n+4*x.h*span x.n+span x.n≤limit x.n := endD
    omega
  have gram := first_demand C x.large x.rows x.cols lo ph
  have final := last_demand C x.large x.rows x.cols lo ph
  have boards := room P (by omega) s lo hi
  obtain ⟨g,gq⟩ := boards (firstAt x.n) (G C x).b le_rfl (by omega) gram
  obtain ⟨f,fq⟩ := boards (lastAt x.n) (F C x).b (by omega) (by omega) final
  have inner (i a : ℕ) (le : i≤x.h) (ha : stackAt x.n≤a) (hb : a+span x.n≤limit x.n) :=
    boards a ((D C x).level i) (by omega) hb
      ((level_demand C x.large x.rows x.cols x.B x.H i).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)))
  have rq : (R C x).q≤x.n^9 := (inner x.h (stackAt x.n) le_rfl le_rfl trans).2
  obtain ⟨num,nonnegative⟩ := x.numeric pm ph
  have gap := power_gap (by omega : 100≤x.n)
  have low := gap 2 69 (by decide)
  have raw : x.n^69<radix P x.n := top
  have inG : (G C x).q≤x.n^9 := gq
  have inF : (F C x).q≤x.n^9 := fq
  refine ⟨s.pos,lo,rank,dest,top,?_,?_,table,g,firstEnd,f,lastEnd,
    ⟨num,?_,endD.trans_lt top,C.two,?_,?_,nonnegative,?_,?_⟩,endD⟩
  · change x.n^50+x.m*x.q*inputWidth x.n x.m x.B x.H≤x.n^53
    have := gap 50 53 (by decide)
    have := gap 2 53 (by decide)
    omega
  · unfold zeroAt zwidth tableAt
    have := gap 53 54 (by decide)
    have := gap 9 54 (by decide)
    have := Nat.pow_pos (by omega : 0<x.n) (n:=54)
    omega
  · intro i a valid
    exact (inner i a valid.1 valid.2.1
      ((Tree.Plan.Valid.limit valid).trans endD)).1
  · change 2^x.h<radix P x.n
    have := gap 1 69 (by decide)
    rw [pow_one] at this
    omega
  · change x.m*(2*x.H)<radix P x.n
    have bound : x.m*(2*x.H)≤2*x.n^2 := by nlinarith
    omega
  · have h : (bias x.m x.a (grid x.m x.a 0)).toNat<radix P x.n := hu x P (by omega)
    change bias x.m x.a (grid x.m x.a 0)<(radix P x.n:ℤ)
    omega
  · have h : (cutoff x.m x.a).toNat<radix P x.n := hv x P (by omega)
    change cutoff x.m x.a<(radix P x.n:ℤ)
    omega

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSBlockSolve
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve Guesses Finset Filter
noncomputable section
variable {C : Config} {n m q H k j : ℕ} {active : Bool} {D : ℝ}
theorem duration_le (cost : ℕ) (cheap : Cheap C k n) (hn : 32≤n)
    (params : Sizes n m q H D active) (hk : guess n j≤2*minorBits n D) :
    ((duration (fun B => k*work C n m q B H+cost) n (j+1)+2:ℕ):ℝ) ≤
      charge n D active cost := by
  have top : j≤ell n := by
    have he := (parameter_bounds (by omega : 2≤n)).1
    have hi : 2^j≤guess n j := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (hi.trans (hk.trans ((Nat.mul_le_mul_left 2 (params.bits_le hn)).trans
        (Nat.le_pow_clog (by decide) _))))
  let z := fun i => k*work C n m q (guess n i) H
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range (j+1)) z (nonempty_range_iff.mpr (by omega))
  have bound : duration (fun B => k*work C n m q B H+cost) n (j+1) ≤
      (ell n+1)*(z i+cost+4) := by
    unfold duration
    apply le_trans (b:=∑ _∈range (j+1), (z i+cost+4))
    · exact sum_le_sum (fun a ha => Nat.add_le_add_right (Nat.add_le_add_right (hmax a ha) _) _)
    · rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have total : duration (fun B => k*work C n m q B H+cost) n (j+1)+2 ≤
      (ell n+1)*(z i+6)+(ell n+1)*cost := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at bound ⊢
    omega
  have le := cheap params (guess_start n i)
    ((mono_guess (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk)
  apply (Nat.cast_le (α:=ℝ) |>.mpr total).trans
  unfold z charge
  push_cast
  exact add_le_add_left le _

theorem solves (C : Config) {body : Cmd} {k w : ℕ} (hbody : Clean body)
    (run : OneTrial C body k w) (oracle : Cmd) (ho : Clean oracle) :
    ∃ cmd w, Clean cmd ∧ ∀ᶠ n : ℕ in atTop, Spec oracle cmd w n := by
  obtain ⟨fill,u,a,cf,load⟩ := ask_supply
  obtain ⟨d,space⟩ := space_eventual C
  refine ⟨Guesses.loop (driver fill oracle body),w+a+d+2,loop_clean (driver_clean cf ho hbody),?_⟩
  filter_upwards [eventually_ge_atTop 32,space,cheap_eventual C (k+u+7)] with n hn sp cheap
  intro U X Y I m q F D t H cost active s hf pers ask params bound feas dest is init
  have fit : 2*minorBits n D<radix U n := by
    have le := Nat.mul_le_mul_left 2 (params.bits_le hn)
    exact le.trans_lt (lt_of_le_of_lt (by nlinarith : 2*n≤n^2)
      (radix_power_lt U n (by omega : 2≤U.factor+1)))
  have spec := loop_spec run (by omega) (show FillDriver fill u a from load) (by omega)
    sp (by omega) hn fit pers is ask params dest init
  obtain ⟨rows,mn,pos,hg,lo⟩ := params.basic hn
  have h : Guesses.Size m q n H := ⟨hn,rows,params.columns,mn,pos,hg⟩
  obtain ⟨v,small,ok⟩ := minor_witness bound feas
  obtain ⟨hd,hv⟩ := minor_budget bound (params.columns.trans mn)
  obtain ⟨j,y,hk,miss,found,success⟩ := Guesses.first F h lo
    (fun i j => (bound.entry i j).trans hd) v (fun j => (small j).trans hv) ok
  obtain ⟨z,⟨r,hr,exec⟩,out⟩ := loop_correct spec fit
    ⟨⟨Keep.refl s,Frame.refl n s⟩,init.base.2.2,init.flag,init.bits⟩ hk miss found
  exact ⟨r,z,guess n j,y,(Nat.cast_le.mpr hr).trans (duration_le cost cheap hn params hk),
    exec,guess_start n j,hk,out,success⟩

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.PanelRun
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB FP.WLS
set_option exponentiation.threshold 4000
variable {H : ℕ} {S : Fast.Scheme} {body : Cmd} {w : ℕ}
noncomputable section
def modelBody (H : ℕ) (body : Cmd) := Cmd.seq (AllBlocks.command body) (Restore.complete H)

set_option maxHeartbeats 3000000 in
theorem panel (S : Fast.Scheme) (hh : 8^1000≤H)
    (safe : Clean body) (spec : ∀ᶠ n : ℕ in atTop, Block.Spec (PCols.oracle H) body w n) :
    FitsPanel S H (modelBody H body) 5200020000030 (max w (Fast.factor H)) := by
  have clean : Clean (modelBody H body) :=
    Clean.seq (AllBlocks.clean safe) ⟨Restore.complete_safe H,Restore.complete_det H⟩
  refine ⟨clean.1,clean.2,?_⟩
  filter_upwards [AllBlocks.growth,Block.width_eventual,Restore.large H hh,spec] with n h wid big run
  intro U hf ph M hm X Y tape tag P Q K B D T hp G J α δ L l rowsPart e y s v z old state p av
  have hn := ph.toPhase.big
  obtain ⟨sq,cube,four,_⟩ := cap_powers hn
  have dim := old.small
  have k := (card_le_univ J).trans_eq (Fintype.card_fin M)
  have g := (card_le_univ (G∪J)).trans_eq (Fintype.card_fin M)
  have wide := p.room
  rw [Nat.succ_mul] at wide
  have span := p.span
  have bounded : AllBlocks.Bounded n (sources D T).card J.card (G∪J).card
      (fullWidth S H n (sources D T).card J.card)
      (selectedPlan tag P Q D T hp G J α L).N :=
    ⟨by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨t,ht,out,ex,low,fin,x,r,meet,table⟩ := AllBlocks.run U X Y tape h wid ph.toPhase.factor
    state.bounds bounded p.ready p.bins run (by omega) av state.reduced p.estimate
    (fun i => (p.labels i).le) rowsPart.inj
  obtain ⟨u,hu,res,ez,ok⟩ := p.afterBlocks X Y (dropTape tape t) ph big (by omega) hm low fin table meet
  have base : n^2≤budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨t+u,by omega,res,.seq ex ez,ok⟩



end
end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB FP.WLS
set_option exponentiation.threshold 4000
variable {H : ℕ} {S : Fast.Scheme} {body : Cmd} {w : ℕ}
noncomputable section
theorem solution (S : Fast.Scheme) (H : ℕ) (hh : 8^1000≤H)
    (C : Block.Config) {k : ℕ} (hc : Clean body) (trial : Block.OneTrial C body k w) :
    ∃ a d f, FitsPanel S H a d f := by
  obtain ⟨cmd,w',cl,impl⟩ := Block.solves C hc trial (PCols.oracle H)
    ⟨PCols.oracle_safe H,PCols.oracle_det H⟩
  exact ⟨_,_,_,panel S hh cl impl⟩
end
end
