-- Prove2me | solution 1 for XYSort.RAM.FP.GridMul.mul_correct
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:49:35.683815+00:00
-- url     : https://prove2.me/submissions/a4a3a227-4d89-4f78-98db-6106da1bc456

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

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

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.FastTransform
section
namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]
def plate (M : Mat R α) (j : Fin d) (x : Vec R d → α) (i : Vec R d) :=
  ∑ t, M (i j) t * x (Function.update i j t)

def sweep (M : Mat R α) (x : Vec R d → α) : ℕ → Vec R d → α
  | 0 => x
  | j+1 => if h : j<d then plate M ⟨j,h⟩ (sweep M x j) else sweep M x j

def tensor (M : Mat R α) (x : Vec R d → α) := sweep M x d

private def entry (M : Mat R α) (l : ℕ) (i k : Vec R d) (j : Fin d) : α :=
  if j.val < l then M (i j) (k j) else if i j = k j then 1 else 0

private theorem digit_step (M : Mat R α) (j : Fin d) (i k : Vec R d) :
    ∑ t, M (i j) t * ∏ v, entry M j.val (Function.update i j t) k v =
    ∏ v, entry M (j.val+1) i k v := by
  have part (t : Fin R) : ∏ v, entry M j.val (Function.update i j t) k v =
      (if t=k j then 1 else 0) * ∏ v ∈ univ.erase j, entry M (j.val+1) i k v := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    · simp [entry]
    · apply prod_congr rfl
      intro v hv
      have ne : v ≠ j := (mem_erase.mp hv).1
      have n : v.val ≠ j.val := fun e => ne (Fin.ext e)
      simp only [entry, Function.update_of_ne ne,show v.val < j.val+1 ↔ v.val < j.val by omega]
  simp_rw [part, ← mul_assoc]
  rw [← sum_mul, ← mul_prod_erase univ _ (mem_univ j)]
  simp [entry]

theorem sweep_apply (M : Mat R α) (x : Vec R d → α) (l : ℕ) (bound : l ≤ d) (i : Vec R d) :
    sweep M x l i = ∑ k, (∏ v, entry M l i k v) * x k := by
  induction l generalizing i with
  | zero =>
    simp only [sweep, entry, Nat.not_lt_zero, if_false, prod_boole, mem_univ, forall_const,
      ← funext_iff, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  | succ l ih =>
    rw [sweep, dif_pos (show l < d from bound),plate]
    simp_rw [ih (Nat.le_of_succ_le bound),mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul]
    exact congrArg (· * x k) (digit_step M ⟨l,bound⟩ i k)

theorem tensor_apply (M : Mat R α) (x : Vec R d → α) (i : Vec R d) :
    tensor M x i = ∑ k, (∏ v, M (i v) (k v)) * x k := by
  rw [tensor,sweep_apply _ _ _ le_rfl]
  simp only [entry,Fin.isLt,if_true]

def op (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :=
  tensor W (fun t => tensor U x t * tensor V y t) j

theorem op_expand (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    op U V W x y j =
      ∑ a, ∑ b, (∏ i, ∑ t, W (j i) t * U t (a i) * V t (b i)) * (x a * y b) := by
  simp only [op,tensor_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin R),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem tensor_map {β : Type} [CommSemiring β] (g : α →+* β)
    (M : Mat R α) (x : Vec R d → α) (j : Vec R d) :
    g (tensor M x j) = tensor (fun i k => g (M i k)) (g ∘ x) j := by
  simp only [tensor_apply,map_sum,map_mul,map_prod,Function.comp_apply]

theorem op_map {β : Type} [CommSemiring β] (g : α →+* β)
    (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    g (op U V W x y j) = op (fun i k => g (U i k)) (fun i k => g (V i k))
      (fun i k => g (W i k)) (g ∘ x) (g ∘ y) j := by
  simp only [op_expand,map_sum,map_mul,map_prod,Function.comp_apply]

def address (i : Vec R d) := (finFunctionFinEquiv i).val

theorem address_lt (i : Vec R d) : address i < R^d := (finFunctionFinEquiv i).isLt

theorem address_digit (i : Vec R d) (j : Fin d) :
    address i / R^j.val % R = (i j).val := by
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv i)) j).val = _
  rw [Equiv.symm_apply_apply]

theorem address_update (i : Vec R d) (j : Fin d) (t : Fin R) :
    address (Function.update i j t) =
      address i - address i / R^j.val % R * R^j.val + t.val*R^j.val := by
  rw [address_digit]
  unfold address
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,
    ← add_sum_erase univ _ (mem_univ j),← add_sum_erase univ (fun v => (i v).val * R^v.val) (mem_univ j)]
  have part : ∑ v ∈ univ.erase j, (Function.update i j t v).val * R^v.val =
      ∑ v ∈ univ.erase j, (i v).val * R^v.val := by
    apply sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [part,Function.update_self]
  omega

end XYSort.Fast
end

-- Solutions.FastConvolution
section
namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}
theorem scale_pos (K : ℕ) : 0 < scale K := by
  apply Int.natAbs_pos.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.natCast_inj.mp h)

theorem interpolate (i j a : Fin (2*K)) (h : i.val+j.val<2*K) :
    ∑ t, back K a t * forward K t i * forward K t j =
      if i.val+j.val=a.val then (scale K : ℤ) else 0 := by
  let b : Fin (2*K) := ⟨i.val+j.val,h⟩
  have mul (t : Fin (2*K)) : forward K t i * forward K t j = vand K t b := by
    change (points K t) ^ i.val * (points K t) ^ j.val = (points K t) ^ (i.val+j.val)
    rw [pow_add]
  simp_rw [mul_assoc,mul,back,mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : a=b
  · rw [if_pos he,smul_eq_mul,mul_one,Int.sign_mul_self]
    rw [if_pos (show i.val+j.val=a.val from congrArg Fin.val he.symm)]
    rfl
  · rw [if_neg he,smul_eq_mul,mul_zero,mul_zero]
    exact (if_neg (fun e => he (Fin.ext e.symm))).symm

def exponent {R : ℕ} (K : ℕ) (a : Vec R d) := ∑ j, (a j).val * K^j.val

def Fits (K : ℕ) (a : Vec (2*K) d) := ∀ j, (a j).val < K

instance fitsDecidable (a : Vec (2*K) d) : Decidable (Fits K a) := by
  unfold Fits
  infer_instance

def source (K : ℕ) (x : ℕ) (a : Vec (2*K) d) :=
  if Fits K a then x / 2^(exponent K a) % 2 else 0

def coeff (K x y : ℕ) (j : Vec (2*K) d) :=
  ∑ a : Vec (2*K) d, ∑ b : Vec (2*K) d,
    if ∀ l, (a l).val + (b l).val = (j l).val then source K x a * source K y b else 0

theorem coeff_bound (K x y : ℕ) (j : Vec (2*K) d) :
    coeff K x y j ≤ ((2*K)^d)^2 := by
  have one (x : ℕ) (a : Vec (2*K) d) : source K x a ≤ 1 := by
    unfold source
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · decide
  unfold coeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ∑ _ : Vec (2*K) d, 1)
    (fun a _ => sum_le_sum fun b _ => ?_)).trans ?_
  · split
    · exact Nat.mul_le_mul (one _ _) (one _ _)
    · decide
  · simp [Vec,sq]

theorem coeff_expand (K x y : ℕ) (j : Vec (2*K) d) :
    op (forward K) (forward K) (back K)
      (fun a => (source K x a : ℤ)) (fun a => (source K y a : ℤ)) j =
      (↑(scale K)^d:ℤ) * (coeff K x y j : ℤ) := by
  rw [op_expand,coeff]
  simp only [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · have h (l : Fin d) := interpolate (a l) (b l) (j l) (by
        have := ha l
        have := hb l
        omega)
      simp_rw [h]
      rw [prod_ite_zero]
      simp only [mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin]
      split <;> simp
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast
end

-- Solutions.FastMultiply
section
namespace XYSort.Fast
open Finset
variable {K d : ℕ}
private theorem bit_sum (x u : ℕ) :
    ∑ i ∈ range u, (x / 2^i % 2)*2^i = x % 2^u := by
  induction u with
  | zero => simp [Nat.mod_one]
  | succ u ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.mod_add_div x (2^u)
    have g := Nat.mod_add_div (x / 2^u) 2
    have b := Nat.mod_add_div x (2^u*2)
    rw [← Nat.div_div_eq_div_mul] at b
    have p := congrArg (fun z => 2^u * z) g
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^u)] at p
    omega

def inflate (a : Vec K d) : Vec (2*K) d := fun j => ⟨(a j).val,by have := (a j).isLt; omega⟩

theorem inflate_ok (a : Vec K d) : Fits K (inflate a) := fun j => (a j).isLt

theorem source_sum (K d x : ℕ) (h : x < 2^(K^d)) :
    ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) = x := by
  have he : ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) =
      ∑ a ∈ (univ : Finset (Vec (2*K) d)).filter (Fits K), (x / 2^(exponent K a) % 2) * 2^(exponent K a) := by
    simp [sum_filter,source,ite_mul]
  rw [he]
  conv_rhs => rw [← Nat.mod_eq_of_lt h,← bit_sum]
  apply sum_bij (fun a _ => exponent K a)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    exact mem_range.mpr (address_lt a')
  · intro a ha b hb eq
    have hm := (mem_filter.mp ha).2
    have hn := (mem_filter.mp hb).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    let b' : Vec K d := fun j => ⟨(b j).val,hn j⟩
    have h' : a'=b' := finFunctionFinEquiv.injective (Fin.ext eq)
    funext j
    exact Fin.ext (congrArg (@Fin.val K) (congrFun h' j))
  · intro i hi
    let t : Fin (K^d) := ⟨i,mem_range.mp hi⟩
    let a : Vec K d := finFunctionFinEquiv.symm t
    exact ⟨inflate a,mem_filter.mpr ⟨mem_univ _,inflate_ok a⟩,
      congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply t)⟩
  · intro a _
    rfl

theorem coeff_sum (K d x y : ℕ) (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ j : Vec (2*K) d, coeff K x y j * 2^(exponent K j) = x*y := by
  conv_rhs => rw [← source_sum K d x hx,← source_sum K d y hy]
  simp only [coeff,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · let c : Vec (2*K) d := fun j => ⟨(a j).val+(b j).val,by
        have := ha j
        have := hb j
        omega⟩
      have hc : exponent K c = exponent K a + exponent K b := by
        simp only [exponent,c,Nat.add_mul,sum_add_distrib]
      rw [Fintype.sum_eq_single c]
      · rw [if_pos (by intro j; rfl),hc,pow_add]
        ring
      · intro t ht
        rw [if_neg (fun h => ht (funext fun j => Fin.ext (h j).symm)),zero_mul]
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
scoped instance nonzero (P : Program) (n : ℕ) : NeZero (radix P n) :=
  ⟨(radix_pos P n).ne'⟩

def At {R d : ℕ} (P : Program) (n : ℕ) (s : Data) (a : ℕ)
    (x : Vec R d → ZMod (radix P n)) :=
  ∀ i, s.mem (a+address i) = (x i).val

def Table {R : ℕ} (P : Program) (n : ℕ) (s : Data) (c : ℕ) (M : Mat R (ZMod (radix P n))) :=
  ∀ i j, s.mem (c+i.val*R+j.val) = (M i j).val

theorem addr_eq {R d i : ℕ} (hi : i < R^d) :
    address (finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (R^d))) = i := by
  unfold address
  rw [Equiv.apply_symm_apply]

theorem addr_inj {R d : ℕ} {i j : Vec R d} (h : address i = address j) : i=j :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem At.move {P : Program} {n R d a b m : ℕ} {s z : Data}
    {x : Vec R d → ZMod (radix P n)} (h : At P n s a x) (fr : Frame s z b m)
    (apart : Apart a (R^d) b m) : At P n z a x := by
  intro i
  have := address_lt i
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem Table.move {P : Program} {n R a b m : ℕ} {s z : Data}
    {M : Mat R (ZMod (radix P n))} (h : Table P n s a M) (fr : Frame s z b m)
    (apart : Apart a (R*R) b m) : Table P n z a M := by
  intro i j
  have hi := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at hi
  have := j.isLt
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
end

-- Solutions.FastPlate
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dot {m : ℕ} (x y : Fin R → ZMod m) (u : ℕ) :=
  ∑ t : Fin R, if t.val < u then y t * x t else 0

theorem dot_succ {m : ℕ} (x y : Fin R → ZMod m) (u : Fin R) :
    dot x y (u.val+1) = dot x y u.val + y u * x u := by
  have split (t : Fin R) : (if t.val < u.val+1 then y t*x t else 0) =
      (if t.val < u.val then y t*x t else 0) + (if t=u then y t*x t else 0) := by
    by_cases h : t=u
    · subst t; simp
    · have ne : t.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,show t.val < u.val+1 ↔ t.val < u.val by omega]
  unfold dot
  simp_rw [split,sum_add_distrib]
  simp

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<7 ∨ j=9 ∨ j=10 ∨ 16<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem dot_correct {e : ℕ} (x y : Fin R → ZMod (radix P n))
    (hR : 0<R) (size : R<radix P n)
    (rr : s.reg 8=0) (rs : s.reg 10=R-1) (ru : s.reg 1=1) (rz : s.reg 7=0)
    (ra : s.reg 5=a) (rc : s.reg 6=c) (re : s.reg 27=e)
    (ha : ∀ t : Fin R, a+t.val*e < radix P n) (hc : c+R < radix P n)
    (hx : ∀ t : Fin R, s.mem (a+t.val*e)=(x t).val)
    (hy : ∀ t : Fin R, s.mem (c+t.val)=(y t).val) :
    ∃ z, Exec P X Y tape dotCmd s (10*R+2) z ∧ Hold s z ∧
      z.reg 7=(∑ t, y t*x t).val := by
  let I (u : ℕ) (v : Data) := Hold s v ∧ v.reg 7=(dot x y u).val
  have init : I 0 s := ⟨⟨rfl,fun _ _ => rfl⟩,by simp [dot,rz]⟩
  have step (u : ℕ) (hu : u<R) (v : Data) (w : ℕ → Fin (radix P n))
      (start : v.reg 8=0+u) (stop : v.reg 10=0+R-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ z, Exec P X Y w (straight dotCode) v 7 z ∧ z.reg 8=0+u ∧
        z.reg 10=0+R-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 8 (0+u+1)) := by
    let t : Fin R := ⟨u,hu⟩
    obtain ⟨⟨mem,stay⟩,sum⟩ := inv
    let z := calculate P X Y w v dotCode
    have keep (j : ℕ) (hj : j<7 ∨ 7<j ∧ j<11 ∨ 16<j) : z.reg j=v.reg j := by
      simp only [z,calculate,dotCode,Prim.eval,Data.write,show j ≠ 7 by omega,
        show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
        show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,if_false]
    refine ⟨z,straight_exec P X Y dotCode w v,(keep 8 (by decide)).trans start,
      (keep 10 (by decide)).trans stop,(keep 1 (by decide)).trans one,⟨mem,?_⟩,?_⟩
    · intro j hj
      exact (show (z.write _ 8 _).reg j = z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (stay j hj))
    have sa : a+u*e < radix P n := ha t
    have se : u*e < radix P n := by omega
    have sc : c+u < radix P n := by omega
    have xm : s.mem (a+u*e)=(x t).val := hx t
    have ym : s.mem (c+u)=(y t).val := hy t
    have out : (dot x y (u+1)).val = ((dot x y u).val + ((y t).val * (x t).val % radix P n)) % radix P n :=
      (congrArg ZMod.val (dot_succ x y t)).trans (by rw [ZMod.val_add,ZMod.val_mul])
    simp (config := {decide:=true}) only [z,calculate,dotCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,start,zero_add,sum,stay 5 (by decide),stay 6 (by decide),
      stay 27 (by decide),ra,rc,re,mem,Nat.mod_eq_of_lt se,Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sc,xm,ym,Nat.mod_eq_of_lt (x t).val_lt,Nat.mod_eq_of_lt (y t).val_lt,out]
  obtain ⟨z,run,_,_,_,keep,out⟩ := exec_range (cur:=8) (last:=10) (one:=1) (base:=0) (m:=R)
    P X Y tape s (straight dotCode) I 7 (by decide) (by decide) (by omega) (by omega)
      rr (by omega) ru init step
  refine ⟨z,run,keep,?_⟩
  simpa [dot, Fin.isLt] using out

end XYSort.RAM.FM
end

-- Solutions.FastCell
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 800000 in
theorem cell_correct (i : Vec R d) (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s) (ri : s.reg 2=address i)
    (ra : s.reg 22=a) (rr : s.reg 25=R) (rc : s.reg 26=c)
    (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hc : c+R*R < radix P n)
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape cell s (10+(10*R+2)) z ∧
      z.reg 2 = address i ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 7=(plate M j x i).val := by
  let v := calculate P X Y tape s prepareDot
  let A := a+(address i-(i j).val*R^j.val)
  let C := c+(i j).val*R
  have eq (t : Fin R) : A+t.val*R^j.val=a+address (Function.update i j t) := by
    rw [address_update,address_digit,← Nat.add_assoc]
  have off (t : Fin R) : A+t.val*R^j.val<radix P n := by
    rw [eq]; have := address_lt (Function.update i j t); omega
  have le := Nat.mul_le_mul_right (R^j.val) (Nat.mod_le (address i/R^j.val) R)
  rw [address_digit] at le
  have digit := le.trans (Nat.div_mul_le_self ..)
  have ai := address_lt i
  have di := Nat.div_le_self (address i) (R^j.val)
  have row := Nat.mul_le_mul_right R (show (i j).val+1≤R from (i j).isLt)
  rw [Nat.succ_mul] at row
  have hR := (i j).isLt
  have cc : C+R < radix P n := by unfold C; omega
  have keep (k : ℕ) (hk : k<3 ∨ k=9 ∨ 10<k) : v.reg k=s.reg k := by
    simp only [v,calculate,prepareDot,Prim.eval,Data.write,show k ≠ 3 by omega,
      show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 10 by omega,if_false]
  have setup : v.reg 10=R-1 ∧ v.reg 5=A ∧ v.reg 6=C := by
    have part := off (i j)
    have mA : A < radix P n := by omega
    have mC : C < radix P n := by omega
    unfold A at mA
    unfold C at mC
    simp (config := {decide:=true}) only [v,calculate,prepareDot,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ri,rr,re,rc,ra,base.2.1,A,C,
      Nat.mod_eq_of_lt (show address i / R^j.val < radix P n by omega),address_digit,
      Nat.mod_eq_of_lt (show (i j).val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R < radix P n by omega),
      show address i + radix P n - (i j).val*R^j.val =
        address i - (i j).val*R^j.val + radix P n by omega,
      show R + radix P n - 1 = R-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show R-1 < radix P n by omega),
      Nat.mod_eq_of_lt (show address i-(i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt mA,Nat.mod_eq_of_lt mC,and_self]
  obtain ⟨z,run,⟨mem,k⟩,sum⟩ := dot_correct P X Y (dropTape tape 10) v
    (fun t => x (Function.update i j t)) (M (i j)) (by omega) (by omega)
    (by change 0%radix P n=0; simp) setup.1 base.2.1 (by change 0%radix P n=0; simp)
    setup.2.1 setup.2.2 re off cc
    (fun t => by rw [eq]; exact hx _) (fun t => hM _ _)
  refine ⟨z,.seq (straight_exec P X Y prepareDot tape s) run,
    (k 2 (by decide)).trans ri,?_,mem,sum⟩
  intro l hl
  exact (k l (by omega)).trans (keep l (by omega))

end XYSort.RAM.FM
end

-- Solutions.FastLayer
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem pass_correct (f : Cmd) (cost dst : ℕ)
    (y : Vec R d → ZMod (radix P n))
    (base : Base n s) (reg : 21<dst) (rb : s.reg dst=b) (rl : s.reg 24=R^d)
    (hb : b+R^d < radix P n)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 2=address i → Stable s v 21 → Frame s v b (R^d) →
      ∃ z, Exec P X Y w f v cost z ∧ z.reg 2 = address i ∧ Stable v z 21 ∧
        z.mem=v.mem ∧ z.reg 7=(y i).val) :
    ∃ z, Exec P X Y tape (pass dst f) s ((cost+2+3)*R^d+3) z ∧
      Stable s z 21 ∧ Frame s z b (R^d) ∧ At P n z b y := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b+i ∨ b+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (b+address l) = (y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (.seq f (straight (send dst))) v (cost+2) z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    obtain ⟨p,run,pi,stay,mem,out⟩ :=
      compute l v u (vi.trans al.symm) keep (fun j hj => inv.1 j (by omega))
    let z := calculate P X Y (dropTape u cost) p (send dst)
    have write (j : ℕ) : z.mem j =
        if j = b+i then (y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,send,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(stay dst (by omega)).trans ((keep dst (by omega)).trans rb),
        pi,al,Nat.mod_eq_of_lt (show b+i < radix P n by omega),out,mem]
    refine ⟨z,.seq run (straight_exec P X Y (send dst) _ p),pi.trans al,?_,?_,?_⟩
    · intro j hj
      exact (show z.reg j=p.reg j from if_neg (by omega)).trans (stay j hj)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (.seq f (straight (send dst))) (cost+2) I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

def layerCost (R d : ℕ) := ((10+(10*R+2)+2+3)*R^d+3)+((2+2+3)*R^d+3)

theorem layer_correct (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape layer s (layerCost R d) z ∧ Stable s z 21 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (plate M j x) := by
  obtain ⟨v, run, stay, fr, out⟩ := pass_correct P X Y tape s cell (10+(10*R+2)) 23
    (plate M j x) base (by decide) rb rl hb
    (fun i v w vi keep fr => cell_correct P X Y w v i j (base_keep base keep) vi
      ((keep 22 (by decide)).trans ra) ((keep 25 (by decide)).trans rr)
      ((keep 26 (by decide)).trans rc) ((keep 27 (by decide)).trans re)
      ha hc (hx.move fr sep) (hM.move fr tab))
  obtain ⟨z, run', stay', fr', out'⟩ := pass_correct P X Y
    (dropTape tape ((10+(10*R+2)+2+3)*R^d+3)) v (straight copy) 2 22
    (plate M j x) (base_keep base stay) (by decide) ((stay 22 (by decide)).trans ra)
    ((stay 24 (by decide)).trans rl) ha (by
      intro i p w vi keep fp
      let q := calculate P X Y w p copy
      refine ⟨q,straight_exec P X Y copy w p,vi,?_,rfl,?_⟩
      · intro k hk
        simp only [q,calculate,copy,Prim.eval,Data.write,show k ≠ 3 by omega,
          show k ≠ 7 by omega,if_false]
      have := address_lt i
      have m := (fp (b+address i) (by unfold Apart at sep; omega)).trans (out i)
      simp (config := {decide:=true}) only [q,calculate,copy,Prim.eval,Data.write,Op.eval,
        if_false,if_true,(keep 23 (by decide)).trans ((stay 23 (by decide)).trans rb),
        vi,Nat.mod_eq_of_lt (show b+address i<radix P n by omega),m,
        Nat.mod_eq_of_lt (plate M j x i).val_lt])
  exact ⟨z,.seq run run',fun i hi => (stay' i hi).trans (stay i hi),
    fun k ka kb => (fr' k ka).trans (fr k kb),out'⟩

end XYSort.RAM.FM
end

-- Solutions.FastTensor
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def tensorCost (R d : ℕ) := 3+((layerCost R d+1+3)*d+2)

theorem tensor_correct
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (rd : s.reg 29=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape tensorCmd s (tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let I (u : ℕ) (v : Data) :=
    (∀ k, k<2 ∨ k=9 ∨ (21<k ∧ k≤26) ∨ 29<k → v.reg k=s.reg k) ∧
    (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → v.mem k=s.mem k) ∧
    v.reg 27=R^u ∧ Table P n v c M ∧ At P n v a (sweep M x u)
  let v := calculate P X Y tape s initTensor
  have init : I 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,?_,hM,hx⟩
    · intro k hk
      simp only [v,calculate,initTensor,Prim.eval,Data.write,show k ≠ 27 by omega,
        show k ≠ 28 by omega,show k ≠ 29 by omega,if_false]
    · exact (Nat.mod_eq_of_lt (show 1<radix P n by omega)).trans (pow_zero R).symm
  have stop : v.reg 29=0+d-1 := by
    change (s.reg 29+radix P n-s.reg 1)%radix P n=_
    rw [rd,base.2.1,show d+radix P n-1=d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  have step (i : ℕ) (hi : i<d) (p : Data) (w : ℕ → Fin (radix P n))
      (st : p.reg 28=0+i) (sp : p.reg 29=0+d-1) (unit : p.reg 1=1)
      (inv : I i p) :
      ∃ q, Exec P X Y w tensorBody p (layerCost R d+1) q ∧
        q.reg 28=0+i ∧ q.reg 29=0+d-1 ∧ q.reg 1=1 ∧
        I (i+1) (q.write (radix P n) 28 (0+i+1)) := by
    obtain ⟨keep,frame,re,tbl,arr⟩ := inv
    have bp : Base n p := ⟨(keep 0 (by decide)).trans base.1,unit,
      (keep 9 (by decide)).trans base.2.2⟩
    have pr := (keep 25 (by decide)).trans rr
    obtain ⟨r,run,stay,fr,out⟩ := layer_correct P X Y w p ⟨i,hi⟩ bp
      ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
      ((keep 24 (by decide)).trans rl) pr ((keep 26 (by decide)).trans rc) re
      ha hb hc sep tab arr tbl
    let q := r.write (radix P n) 27 (r.reg 27*r.reg 25)
    have eq : Exec P X Y (dropTape w (layerCost R d)) (.bin 27 .mul 27 25) r 1 q := .prim _
    refine ⟨q,.seq run eq,(stay 28 (by decide)).trans st,(stay 29 (by decide)).trans sp,
      (stay 1 (by decide)).trans unit,?_,fun k ka kb => (fr k ka kb).trans (frame k ka kb),
      ?_,?_,?_⟩
    · intro k hk
      exact (show (q.write _ 28 _).reg k=q.reg k from if_neg (by omega)).trans
        ((show q.reg k=r.reg k from if_neg (by omega)).trans
          ((stay k (by omega)).trans (keep k hk)))
    · change (r.reg 27*r.reg 25)%radix P n=_
      have le := Nat.pow_le_pow_right hr (show i+1≤d from hi)
      rw [stay 27 (by decide),stay 25 (by decide),pr,re,← pow_succ,Nat.mod_eq_of_lt (by omega)]
    · intro l j
      have row := Nat.mul_le_mul_right R (show l.val+1≤R from l.isLt)
      rw [Nat.succ_mul] at row
      have := j.isLt
      unfold Apart at ta tab
      exact (fr (c+l.val*R+j.val) (by omega) (by omega)).trans (tbl _ _)
    · rw [XYSort.Fast.sweep,dif_pos hi]
      exact out
  obtain ⟨z,run,_,_,_,keep,frame,_,_,arr⟩ := exec_range (cur:=28) (last:=29) (one:=1)
    (base:=0) (m:=d) P X Y (dropTape tape 3) v tensorBody I (layerCost R d+1)
    (by decide) (by decide) (by omega) (by omega) (by change 0%radix P n=0; simp)
    stop base.2.1 init step
  exact ⟨z,.seq (straight_exec P X Y initTensor tape s) run,
    fun k hk => keep k (by omega),frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastPoint
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
theorem pointwise_correct {n R d a b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+3, ∃ z, Exec P X Y tape pointwise s t z ∧ Stable s z 21 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < a+i ∨ a+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (a+address l) = (x l * y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight point) v 6 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i) (by omega)).trans (by simpa only [al] using hx l :
      s.mem (a+i) = (x l).val)
    have vy := (inv.1 (b+i) (by unfold Apart at sep; omega)).trans (by simpa only [al] using hy l :
      s.mem (b+i) = (y l).val)
    let z := calculate P X Y u v point
    have write (j : ℕ) : z.mem j =
        if j = a+i then (x l * y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,point,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        vi,Nat.mod_eq_of_lt (show a+i < radix P n by omega),
        Nat.mod_eq_of_lt (show b+i < radix P n by omega),vx,vy,
        Nat.mod_eq_of_lt (ZMod.val_lt (x l)),Nat.mod_eq_of_lt (ZMod.val_lt (y l)), ZMod.val_mul]
    refine ⟨z,straight_exec P X Y point u v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,point,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight point) 6 I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨_,by omega,z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

end XYSort.RAM.FM
end

-- Solutions.FastDispatch
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem dispatch_correct {src mat : ℕ}
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (hs : 29<src) (hm : 29<mat)
    (base : Base n s)
    (ra : s.reg src=a) (rb : s.reg 32=b) (rl : s.reg 33=R^d)
    (rr : s.reg 34=R) (rc : s.reg mat=c) (rd : s.reg 35=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape (dispatch src mat) s (6+tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let p := calculate P X Y tape s (dispatchCode src mat)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,dispatchCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 29 by omega,if_false]
  have rfit : R≤R^d := Nat.le_self_pow (show d≠0 by omega) R
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d ∧ p.reg 25=R ∧
      p.reg 26=c ∧ p.reg 29=d := by
    simp (config := {decide := true}) only [p,calculate,dispatchCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rc,base.2.2,Nat.add_zero,show mat≠22 by omega,
      show mat≠23 by omega,show mat≠24 by omega,show mat≠25 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),Nat.mod_eq_of_lt (show R<radix P n by omega),
      Nat.mod_eq_of_lt (show c<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨pa,pb,pl,pr,pc,pd⟩ := regs
  obtain ⟨z,run,stay,frame,out⟩ := tensor_correct P X Y (dropTape tape 6) p
    (base_keep base keep) pa pb pl pr pc pd hr hd fit ha hb hc sep tab hx hM ta
  exact ⟨z,.seq (straight_exec P X Y (dispatchCode src mat) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩

theorem runPoint_correct {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 30=a) (rb : s.reg 31=b) (rl : s.reg 33=R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+6, ∃ z, Exec P X Y tape runPoint s t z ∧ Stable s z 29 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let p := calculate P X Y tape s pointCode
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,pointCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,if_false]
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d := by
    simp (config := {decide := true}) only [p,calculate,pointCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),and_self]
  obtain ⟨t,ht,z,run,stay,frame,out⟩ := pointwise_correct P X Y (dropTape tape 3) p
    (base_keep base keep) regs.1 regs.2.1 regs.2.2 ha hb sep hx hy
  exact ⟨3+t,by omega,z,.seq (straight_exec P X Y pointCode tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩

end XYSort.RAM.FM
end

-- Solutions.FastKernel
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem kernel_cost {q : ℕ} (hr : 0 < R) (hq : q ≤ 20*R^d+6) :
    (6+tensorCost R d)+((6+tensorCost R d)+(q+(6+tensorCost R d))) ≤
      (30*R+200)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.pow_pos hr
  have hdn := Nat.mul_le_mul_left d hn
  rw [Nat.mul_one,Nat.mul_comm d] at hdn
  rw [tensorCost,layerCost]
  ring_nf
  omega

theorem kernel_correct
    {x y : Vec R d → ZMod (radix P n)}
    {U V W : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 30=a) (rb : s.reg 31=a+R^d) (rc : s.reg 32=a+2*R^d)
    (rl : s.reg 33=R^d) (rr : s.reg 34=R) (rd : s.reg 35=d)
    (ru : s.reg 36=u) (rv : s.reg 37=v) (rw : s.reg 38=w)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+3*R^d < radix P n)
    (hu : u+R*R < radix P n) (hv : v+R*R < radix P n) (hw : w+R*R < radix P n)
    (su : Apart u (R*R) a (3*R^d)) (sv : Apart v (R*R) a (3*R^d))
    (sw : Apart w (R*R) a (3*R^d))
    (hx : At P n s a x) (hy : At P n s (a+R^d) y)
    (tU : Table P n s u U) (tV : Table P n s v V) (tW : Table P n s w W) :
    ∃ t ≤ (30*R+200)*(d+1)*R^d, ∃ z, Exec P X Y tape kernel s t z ∧
      Stable s z 29 ∧ Frame s z a (3*R^d) ∧ At P n z a (op U V W x y) := by
  unfold Apart at su sv sw
  have ha' : a+R^d < radix P n := by omega
  have hb' : (a+R^d)+R^d < radix P n := by omega
  have hc' : (a+2*R^d)+R^d < radix P n := by omega
  obtain ⟨p,r₁,k₁,f₁,o₁⟩ := dispatch_correct P X Y tape s (src:=30) (mat:=36)
    (by decide) (by decide) base ra rc rl rr ru rd hr hd fit ha' hc' hu
    (.inl (by omega)) (by unfold Apart; omega) hx tU (by unfold Apart; omega)
  have s₁ : Frame s p a (3*R^d) := fun i hi => f₁ i (by omega) (by omega)
  have y₁ : At P n p (a+R^d) y := by
    intro i
    have := address_lt i
    exact (f₁ _ (by omega) (by omega)).trans (hy i)
  let w₁ := dropTape tape (6+tensorCost R d)
  obtain ⟨q,r₂,k₂,f₂,o₂⟩ := dispatch_correct P X Y w₁ p (src:=31) (mat:=37)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 31 (by decide)).trans rb)
    ((k₁ 32 (by decide)).trans rc) ((k₁ 33 (by decide)).trans rl) ((k₁ 34 (by decide)).trans rr)
    ((k₁ 37 (by decide)).trans rv) ((k₁ 35 (by decide)).trans rd) hr hd fit hb' hc' hv
    (.inl (by omega)) (by unfold Apart; omega) y₁ (tV.move s₁ sv) (by unfold Apart; omega)
  have s₂ : Frame s q a (3*R^d) :=
    fun i hi => (f₂ i (by omega) (by omega)).trans (s₁ i hi)
  have g₂ : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have x₂ : At P n q a (tensor U x) := by
    intro i
    have := address_lt i
    exact (f₂ _ (by omega) (by omega)).trans (o₁ i)
  let w₂ := dropTape w₁ (6+tensorCost R d)
  obtain ⟨t,ht,r,r₃,k₃,f₃,o₃⟩ := runPoint_correct P X Y w₂ q (base_keep base g₂)
    ((g₂ 30 (by decide)).trans ra) ((g₂ 31 (by decide)).trans rb)
    ((g₂ 33 (by decide)).trans rl) ha' hb' (.inl le_rfl) x₂ o₂
  have s₃ : Frame s r a (3*R^d) :=
    fun i hi => (f₃ i (by omega)).trans (s₂ i hi)
  have g₃ : Stable s r 29 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  obtain ⟨z,r₄,k₄,f₄,o₄⟩ := dispatch_correct P X Y (dropTape w₂ t) r (src:=30) (mat:=38)
    (by decide) (by decide) (base_keep base g₃) ((g₃ 30 (by decide)).trans ra)
    ((g₃ 32 (by decide)).trans rc) ((g₃ 33 (by decide)).trans rl) ((g₃ 34 (by decide)).trans rr)
    ((g₃ 38 (by decide)).trans rw) ((g₃ 35 (by decide)).trans rd) hr hd fit ha' hc' hw
    (.inl (by omega)) (by unfold Apart; omega) o₃ (tW.move s₃ sw) (by unfold Apart; omega)
  exact ⟨_,kernel_cost hr ht,z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),
    fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi => (f₄ i (by omega) (by omega)).trans (s₃ i hi),o₄⟩

end XYSort.RAM.FM
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem signed_word {r : ℕ} [NeZero r] (x : ℤ) :
    (x.toNat%r+r-(-x).toNat%r)%r = (x : ZMod r).val := by
  have hr : (-x).toNat%r ≤ x.toNat%r+r :=
    (Nat.mod_lt _ (NeZero.pos r)).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub hr,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
    ZMod.natCast_self,add_zero]
  have e : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  exact congrArg ZMod.val (by simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod r)) e)

private theorem matrix_off (i j : Fin R) :
    i.val*R+j.val < R*R := by
  have le := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at le
  omega

private theorem matrix_inj {i j k l : Fin R}
    (h : a+i.val*R+j.val = a+(k.val*R+l.val)) : (i,j)=(k,l) := by
  have e : i.val=k.val := by
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · have le := Nat.mul_le_mul_right R (show i.val+1≤k.val from lt)
      rw [Nat.succ_mul] at le
      omega
    · exact eq
    · have le := Nat.mul_le_mul_right R (show k.val+1 ≤ i.val from gt)
      rw [Nat.succ_mul] at le
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by change j.val=l.val; omega))

private theorem installList_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (is : List (Fin R × Fin R))
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ z, Exec P X Y tape (installList M is) s (6*is.length) z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ ∀ i j : Fin R, z.mem (a+i.val*R+j.val) =
        if (i,j)∈is then (M i j : ZMod (radix P n)).val else s.mem (a+i.val*R+j.val) := by
  induction is with
  | nil =>
    rw [installList,List.length_nil,mul_zero]
    exact ⟨s,.skip,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => if_neg (by simp) |>.symm⟩
  | cons p is ih =>
    obtain ⟨k,l⟩ := p
    obtain ⟨w,ew,sw,fw,tw⟩ := ih
    let z := calculate P X Y (dropTape tape (6*is.length)) w
      (installOps (k.val*R+l.val) (M k l))
    have ez : Exec P X Y (dropTape tape (6*is.length))
        (straight (installOps (k.val*R+l.val) (M k l))) w 6 z :=
      straight_exec P X Y _ _ _
    have off := matrix_off k l
    have w22 := (sw 22 (by decide)).trans ra
    have writes (m : ℕ) : z.mem m = if m=a+(k.val*R+l.val) then
        (M k l : ZMod (radix P n)).val else w.mem m := by
      simp (config := {decide := true}) only [z,installOps,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_true,if_false,w22,
        Nat.mod_eq_of_lt (show k.val*R+l.val<radix P n by omega),
        Nat.mod_eq_of_lt (show a+(k.val*R+l.val)<radix P n by omega),signed_word]
    rw [List.length_cons,Nat.mul_succ,installList]
    refine ⟨z,.seq ew ez,?_,?_,?_⟩
    · intro m hm
      simp only [z,installOps,calculate,Prim.eval,Data.write,Data.store,if_false,
        show m≠2 by omega,show m≠3 by omega,sw m hm]
    · intro m hm
      rw [writes,if_neg (by omega),fw _ hm]
    · intro i j
      simp only [writes,List.mem_cons]
      by_cases e : (i,j)=(k,l)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [if_pos (by omega),if_pos (Or.inl rfl)]
      · simp only [if_neg (fun eq => e (matrix_inj eq)),or_iff_right e,tw]

theorem install_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (_base : Base n s)
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+1, ∃ z, Exec P X Y tape (install M) s t z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  obtain ⟨z,ez,sz,fz,tz⟩ := installList_correct P X Y tape s M Finset.univ.toList ra ha
  refine ⟨_,?_,z,ez,sz,fz,?_⟩
  · simp only [Finset.length_toList, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_assoc]
    omega
  · intro i j
    simpa using tz i j

end XYSort.RAM.FM
end

-- Solutions.FastExponent
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n K d : ℕ}
private def digit (K x j : ℕ) := x/(2*K)^j%(2*K)

private def digPrefix (K x h : ℕ) := ∑ j ∈ range h, digit K x j * K^j

private def flag (K x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => if K ≤ digit K x h then 0 else flag K x h

private theorem flag_eq (K x h : ℕ) :
    flag K x h = if ∀ j : Fin h, digit K x j.val < K then 1 else 0 := by
  induction h with
  | zero => simp [flag]
  | succ h ih =>
    have iff : (∀ j : Fin (h+1), digit K x j.val < K) ↔
        (∀ j : Fin h, digit K x j.val < K) ∧ digit K x h < K := by
      constructor
      · intro H
        exact ⟨fun j => H j.castSucc,H (Fin.last h)⟩
      rintro ⟨g,w⟩ j
      by_cases e : j.val=h
      · rw [e]; exact w
      · exact g ⟨j.val,by omega⟩
    simp only [flag,ih,iff]
    split_ifs <;> grind

private theorem flag_full (i : Vec (2*K) d) :
    flag K (address i) d = (if Fits K i then 1 else 0) := by
  rw [flag_eq]
  simp only [digit,address_digit,Fits]

private theorem prefix_full (i : Vec (2*K) d) :
    digPrefix K (address i) d = exponent K i := by
  rw [digPrefix,← Fin.sum_univ_eq_sum_range (fun j => digit K (address i) j*K^j)]
  simp only [digit,address_digit,exponent]

private theorem prefix_next (K x j : ℕ) :
    digPrefix K x (j+1) = digPrefix K x j + digit K x j*K^j := sum_range_succ _ _

private theorem prefix_lt (x h : ℕ) (hk : 2≤K) :
    digPrefix K x h < (2*K)^h := by
  induction h with
  | zero => simp [digPrefix]
  | succ j ih =>
    have dg : digit K x j < 2*K := Nat.mod_lt _ (by omega)
    have le := Nat.mul_le_mul_right ((2*K)^j) dg
    rw [Nat.succ_mul, Nat.mul_comm (2*K) (_^_)] at le
    have sub := Nat.mul_le_mul_left (digit K x j) (Nat.pow_le_pow_left (show K≤2*K by omega) j)
    rw [prefix_next,pow_succ]
    omega

theorem axis_room {R : ℕ} (hk : 2≤K) (space : 4*((2*K)^d)^3+2<R) :
    (2*K)^d+1<R ∧ d+1<R ∧ 1<R := by
  have le : (2*K)^d ≤ ((2*K)^d)^3 := Nat.le_self_pow (by decide) _
  have lt : d < (2*K)^d := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

theorem exponent_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Vec (2*K) d)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (base : Base n s) (ri : s.reg 20=address i)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d) :
    ∃ u ≤ 30*(d+1), ∃ z, Exec P X Y tape exponentCmd s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=exponent K i ∧ z.reg 3=(if Fits K i then 1 else 0) := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  let x := address i
  have addr : x < radix P n := (address_lt i).trans (by omega)
  let I := fun (j : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=digPrefix K x j ∧
    w.reg 3=flag K x j ∧ w.reg 5=K^j ∧ w.reg 6=(2*K)^j
  let y := calculate P X Y tape s expInit
  have ey : Exec P X Y tape (straight expInit) s 5 y := straight_exec P X Y expInit tape s
  have sy (l : ℕ) (hl : l<2 ∨ 6<l) : y.reg l = s.reg l := by
    simp only [y,expInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega]
  have start : I 0 y := by
    refine ⟨rfl,fun j hj => sy j (by omega),?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [y,expInit,calculate,Prim.eval,Data.write,digPrefix,flag,
        Nat.mod_eq_of_lt one]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 4=1+j) (stop : w.reg 27=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ b, Exec P X Y τ expStep w 8 b ∧ b.reg 4=1+j ∧ b.reg 27=1+d-1 ∧ b.reg 1=1 ∧
        I (j+1) (b.write (radix P n) 4 (1+j+1)) := by
    obtain ⟨mw,sw,w2,w3,w5,w6⟩ := inv
    let v := calculate P X Y τ w expOps
    have ev : Exec P X Y τ (straight expOps) w 6 v := straight_exec P X Y expOps τ w
    have sv (l : ℕ) (hl : l<2 ∨ l=3 ∨ l=4 ∨ 8<l) : v.reg l=w.reg l := by
      simp only [v,expOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,
        show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
    have quot : x/(2*K)^j < radix P n := (Nat.div_le_self _ _).trans_lt addr
    have dg : digit K x j < radix P n := (Nat.mod_le _ _).trans_lt quot
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have ph := (prefix_lt x (j+1) hk).trans bp
    have high : digPrefix K x j + digit K x j*K^j <radix P n := (prefix_next K x j) ▸ ph
    have mul : digit K x j*K^j<radix P n := by omega
    have vals : v.reg 2=digPrefix K x (j+1) ∧ v.reg 5=K^(j+1) ∧ v.reg 6=(2*K)^(j+1) ∧
        v.reg 7=digit K x j := by
      have h20 : w.reg 20=x := (sw 20 (by decide)).trans ri
      have h25 := (sw 25 (by decide)).trans r25
      have h26 := (sw 26 (by decide)).trans r26
      rw [pow_succ] at bp kp
      unfold digit at dg high mul
      simp (config := {decide := true}) only [v,expOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w5,w6,h20,h25,h26,Nat.mod_eq_of_lt quot,Nat.mod_eq_of_lt dg,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
        prefix_next,digit,pow_succ,and_self]
    have v26 := (sv 26 (by decide)).trans ((sw 26 (by decide)).trans r26)
    have choose : ∃ b, Exec P X Y (dropTape τ 6) expFlag v 2 b ∧ b.mem=v.mem ∧
        (∀ l, l≠3 → b.reg l=v.reg l) ∧ b.reg 3=flag K x (j+1) := by
      rw [flag]
      split
      next yes =>
        have le : v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact yes
        refine ⟨_,.ifTrue le (.prim _),rfl,fun _ h => if_neg h,Nat.zero_mod _⟩
      next no =>
        have gt : ¬ v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact no
        exact ⟨v,.ifFalse gt .skip,rfl,fun _ _ => rfl,(sv _ (by decide)).trans w3⟩
    obtain ⟨b,eb,mb,sb,b3⟩ := choose
    refine ⟨b,.seq ev eb,?_,?_,?_,mb.trans mw,?_,?_,?_,?_,?_⟩
    · rw [sb _ (by decide),sv _ (by decide),cur]
    · rw [sb _ (by decide),sv _ (by decide),stop]
    · rw [sb _ (by decide),sv _ (by decide),unit]
    · intro l hl
      exact (show (b.write (radix P n) 4 (1+j+1)).reg l=b.reg l from if_neg (by omega)).trans
        ((sb l (by omega)).trans ((sv l (by omega)).trans (sw l hl)))
    · exact (sb _ (by decide)).trans vals.1
    · exact b3
    · exact (sb _ (by decide)).trans vals.2.1
    · exact (sb _ (by decide)).trans vals.2.2.1
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,_⟩ := exec_range (base:=1) (m:=d) (cur:=4) (last:=27) (one:=1)
    P X Y (dropTape tape 5) y expStep I 8 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sy 27 (by decide)).trans (by omega))
    ((sy 1 (by decide)).trans base.2.1) start step
  exact ⟨_,by omega,z,.seq ey ez,mz,sz,z2.trans (prefix_full i),z3.trans (flag_full i)⟩

end XYSort.RAM.FM
end

-- Solutions.FastPad
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d : ℕ}
theorem fits_exponent_lt {i : Vec (2*K) d} (h : Fits K i) :
    exponent K i < K^d := by
  let j : Vec K d := fun l => ⟨(i l).val,h l⟩
  have e : address j=exponent K i := by
    unfold address
    rw [finFunctionFinEquiv_apply]
    rfl
  exact e ▸ address_lt j

private theorem padRead_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a x : ℕ) (i : Vec (2*K) d)
    (af : a+K^d<radix P n)
    (r2 : s.reg 2=exponent K i) (r3 : s.reg 3=(if Fits K i then 1 else 0))
    (r9 : s.reg 9=0) (ra : s.reg 22=a)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape padRead s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2 = ((source K x i : ZMod (radix P n))).val := by
  by_cases h : Fits K i
  · have gt : ¬s.reg 3≤s.reg 9 := by rw [r3,if_pos h,r9]; decide
    let z := calculate P X Y (dropTape tape 1) s padLoad
    have ex : Exec P X Y (dropTape tape 1) (straight padLoad) s 2 z :=
      straight_exec P X Y padLoad _ _
    refine ⟨4,le_rfl,z,.ifFalse gt ex,rfl,?_,?_⟩
    · intro l hl
      simp only [z,padLoad,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega]
    have bound := fits_exponent_lt h
    simp (config := {decide := true}) only [z,padLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,r2,ra,Nat.mod_eq_of_lt (show a+exponent K i < radix P n by omega),
      src _ bound,source,if_pos h,ZMod.val_natCast]
  · have le : s.reg 3≤s.reg 9 := by rw [r3,if_neg h,r9]
    refine ⟨2,by decide,_,.ifTrue le (.prim _),rfl,fun l hl => if_neg (by omega),?_⟩
    change 0 % radix P n = _
    simp [source,h]

set_option maxHeartbeats 800000 in
theorem pad_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b x : ℕ)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (r24 : s.reg 24=(2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 60*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape padCmd s u z ∧ Stable s z 29 ∧
      Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  have pos : 0 < (2*K)^d := by positivity
  let I := fun (j : ℕ) (w : Data) =>
    Stable s w 21 ∧ Frame s w b ((2*K)^d) ∧
    ∀ i : Vec (2*K) d, address i < j →
      w.mem (b+address i) = ((source K x i : ZMod (radix P n))).val
  let y := calculate P X Y tape s padInit
  have ey : Exec P X Y tape (straight padInit) s 2 y := straight_exec P X Y padInit tape s
  have sy : Stable s y 21 := by
    intro l hl
    simp only [y,padInit,calculate,Prim.eval,Data.write,if_false,show l≠20 by omega,
      show l≠21 by omega]
  have y20 : y.reg 20=0 := by simp [y,padInit,calculate,Prim.eval,Data.write]
  have y21 : y.reg 21=0+(2*K)^d-1 := by
    simp (config := {decide := true}) only [y,padInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r24,base.2.1,show (2*K)^d+radix P n-1 = (2*K)^d-1+radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show (2*K)^d-1<radix P n by omega),zero_add]
  have start : I 0 y := ⟨sy,fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (j : ℕ) (hj : j<(2*K)^d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+j) (stop : w.reg 21=0+(2*K)^d-1) (unit : w.reg 1=1)
      (inv : I j w) :
      ∃ t z, Exec P X Y τ padStep w t z ∧ 0≤t ∧ t≤30*(d+1)+6 ∧
        z.reg 20=0+j ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (j+1) (z.write (radix P n) 20 (0+j+1)) := by
    obtain ⟨sw,mw,atw⟩ := inv
    let i : Vec (2*K) d := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((2*K)^d))
    have hi : address i=j := addr_eq hj
    obtain ⟨u,hu,v,ev,mv,sv,v2,v3⟩ := exponent_correct P X Y τ w i hk space
      (base_keep base sw) (cur.trans (by omega)) ((sw _ (by decide)).trans r25)
      ((sw _ (by decide)).trans r26) ((sw _ (by decide)).trans r27)
    have srcv (l : ℕ) (hl : l<K^d) : v.mem (a+l)=x/2^l%2 := by
      unfold Apart at sep
      rw [mv,mw _ (by omega),src _ hl]
    obtain ⟨p,hp,r,er,mr,sr,r2⟩ := padRead_correct P X Y (dropTape τ u) v a x i af v2 v3
      (base_keep (base_keep base sw) sv).2.2
      ((sv _ (by decide)).trans ((sw _ (by decide)).trans ra)) srcv
    have rwreg : Stable w r 19 := fun l h => (sr _ h).trans (sv _ h)
    let z := calculate P X Y (dropTape τ (u+p)) r padWrite
    have ez : Exec P X Y (dropTape τ (u+p)) (straight padWrite) r 2 z :=
      straight_exec P X Y padWrite _ _
    have sz : Stable w z 19 := by
      intro l hl
      simp only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠4 by omega,
        rwreg l hl]
    have r23 := (rwreg 23 (by decide)).trans ((sw _ (by decide)).trans rb)
    have r20 : r.reg 20=j := (rwreg _ (by decide)).trans (cur.trans (zero_add _))
    have writes (l : ℕ) : z.mem l =
        if l=b+j then ((source K x i : ZMod (radix P n))).val else w.mem l := by
      simp (config := {decide := true}) only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,r20,r23,r2,Nat.mod_eq_of_lt (show b+j<radix P n by omega),mr,mv]
    refine ⟨u+p+2,z,.seq (.seq ev er) ez,Nat.zero_le _,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      exact (show (z.write (radix P n) 20 (0+j+1)).reg l=z.reg l from if_neg (by omega)).trans
        ((sz _ (by omega)).trans (sw _ hl))
    · intro l hl
      change z.mem l = _
      rw [writes,if_neg (by omega),mw _ hl]
    · intro k h
      change z.mem (b+address k) = _
      rw [writes]
      split
      next e => rw [addr_inj (show address i=address k by omega)]
      next e => exact atw _ (by omega)
  obtain ⟨t,z,ez,_,bound,_,_,_,sz,mz,atz⟩ := exec_range_bounds
    (base:=0) (m:=(2*K)^d) (cur:=20) (last:=21) (one:=1)
    P X Y (dropTape tape 2) y padStep I (fun _ => 0) (fun _ => 30*(d+1)+6)
    (by decide) (by decide) (by omega) (by omega) y20 y21
    ((sy _ (by decide)).trans base.2.1) start step
  refine ⟨2+t,?_,z,.seq ey ez,fun l h => sz l (by omega),mz,fun i => atz i (address_lt i)⟩
  rw [rangeCost_const] at bound
  have le := Nat.mul_le_mul_right ((2*K)^d)
    (show 30*(d+1)+6+3+4≤60*(d+1) by omega)
  rw [Nat.add_mul] at le
  omega

end XYSort.RAM.FM
end

-- Solutions.FastBuckets
section
namespace XYSort.Fast
open Finset
def bucket (K d x y i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then coeff K x y j else 0

theorem bucket_sum {K d x y : ℕ} (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ r ∈ range (2*K^d), bucket K d x y ((2*K)^d) r * 2^r = x*y := by
  have hp : x*y < 2^(2*K^d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  conv_rhs => rw [← coeff_sum K d x y hx hy]
  simp only [bucket,sum_mul,address_lt,true_and,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    by_cases e : coeff K x y j = 0
    · rw [e,zero_mul]
    · have hb : coeff K x y j * 2^exponent K j ≤ x*y := by
        rw [← coeff_sum K d x y hx hy]
        exact single_le_sum (f := fun j : Vec (2*K) d => coeff K x y j * 2^exponent K j)
          (fun _ _ => Nat.zero_le _) (mem_univ _)
      have hm : 2^(2*K^d) ≤ 2^exponent K j :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      have hh : 2^exponent K j ≤ coeff K x y j * 2^exponent K j :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

def tailValue (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ k ∈ range (m-i), f (i+k) * 2^k

theorem tailValue_succ (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    tailValue f m i = f i + tailValue f m (i+1) * 2 := by
  unfold tailValue
  rw [show m-i=m-(i+1)+1 by omega,sum_range_succ',add_comm,sum_mul]
  simp only [add_zero,pow_zero,mul_one,pow_succ,← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem tailValue_step {f : ℕ → ℕ} {m i c v : ℕ} (hi : i<m)
    (h : v / 2^i = c + tailValue f m i) :
    (c + f i) % 2 = v / 2^i % 2 ∧ v / 2^(i+1) = (c + f i) / 2 + tailValue f m (i+1) := by
  rw [tailValue_succ f hi,← add_assoc] at h
  rw [pow_succ,← Nat.div_div_eq_div_mul,h]
  omega

end XYSort.Fast
end

-- Solutions.FastCarry
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count Finset
theorem empty_correct {n b m : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (fit : b+m < radix P n) :
    ∃ z, Exec P X Y tape emptyOut s (5*m+3) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+m ≤ j → mem j = s.mem j) ∧
    (∀ j, i ≤ j → j < m → mem (b+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  let ps : List Prim := [.bin 3 .add 23 2,.store 3 9]
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight ps) v 2 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let z := calculate P X Y u v ps
    have write (j : ℕ) : z.mem j = if j = b+i then 0 else v.mem j := by
      simp (config := {decide := true}) only [z,ps,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 23 (by decide)).trans rb,(keep 9 (by decide)).trans base.2.2,
        vi,Nat.mod_eq_of_lt (show b+i < radix P n by omega)]
    refine ⟨z,straight_exec P X Y ps u v,vi,?_,?_,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro j hj h
      rw [write]
      split
      · rfl
      · exact inv.2 j (by omega) h
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 29 m
    (straight ps) 2 I base.2.1 base.2.2 rm (by omega) init step
  exact ⟨z,run,keep,frame,fun i hi => arr i (Nat.zero_le _) hi⟩

theorem carry_correct {n b m v L : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (f : ℕ → ℕ) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (pos : 0 < m) (fit : b+m < radix P n)
    (space : 2*L+2 < radix P n) (bound : ∀ i, f i ≤ L)
    (total : ∑ i ∈ range m, f i * 2^i = v) (tab : ∀ i < m, s.mem (b+i) = f i) :
    ∃ z, Exec P X Y tape carry s (5+(8*m+2)) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = v/2^i%2 := by
  let a := calculate P X Y tape s startCarry
  have first : Exec P X Y tape (straight startCarry) s 5 a := straight_exec P X Y _ _ _
  have stable : Stable s a 21 := by
    intro j hj
    simp only [a,startCarry,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 7 by omega,if_false]
  have dec : (b+m+radix P n-1) % radix P n = b+m-1 := by
    rw [show b+m+radix P n-1 = radix P n+(b+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 < radix P n := by omega
  have aa : a.reg 2=b ∧ a.reg 3=b+m-1 ∧ a.reg 4=0 ∧ a.reg 7=2 := by
    simp (config := {decide := true}) only [a,startCarry,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rb,rm,add_zero,Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt fit,dec,show 1+1=2 by rfl,Nat.mod_eq_of_lt h2,Nat.zero_mod,and_self]
  let I (i : ℕ) (p : Data) := Stable s p 21 ∧ Frame s p b i ∧ p.reg 7=2 ∧
    p.reg 4 ≤ L ∧ v/2^i=p.reg 4 + tailValue f m i ∧
    ∀ j < i, p.mem (b+j) = v/2^j%2
  have init : I 0 a := by
    refine ⟨stable,fun _ _ => rfl,aa.2.2.2,by rw [aa.2.2.1]; omega,?_,fun _ h => by omega⟩
    simp [tailValue,aa.2.2.1,total]
  have next (i : ℕ) (hi : i<m) (p : Data) (w : ℕ → Fin (radix P n))
      (p2 : p.reg 2=b+i) (p3 : p.reg 3=b+m-1) (p1 : p.reg 1=1) (inv : I i p) :
      ∃ z, Exec P X Y w (straight carryOne) p 5 z ∧ z.reg 2=b+i ∧ z.reg 3=b+m-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 2 (b+i+1)) := by
    obtain ⟨keep,frame,p7,p4,eq,bits⟩ := inv
    have read : p.mem (b+i) = f i := (frame _ (Or.inr le_rfl)).trans (tab i hi)
    have fi := bound i
    have hval : f i < radix P n := by omega
    have hsum : p.reg 4 + f i < radix P n := by omega
    have hdiv : (p.reg 4 + f i) / 2 < radix P n := by omega
    have hmod : v/2^i % 2 < radix P n := by omega
    obtain ⟨bit,cont⟩ := tailValue_step hi eq
    let z := calculate P X Y w p carryOne
    have update : z.reg 4 = (p.reg 4 + f i)/2 ∧
        ∀ j, z.mem j = if j = b+i then v/2^i%2 else p.mem j := by
      simp (config := {decide := true}) only [z,carryOne,calculate,Prim.eval,Data.write,Op.eval,
        Data.store,if_false,if_true,p2,p7,read,Nat.mod_eq_of_lt hval,Nat.mod_eq_of_lt hsum,
        Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hmod,bit,forall_const, and_self]
    refine ⟨z,straight_exec P X Y carryOne w p,p2,p3,p1,?_,?_,p7,?_,?_,?_⟩
    · intro j hj
      simp only [z,carryOne,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      change z.mem j = s.mem j
      rw [update.2,if_neg (by omega),frame _ (by omega)]
    · change z.reg 4 ≤ L
      rw [update.1]; omega
    · change _ = z.reg 4 + _
      rw [update.1,cont]
    · intro j hj
      change z.mem (b+j) = _
      rw [update.2]
      split
      · rw [show j=i by omega]
      · exact bits j (by omega)
  obtain ⟨z,run,_,_,_,keep,frame,_,_,_,arr⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight carryOne) I 5 (cur := 2) (last := 3)
      (one := 1) (base := b) (m := m) (by decide) (by decide) (by omega) fit
      aa.1 aa.2.1 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem put_correct {src : ℕ} (M : Mat R ℤ)
    (base : Base n s) (ra : s.reg src=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+2, ∃ z, Exec P X Y tape (put src M) s t z ∧ Stable s z 29 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  let p := s.write (radix P n) 22 (s.reg src+s.reg 9)
  have ex : Exec P X Y tape (.bin 22 .add src 9) s 1 p := .prim _
  have k : Stable s p 29 := fun i hi => if_neg (by omega)
  have reg : p.reg 22=a := by
    change (s.reg src+s.reg 9)%radix P n=_
    rw [ra,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ht,z,run,keep,fr,out⟩ := install_correct P X Y (dropTape tape 1) p M
    (base_keep base k) reg ha
  exact ⟨1+t,by omega,z,.seq ex run,fun i hi => (keep i (by omega)).trans (k i hi),fr,out⟩

end XYSort.RAM.FM
end

-- Solutions.FastFormula
section
namespace XYSort.Fast
open Finset
namespace Scheme
variable (S : Scheme) {d : ℕ}
def slot (p : Fin S.n × Fin S.n) := Fin.castLE S.width (finProdFinEquiv p)

def cell (i j : Vec S.n d) : Vec S.R d := fun l => S.slot (i l,j l)

theorem cell_inj {i j p q : Vec S.n d} (h : S.cell i j = S.cell p q) : i=p ∧ j=q := by
  have hh (l : Fin d) : (i l,j l)=(p l,q l) :=
    finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val S.R) (congrFun h l)))
  exact ⟨funext fun l => congrArg Prod.fst (hh l),funext fun l => congrArg Prod.snd (hh l)⟩

theorem point_inactive {α : Type} [CommRing α] (x y : Vec S.R d → α)
    {a : Vec S.R d} (ha : ¬∃ i j, S.cell i j=a) :
    op (fun i j => (S.U i j : α)) (fun i j => (S.V i j : α))
      (fun i j => (S.W i j : α)) x y a = 0 := by
  have missing : ∃ l, ¬∃ p, S.slot p=a l := by
    by_contra! h
    choose p hp using h
    exact ha ⟨fun l => (p l).1, fun l => (p l).2, funext hp⟩
  obtain ⟨l,hl⟩ := missing
  rw [op,tensor_apply]
  apply sum_eq_zero
  intro t _
  rw [prod_eq_zero (mem_univ l) (by rw [S.inactive _ hl, Int.cast_zero]), zero_mul]

theorem point (x y : Vec S.R d → ℤ) (i j : Vec S.n d) :
    op S.U S.V S.W x y (S.cell i j) =
      (S.D:ℤ)^d * ∑ k, x (S.cell i k) * y (S.cell k j) := by
  have delta (a b : Vec S.R d) :
      ∏ l, ∑ t, S.W (S.cell i j l) t * S.U t (a l) * S.V t (b l) =
      ∑ k : Vec S.n d, if a=S.cell i k ∧ b=S.cell k j then (S.D:ℤ)^d else 0 := by
    simp_rw [cell,slot,S.law]
    rw [Fintype.prod_sum (κ:=fun _ : Fin d => Fin S.n)]
    apply sum_congr rfl
    intro k _
    simp only [prod_ite_zero,mem_univ,forall_const,forall_and,← funext_iff,
      prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [op_expand]
  simp_rw [delta,sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  simp [ite_mul,mul_sum,ite_and]

end Scheme
end XYSort.Fast
end

-- Solutions.FastMixed
section
namespace XYSort.Fast.Scheme
open Finset
variable (S : Scheme) (K : ℕ) {d e : ℕ}
def digitInput (m x : ℕ) : Vec (2*K) e → ZMod m :=
  fun a => (source K x a : ZMod m)

def evaluate (m x : ℕ) : Vec (2*K) e → ZMod m :=
  tensor (fun i t => (forward K i t : ZMod m)) (digitInput K m x)

def evaluateMat (m : ℕ) (X Y : Vec S.R d → ℕ)
    (t : Vec (2*K) e) : Vec S.R d → ZMod m :=
  op (fun i j => (S.U i j : ZMod m)) (fun i j => (S.V i j : ZMod m))
    (fun i j => (S.W i j : ZMod m)) (fun a => evaluate K m (X a) t)
      (fun a => evaluate K m (Y a) t)

noncomputable def recover (m : ℕ) (X Y : Vec S.R d → ℕ) (a : Vec S.R d) : Vec (2*K) e → ZMod m :=
  tensor (fun i t => (back K i t : ZMod m)) (fun t => S.evaluateMat K m X Y t a)

def sumCoeff (X Y : Vec S.R d → ℕ) (i j : Vec S.n d) (t : Vec (2*K) e) :=
  ∑ k, coeff K (X (S.cell i k)) (Y (S.cell k j)) t

def dot (X Y : Vec S.R d → ℕ) (i j : Vec S.n d) :=
  ∑ k, X (S.cell i k) * Y (S.cell k j)

theorem sumCoeff_bound (X Y : Vec S.R d → ℕ) (i j : Vec S.n d) (t : Vec (2*K) e) :
    S.sumCoeff K X Y i j t ≤ S.n^d * ((2*K)^e)^2 := by
  unfold sumCoeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec S.n d => ((2*K)^e)^2)
    (fun k _ => coeff_bound _ _ _ _)).trans_eq ?_
  simp [Vec]

theorem evalMat_eq (m : ℕ) (X Y : Vec S.R d → ℕ) (i j : Vec S.n d) (t : Vec (2*K) e) :
    S.evaluateMat K m X Y t (S.cell i j) =
      (S.D:ZMod m)^d * ∑ k, evaluate K m (X (S.cell i k)) t * evaluate K m (Y (S.cell k j)) t := by
  let v (a : ℕ) := tensor (forward K) (fun b => (source K a b : ℤ)) t
  have h := congrArg (Int.castRingHom (ZMod m))
    (S.point (fun a => v (X a)) (fun a => v (Y a)) i j)
  rw [op_map,map_mul,map_pow,map_sum] at h
  simp only [Function.comp_def,v,map_mul,tensor_map] at h
  simp only [Int.coe_castRingHom,Int.cast_natCast] at h
  exact h

theorem recover_eq (m : ℕ) (X Y : Vec S.R d → ℕ) (i j : Vec S.n d) (b : Vec (2*K) e) :
    S.recover K m X Y (S.cell i j) b =
      ((↑(S.D^d*scale K^e*S.sumCoeff K X Y i j b)):ZMod m) := by
  have entry (x y : ℕ) :
      tensor (fun i t => (back K i t : ZMod m))
        (fun t => evaluate K m x t * evaluate K m y t) b =
      (scale K:ZMod m)^e * (coeff K x y b : ZMod m) := by
    have h := congrArg (Int.castRingHom (ZMod m)) (coeff_expand K x y b)
    rw [op_map] at h
    simp only [Int.coe_castRingHom,Function.comp_def,Int.cast_natCast,Int.cast_pow,Int.cast_mul] at h
    exact h
  simp only [recover,tensor_apply,S.evalMat_eq K m X Y,sumCoeff,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc ((S.D:ZMod m)^d),← entry,tensor_apply,mul_sum]
  apply sum_congr rfl
  intro t _
  ring

theorem recover_word {m : ℕ} [NeZero m] (X Y : Vec S.R d → ℕ) (i j : Vec S.n d)
    (b : Vec (2*K) e) (room : S.D^d * scale K^e * (S.n^d * ((2*K)^e)^2) < m) :
    (S.recover K m X Y (S.cell i j) b).val / (S.D^d*scale K^e) =
      S.sumCoeff K X Y i j b := by
  have lim := (Nat.mul_le_mul_left _ (S.sumCoeff_bound K X Y i j b)).trans_lt room
  rw [S.recover_eq,ZMod.val_natCast_of_lt lim]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos S.hd) (Nat.pow_pos (scale_pos K)))

theorem recover_inactive (m : ℕ) (X Y : Vec S.R d → ℕ)
    {a : Vec S.R d} (ha : ¬∃ i j, S.cell i j=a) (b : Vec (2*K) e) :
    S.recover K m X Y a b = 0 := by
  simp only [recover,tensor_apply,evaluateMat,S.point_inactive _ _ ha,mul_zero,sum_const_zero]

end XYSort.Fast.Scheme
end

-- Solutions.FastAccumulate
section
namespace XYSort.Fast
open Finset
def collectCoeff {K d : ℕ} (f : Vec (2*K) d → ℕ) (i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then f j else 0

theorem collect_zero {K d : ℕ} (f : Vec (2*K) d → ℕ) (r : ℕ) :
    collectCoeff f 0 r=0 := by simp [collectCoeff]

theorem collect_le {K d M : ℕ} (f : Vec (2*K) d → ℕ) (hf : ∀ j, f j ≤ M)
    (i r : ℕ) : collectCoeff f i r ≤ (2*K)^d*M := by
  refine (sum_le_sum (s:=univ) (g:=fun _ : Vec (2*K) d => M) (fun j _ => ?_)).trans_eq ?_
  · split
    · exact hf _
    · exact Nat.zero_le _
  · simp [Vec]

theorem collect_succ {K d : ℕ} (f : Vec (2*K) d → ℕ) (r : ℕ) (j : Vec (2*K) d) :
    collectCoeff f (address j+1) r = collectCoeff f (address j) r +
      (if exponent K j = r then f j else 0) := by
  let w (l : Vec (2*K) d) := if l = j then
      (if exponent K j = r then f j else 0) else 0
  have hw : ∑ l, w l = (if exponent K j = r then f j else 0) := by simp [w]
  unfold collectCoeff
  conv_rhs => rw [← hw,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l=j
  · simp [w,he]
  · have hn : address l ≠ address j := fun h => he (RAM.FM.addr_inj h)
    simp only [w,if_neg he,add_zero,show address l < address j+1 ↔ address l < address j by omega]

def collectVal {K d : ℕ} (f : Vec (2*K) d → ℕ) :=
  ∑ r ∈ range (2*K^d), collectCoeff f ((2*K)^d) r * 2^r

theorem Scheme.collect_sum (S : Scheme) (K : ℕ) {d e : ℕ} {X Y : Vec S.R d → ℕ}
    (i j : Vec S.n d) (hx : ∀ a, X a < 2^(K^e)) (hy : ∀ a, Y a < 2^(K^e)) :
    collectVal (S.sumCoeff K (e:=e) X Y i j) = S.dot X Y i j := by
  have terms (r : ℕ) : collectCoeff (S.sumCoeff K (e:=e) X Y i j) ((2*K)^e) r =
      ∑ k, bucket K e (X (S.cell i k)) (Y (S.cell k j)) ((2*K)^e) r := by
    simp only [collectCoeff,sumCoeff,bucket]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun k l => if address l < (2*K)^e ∧ exponent K l = r
      then coeff K (X (S.cell i k)) (Y (S.cell k j)) l else 0)]
    apply sum_congr rfl
    intro l _
    split <;> simp_all only [sum_const_zero]
  simp only [collectVal,terms,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => bucket_sum (hx _) (hy _)

end XYSort.Fast
end

-- Solutions.FastGather
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
private theorem scatterOne_ok {n K d a b D M : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : Vec (2*K) d)
    (f : Vec (2*K) d → ℕ) (hf : ∀ j, f j ≤ M) (fitWord : 2*((2*K)^d*M)+2 < radix P n)
    (space : 4*((2*K)^d)^3+2 < radix P n)
    (re : s.reg 2 = exponent K j) (ri : s.reg 20 = address j)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b)
    (r28 : s.reg 28 = D) (r29 : s.reg 29 = 2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (val : s.mem (a+address j) < radix P n)
    (read : s.mem (a+address j) / D = f j)
    (tab : ∀ r < 2*K^d, s.mem (b+r) = collectCoeff f (address j) r) :
    ∃ u ≤ 9, ∃ z, Exec P X Y tape scatterOne s u z ∧ Stable s z 19 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = collectCoeff f (address j+1) r := by
  by_cases hl : 2*K^d ≤ exponent K j
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro r hr
    rw [collect_succ,if_neg (by omega),add_zero,tab r hr]
  · let z := calculate P X Y (dropTape tape 1) s addHere
    have fit : a+address j < radix P n := by have := address_lt j; omega
    have fit' : b+exponent K j < radix P n := by omega
    have ht := tab (exponent K j) (by omega)
    have hlim := collect_le f hf (address j+1) (exponent K j)
    rw [collect_succ,if_pos rfl] at hlim
    have hprev : s.mem (b+exponent K j) < radix P n := by omega
    have hc : f j < radix P n := by omega
    have hs : s.mem (b+exponent K j) + f j < radix P n := by omega
    have update (i : ℕ) : z.mem i = if i=b+exponent K j then
        s.mem (b+exponent K j) + f j else s.mem i := by
      simp (config := {decide := true}) only [z,addHere,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,ra,rb,re,ri,r28,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,
        read,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit',Nat.mod_eq_of_lt hprev,Nat.mod_eq_of_lt hs]
    refine ⟨9,le_rfl,z,.ifFalse (by omega) (straight_exec P X Y addHere (dropTape tape 1) s),?_,?_,?_⟩
    · intro k hk
      simp only [z,addHere,calculate,Prim.eval,Data.store,Data.write,show k ≠ 3 by omega,
        show k ≠ 4 by omega,show k ≠ 5 by omega,if_false]
    · intro i hi
      rw [update,if_neg (by omega)]
    · intro r hr
      rw [update,collect_succ]
      by_cases e : exponent K j = r
      · subst r
        rw [if_pos rfl,if_pos rfl,ht]
      · rw [if_neg e,if_neg (by omega),add_zero,tab r hr]

theorem scatter_correct {n K d a b D M : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (f : Vec (2*K) d → ℕ) (hf : ∀ j, f j ≤ M) (fitWord : 2*((2*K)^d*M)+2 < radix P n)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=D) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / D = f j)
    (empty : ∀ r < 2*K^d, s.mem (b+r) = 0) :
    ∃ t ≤ (30*(d+1)+12)*(2*K)^d + 4, ∃ z, Exec P X Y tape scatter s t z ∧
      Stable s z 21 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = collectCoeff f ((2*K)^d) r := by
  let p := calculate P X Y tape s initScatter
  have first : Exec P X Y tape (straight initScatter) s 2 p := straight_exec P X Y _ _ _
  have stable : Stable s p 21 := by
    intro j hj
    simp only [p,initScatter,calculate,Prim.eval,Data.write,show j ≠ 20 by omega,
      show j ≠ 21 by omega,if_false]
  have hpos : 0 < (2*K)^d := Nat.pow_pos (by omega)
  have dec : ((2*K)^d+radix P n-1) % radix P n = (2*K)^d-1 := by
    rw [show (2*K)^d+radix P n-1 = radix P n+((2*K)^d-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have pp : p.reg 20=0 ∧ p.reg 21=(2*K)^d-1 := by
    simp (config := {decide := true}) only [p,initScatter,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rl,add_zero,dec,Nat.zero_mod,and_self]
  let I (i : ℕ) (q : Data) := Stable s q 21 ∧ Frame s q b (2*K^d) ∧
    ∀ r < 2*K^d, q.mem (b+r) = collectCoeff f i r
  have init : I 0 p := by
    refine ⟨stable,fun _ _ => rfl,?_⟩
    intro r hr
    rw [collect_zero]
    exact empty r hr
  have next (i : ℕ) (hi : i<(2*K)^d) (q : Data) (w : ℕ → Fin (radix P n))
      (q20 : q.reg 20=0+i) (q21 : q.reg 21=0+(2*K)^d-1) (q1 : q.reg 1=1) (inv : I i q) :
      ∃ t z, Exec P X Y w scatterBody q t z ∧ 0 ≤ t ∧ t ≤ 30*(d+1)+9 ∧
        z.reg 20=0+i ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨keep,frame,tab⟩ := inv
    let j : Vec (2*K) d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have aj : address j=i := addr_eq hi
    obtain ⟨t,ht,w',ex,mem,km,re,_⟩ :=
      exponent_correct P X Y w q j hk space (base_keep base keep) (by omega)
        ((keep 25 (by decide)).trans r25) ((keep 26 (by decide)).trans r26)
        ((keep 27 (by decide)).trans r27)
    have ks : Stable s w' 21 := fun k h => (km k (by omega)).trans (keep k h)
    have read : w'.mem (a+address j) = (v j).val := by
      rw [mem]
      exact At.move hv frame sep j
    obtain ⟨u,hu,z,act,zk,zf,zt⟩ := scatterOne_ok P X Y (dropTape w t) w' j
      f hf fitWord space re ((km 20 (by decide)).trans (by omega))
      ((ks 22 (by decide)).trans ra) ((ks 23 (by decide)).trans rb)
      ((ks 28 (by decide)).trans r28) ((ks 29 (by decide)).trans r29)
      ha hb (by rw [read]; exact ZMod.val_lt _) (by rw [read]; exact hc j)
      (by rw [mem,aj]; exact tab)
    have kq : Stable q z 19 := fun k h => (zk k h).trans (km k h)
    refine ⟨_,z,.seq ex act,Nat.zero_le _,by omega,(kq 20 (by decide)).trans q20,
      (kq 21 (by decide)).trans q21,(kq 1 (by decide)).trans q1,?_,?_,?_⟩
    · intro k h
      simp only [Data.write,if_neg (show k ≠ 20 by omega)]
      exact (kq k (by omega)).trans (keep k h)
    · intro k h
      change z.mem k = s.mem k
      rw [zf k h,mem,frame k h]
    · rw [aj] at zt
      exact zt
  obtain ⟨t,z,run,_,bound,_,_,_,keep,frame,arr⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) p scatterBody I (fun _ => 0) (fun _ => 30*(d+1)+9)
      (cur := 20) (last := 21) (one := 1) (base := 0) (m := (2*K)^d)
      (by decide) (by decide) (by omega) (by omega) pp.1 (by rw [zero_add]; exact pp.2)
      ((stable 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (30*(d+1)) 9 3] at bound
  change t ≤ (30*(d+1)+12)*(2*K)^d + 2 at bound
  exact ⟨2+t,by omega,z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastDecode
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
theorem repack_correct {n K d a b D M : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (f : Vec (2*K) d → ℕ) (hf : ∀ j, f j ≤ M) (fitWord : 2*((2*K)^d*M)+2 < radix P n)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=D) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hv : At P n s a v)
    (hc : ∀ j, (v j).val / D = f j) :
    ∃ t ≤ 100*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape repack s t z ∧ Stable s z 21 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = collectVal f/2^i%2 := by
  have hp : 0 < K^d := Nat.pow_pos (by omega)
  obtain ⟨p,first,pk,pf,zeros⟩ := empty_correct P X Y tape s base rb r29 hb
  let w := dropTape tape (5*(2*K^d)+3)
  obtain ⟨u,hu,q,second,qk,qf,buckets⟩ :=
    scatter_correct P X Y w p f hf fitWord hk space (base_keep base pk)
      ((pk 22 (by decide)).trans ra) ((pk 23 (by decide)).trans rb)
      ((pk 24 (by decide)).trans rl) ((pk 25 (by decide)).trans r25)
      ((pk 26 (by decide)).trans r26) ((pk 27 (by decide)).trans r27)
      ((pk 28 (by decide)).trans r28) ((pk 29 (by decide)).trans r29)
      ha hb sep (hv.move pf sep) hc zeros
  have ks : Stable s q 21 := fun i h => (qk i h).trans (pk i h)
  obtain ⟨z,last,zk,zf,bits⟩ :=
    carry_correct P X Y (dropTape w u) q (collectCoeff f ((2*K)^d)) (base_keep base ks)
      ((ks 23 (by decide)).trans rb) ((ks 29 (by decide)).trans r29) (by omega) hb
      (L := (2*K)^d*M) fitWord (collect_le f hf _) (show _ = collectVal f from rfl) buckets
  refine ⟨_,?_,z,.seq first (.seq second last),fun i h => (zk i h).trans (ks i h),
    fun i h => (zf i h).trans ((qf i h).trans (pf i h)),bits⟩
  have h1 := Nat.pow_le_pow_left (show K≤2*K by omega) d
  have h2 : (2*K)^d ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul, Nat.mul_assoc 30] at hu
  rw [Nat.mul_assoc 100]
  omega

end XYSort.RAM.FM.Multi
end

-- Solutions.FastScan
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def Region (a l k : ℕ) := a≤k ∧ k<a+l

theorem scan_correct {n R d r : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (cmd : Cmd) (cost : ℕ)
    (scratch : ℕ → Prop) (range : Vec R d → ℕ → Prop) (value : Vec R d → ℕ → ℕ → Prop)
    (base : Base n s) (rl : s.reg r=R^d) (pos : 0<R^d) (fit : R^d < radix P n)
    (apart : ∀ i j, range i j → ¬ scratch j)
    (inj : ∀ i k j, range i j → range k j → i=k)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 48=address i → Stable s v 49 →
      (∀ j, ¬ scratch j → (∀ k, k≠i → ¬ range k j) → v.mem j=s.mem j) →
      ∃ t ≤ cost, ∃ z, Exec P X Y w cmd v t z ∧ Stable v z 47 ∧
        (∀ j, ¬ scratch j → ¬ range i j → z.mem j=v.mem j) ∧
        (∀ j, range i j → value i j (z.mem j))) :
    ∃ t ≤ (cost+3)*R^d+4, ∃ z, Exec P X Y tape (scan r cmd) s t z ∧
      Stable s z 49 ∧ (∀ j, ¬ scratch j → (∀ i, ¬ range i j) → z.mem j=s.mem j) ∧
      ∀ i j, range i j → value i j (z.mem j) := by
  let p := calculate P X Y tape s (startScan r)
  have pk : Stable s p 49 := by
    intro i hi
    simp only [p,calculate,startScan,Prim.eval,Data.write,
      show i ≠ 48 by omega,show i ≠ 49 by omega,if_false]
  have stop : p.reg 49=0+R^d-1 := by
    change (s.reg r + radix P n - s.reg 1)%radix P n=_
    rw [rl,base.2.1,show R^d+radix P n-1=R^d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  let I (u : ℕ) (v : Data) :=
    Stable s v 49 ∧
    (∀ j, ¬ scratch j → (∀ k, address k<u → ¬ range k j) → v.mem j=s.mem j) ∧
    (∀ k, address k<u → ∀ j, range k j → value k j (v.mem j))
  have init : I 0 p := ⟨pk,fun _ _ _ => rfl,fun _ h => False.elim (by omega)⟩
  have step (u : ℕ) (hu : u<R^d) (v : Data) (w : ℕ → Fin (radix P n))
      (vi : v.reg 48=0+u) (stop : v.reg 49=0+R^d-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ t z, Exec P X Y w cmd v t z ∧ 0≤t ∧ t≤cost ∧ z.reg 48=0+u ∧
        z.reg 49=0+R^d-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 48 (0+u+1)) := by
    let i : Vec R d := finFunctionFinEquiv.symm ⟨u,hu⟩
    have ai : address i=u := addr_eq hu
    obtain ⟨k,fr,arr⟩ := inv
    obtain ⟨t,ht,z,run,keep,f,out⟩ := compute i v w (by omega) k
      (fun j hj hk => fr j hj fun q hq => hk q (fun e => by subst q; omega))
    refine ⟨t,z,run,Nat.zero_le _,ht,(keep 48 (by decide)).trans vi,
      (keep 49 (by decide)).trans stop,(keep 1 (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      exact (show (z.write _ 48 _).reg j=z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (k j hj))
    · intro j hj hk
      exact (f j hj (hk i (by omega))).trans (fr j hj fun q hq => hk q (by omega))
    · intro q hq j h
      by_cases e : q=i
      · subst q; exact out j h
      · have h' : address q ≠ address i := fun eq => e (addr_inj eq)
        change value q j (z.mem j)
        rw [f j (apart q j h) (fun hi => e (inj q i j h hi))]
        exact arr q (by omega) j h
  obtain ⟨t,z,run,_,bound,_,_,_,keep,fr,out⟩ := exec_range_bounds
    (cur:=48) (last:=49) (one:=1) (base:=0) (m:=R^d) P X Y (dropTape tape 2) p cmd I
    (fun _ => 0) (fun _ => cost) (by decide) (by decide) (by omega) (by omega)
    (by change 0%radix P n=0; simp) stop base.2.1 init step
  rw [rangeCost_const] at bound
  exact ⟨2+t,by omega,z,.seq (straight_exec P X Y (startScan r) tape s) run,keep,
    fun j hj hk => fr j hj fun i _ => hk i,fun i => out i (address_lt i)⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastStride
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS Count
theorem stride_correct {n R d a b e f : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (re : s.reg 25=e) (rf : s.reg 26=f)
    (space : R^d < radix P n) (pos : 0<f)
    (ha : ∀ i<R^d, a+i*e<radix P n) (hb : ∀ i<R^d, b+i*f<radix P n)
    (sep : ∀ i<R^d, ∀ j<R^d, a+i*e≠b+j*f)
    (hx : ∀ i, s.mem (a+address i*e)=(x i).val) :
    ∃ z, Exec P X Y tape stride s (9*R^d+3) z ∧ Stable s z 21 ∧
      (∀ j, (∀ i<R^d, j≠b+i*f) → z.mem j=s.mem j) ∧
      ∀ i, z.mem (b+address i*f)=(x i).val := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, (∀ k<R^d, i≤k → j≠b+k*f) → mem j=s.mem j) ∧
    (∀ l, i≤address l → mem (b+address l*f)=(x l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i<R^d) (v : Data) (w : ℕ → Fin (radix P n))
      (vi : v.reg 2=i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y w (straight stepCopy) v 6 z ∧ z.reg 2=i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i*e) (fun j h _ => sep i hi j h)).trans
      (by simpa only [al] using hx l : s.mem (a+i*e)=(x l).val)
    let z := calculate P X Y w v stepCopy
    have sa := ha i hi
    have sb := hb i hi
    have write (j : ℕ) : z.mem j = if j=b+i*f then (x l).val else v.mem j := by
      simp (config := {decide:=true}) only [z,stepCopy,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        (keep 25 (by decide)).trans re,(keep 26 (by decide)).trans rf,vi,
        Nat.mod_eq_of_lt (show i*e<radix P n by omega),Nat.mod_eq_of_lt sa,
        Nat.mod_eq_of_lt (show i*f<radix P n by omega),Nat.mod_eq_of_lt sb,
        vx,Nat.mod_eq_of_lt (x l).val_lt]
    refine ⟨z,straight_exec P X Y stepCopy w v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,stepCopy,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,if_false]
    · intro j hj
      rw [write,if_neg (hj i hi le_rfl)]
      exact inv.1 j fun k hk h => hj k hk (by omega)
    · intro m hm
      rw [write]
      split
      · rename_i h
        have h' := Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel h)
        rw [show m = l from addr_inj (by omega)]
      · rename_i h
        exact inv.2 m (by have n : address m ≠ i := fun e => h (by rw [e]); omega)
  obtain ⟨z,run,keep,fr,out⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight stepCopy) 6 I base.2.1 base.2.2 rl space init step
  exact ⟨z,run,keep,fun j hj => fr j fun k hk _ => hj k hk, fun i => out i (Nat.zero_le _)⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastLayout
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
namespace Layout
variable (C : Layout)
abbrev R := C.S.R

abbrev H := 2*C.K

abbrev A := C.R^C.d

abbrev B := C.H^C.e

abbrev bits := C.K^C.e

abbrev D := C.S.D^C.d * scale C.K ^ C.e

abbrev M := C.S.n^C.d * C.B^2

abbrev Slot := Vec C.R C.d

abbrev Digit := Vec C.H C.e

abbrev row (i : C.Slot) (side : Bool) := C.p+(if side then C.A else 0)+address i

abbrev ptr (j : C.Digit) := C.p+address j*(3*C.A)

abbrev input (side : Bool) := if side then C.b else C.a

structure Valid (N : ℕ) : Prop where
  hk : 2 ≤ C.K
  hd : 0 < C.d
  he : 0 < C.e
  space : 4*C.B^3+2<N
  room : C.D*C.M<N
  carry : 2*(C.B*C.M)+2<N
  ab : C.a+C.A*C.bits ≤ C.U
  bb : C.b+C.A*C.bits ≤ C.U
  ob : C.o+C.A*(2*C.bits) ≤ C.U
  u1 : C.U+C.R*C.R ≤ C.V
  u2 : C.V+C.R*C.R ≤ C.W
  u3 : C.W+C.R*C.R ≤ C.F
  u4 : C.F+C.H*C.H ≤ C.G
  u5 : C.G+C.H*C.H ≤ C.u
  s1 : C.u+C.B ≤ C.v
  s2 : C.v+C.B ≤ C.p
  limit : C.p+C.B*(3*C.A) < N

structure Ready (s : Data) : Prop where
  r50 : s.reg 50=C.A
  r51 : s.reg 51=C.B
  r52 : s.reg 52=C.d
  r53 : s.reg 53=C.e
  r54 : s.reg 54=C.R
  r55 : s.reg 55=C.H
  r56 : s.reg 56=C.K
  r57 : s.reg 57=C.bits
  r58 : s.reg 58=2*C.bits
  r59 : s.reg 59=C.D
  r60 : s.reg 60=C.U
  r61 : s.reg 61=C.V
  r62 : s.reg 62=C.W
  r63 : s.reg 63=C.F
  r64 : s.reg 64=C.G
  r65 : s.reg 65=C.a
  r66 : s.reg 66=C.b
  r67 : s.reg 67=C.o
  r68 : s.reg 68=C.p
  r69 : s.reg 69=C.u
  r70 : s.reg 70=C.v
  r71 : s.reg 71=3*C.A

structure Tables (P : Program) (n : ℕ) (s : Data) : Prop where
  tU : Table P n s C.U (fun i j => (C.S.U i j : ZMod (radix P n)))
  tV : Table P n s C.V (fun i j => (C.S.V i j : ZMod (radix P n)))
  tW : Table P n s C.W (fun i j => (C.S.W i j : ZMod (radix P n)))
  tF : Table P n s C.F (fun i j => (forward C.K i j : ZMod (radix P n)))
  tG : Table P n s C.G (fun i j => (back C.K i j : ZMod (radix P n)))

def Bits (s : Data) (side : Bool) (x : C.Slot → ℕ) :=
  ∀ i, ∀ l<C.bits, s.mem (C.input side + address i*C.bits+l)=x i/2^l%2

def AtBand (N : ℕ) [NeZero N] (s : Data) (side : Bool)
    (z : C.Slot → C.Digit → ZMod N) :=
  ∀ i j, s.mem (C.row i side + address j*(3*C.A)) = (z i j).val

theorem hr : 2 ≤ C.R :=
  C.S.hn.trans ((Nat.le_mul_of_pos_left _ (by have := C.S.hn; omega)).trans C.S.width)

theorem posA : 0<C.A := Nat.pow_pos (by have := C.hr; omega)

theorem posB {N : ℕ} (h : C.Valid N) : 0<C.B := Nat.pow_pos (by have := h.hk; unfold H; omega)

theorem ptr_bound (j : C.Digit) : C.ptr j + 3*C.A ≤ C.p+C.B*(3*C.A) := by
  have le := Nat.mul_le_mul_right (3*C.A) (show address j+1≤C.B from address_lt j)
  rw [Nat.succ_mul] at le
  unfold ptr
  omega

theorem row_bound (i : C.Slot) (side : Bool) (j : C.Digit) :
    Region (C.ptr j) (3*C.A) (C.row i side + address j*(3*C.A)) := by
  have h : address i<C.A := address_lt i
  unfold Region row ptr
  split <;> omega

theorem ptr_unique {i j : C.Digit} {k : ℕ}
    (hi : Region (C.ptr i) (3*C.A) k) (hj : Region (C.ptr j) (3*C.A) k) : i=j := by
  have h (p q : C.Digit) (lt : address p < address q) : C.ptr p+3*C.A ≤ C.ptr q := by
    have le := Nat.mul_le_mul_right (3*C.A) lt
    rw [Nat.succ_mul] at le
    unfold ptr
    omega
  unfold Region at hi hj
  rcases lt_trichotomy (address i) (address j) with lt|eq|lt
  · have := h i j lt; omega
  · exact addr_inj eq
  · have := h j i lt; omega

theorem row_unique {i i' : C.Slot} {side side' : Bool} {j j' : C.Digit}
    (eq : C.row i side+address j*(3*C.A)=C.row i' side'+address j'*(3*C.A)) :
    i=i' ∧ side=side' ∧ j=j' := by
  have b := C.row_bound i side j
  rw [eq] at b
  have h := C.ptr_unique b (C.row_bound i' side' j')
  subst j'
  have hi : address i<C.A := address_lt i
  have hi' : address i'<C.A := address_lt i'
  unfold row at eq
  have he : side=side' := by cases side <;> cases side' <;> simp at eq ⊢ <;> omega
  subst side'
  exact ⟨addr_inj (by omega),rfl,rfl⟩

variable {C} {n N : ℕ} {P : Program} {s z : Data}
theorem Ready.keep {m : ℕ} (r : C.Ready s) (stay : Stable s z m) (hm : m≤49) : C.Ready z := by
  cases r
  constructor <;> rw [stay _ (by omega)] <;> assumption

theorem Tables.keep (h : C.Valid (radix P n)) (t : C.Tables P n s)
    (mem : ∀ k, C.U≤k → k<C.u → z.mem k=s.mem k) : C.Tables P n z := by
  have table {R a : ℕ} {M : Mat R (ZMod (radix P n))} (old : Table P n s a M)
      (lo : C.U≤a) (hi : a+R*R≤C.u) : Table P n z a M := by
    intro i j
    have lt := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
    rw [Nat.succ_mul] at lt
    have := j.isLt
    rw [mem _ (by omega) (by omega),old]
  cases h
  exact ⟨table (R:=C.R) t.tU (by omega) (by omega),table (R:=C.R) t.tV (by omega) (by omega),
    table (R:=C.R) t.tW (by omega) (by omega),table (R:=C.H) t.tF (by omega) (by omega),
    table (R:=C.H) t.tG (by omega) (by omega)⟩

end Layout
end XYSort.RAM.FM.Multi
end

-- Solutions.FastBitTensor
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem bitTensor_correct {src m : ℕ} {M : Mat C.H (ZMod (radix P n))}
    (x : C.Digit → ZMod (radix P n)) (h : C.Valid (radix P n))
    (base : Base n s) (r : C.Ready s) (hs : 49<src) (rm : s.reg src=m)
    (lo : m+C.H*C.H≤C.u) (t : Table P n s m M) (hx : At P n s C.u x) :
    ∃ z, Exec P X Y tape (bitTensor src) s (6+tensorCost C.H C.e) z ∧
      Stable s z 47 ∧ (∀ j, j<C.u ∨ C.p≤j → z.mem j=s.mem j) ∧
      At P n z C.u (tensor M x) := by
  let p := calculate P X Y tape s (bitArgs src)
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,bitArgs,calculate,Prim.eval,Data.write,show k≠22 by omega,
      show k≠23 by omega,show k≠24 by omega,show k≠25 by omega,show k≠26 by omega,
      show k≠29 by omega,if_false]
  have le : C.H≤C.B := Nat.le_self_pow h.he.ne' _
  have hr : 0<C.H := by have := h.hk; unfold Layout.H; omega
  have fit : C.e<radix P n := Nat.lt_of_succ_lt (axis_room h.hk h.space).2.1
  have hd := h.he
  have eq : C.B=C.H^C.e := rfl
  cases h
  have regs : p.reg 22=C.u ∧ p.reg 23=C.v ∧ p.reg 24=C.B ∧ p.reg 25=C.H ∧
      p.reg 26=m ∧ p.reg 29=C.e := by
    simp (config := {decide:=true}) only [p,bitArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.2.2,r.r69,r.r70,r.r51,r.r55,r.r53,rm,add_zero,
      show src≠22 by omega,show src≠23 by omega,show src≠24 by omega,show src≠25 by omega,
      Nat.mod_eq_of_lt (show C.u<radix P n by omega),Nat.mod_eq_of_lt (show C.v<radix P n by omega),
      Nat.mod_eq_of_lt (show C.B<radix P n by omega),Nat.mod_eq_of_lt (show C.H<radix P n by omega),
      Nat.mod_eq_of_lt (show m<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨ra,rb,rl,rr,rc,rd⟩ := regs
  obtain ⟨z,run,k,f,out⟩ := tensor_correct (R:=C.H) (d:=C.e) P X Y (dropTape tape 6) p
    (base_keep base stay) ra rb rl rr rc rd hr hd fit (by omega) (by omega) (by omega)
    (.inl (by omega)) (.inl (by omega)) hx t (.inl lo)
  exact ⟨z,.seq (straight_exec P X Y (bitArgs src) tape s) run,
    fun i hi => (k i (by omega)).trans (stay i hi),fun j hj => f j (by omega) (by omega),out⟩

theorem Layout.area {N : ℕ} (h : C.Valid N) (i : C.Slot) (side : Bool) (j : ℕ) (hj : j<C.B) :
    C.p≤C.row i side+j*(3*C.A) ∧ C.row i side+j*(3*C.A)<N := by
  have lim := Nat.mul_le_mul_right (3*C.A) (show j+1≤C.B from hj)
  rw [Nat.succ_mul] at lim
  have ai : address i<C.A := address_lt i
  have := h.limit
  unfold Layout.row
  split <;> omega

theorem Layout.sizes {N : ℕ} (h : C.Valid N) :
    C.u<N ∧ C.B<N ∧ 3*C.A<N ∧ C.A<N ∧ 1<N := by
  have a := C.posA
  have b := C.posB h
  have lim := h.limit
  have l := Nat.le_mul_of_pos_left (3*C.A) b
  have := h.s1
  have := h.s2
  omega

end XYSort.RAM.FM.Multi
end

-- Solutions.FastExchange
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem putRow_correct (i : C.Slot) (side : Bool) (x : C.Digit → ZMod (radix P n))
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s)
    (ri : s.reg 48=address i) (hx : At P n s C.u x) :
    ∃ z, Exec P X Y tape (putRow side) s (6+(9*C.B+3)) z ∧ Stable s z 47 ∧
      (∀ k, (∀ j : C.Digit, k≠C.row i side+address j*(3*C.A)) → z.mem k=s.mem k) ∧
      ∀ j, z.mem (C.row i side+address j*(3*C.A))=(x j).val := by
  let p := calculate P X Y tape s (putArgs side)
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,putArgs,calculate,Prim.eval,Data.write,show k≠22 by omega,
      show k≠23 by omega,show k≠24 by omega,show k≠25 by omega,show k≠26 by omega,if_false]
  obtain ⟨uf,bf,af,_,one⟩ := Layout.sizes h
  have rf : C.row i side<radix P n := by
    simpa using (Layout.area h i side 0 (C.posB h)).2
  have lim : C.p+(if side then C.A else 0)<radix P n :=
    (Nat.le_add_right _ (address i)).trans_lt rf
  have shift : s.reg (if side then 50 else 9)=(if side then C.A else 0) := by
    cases side <;> simp [r.r50,base.2.2]
  have regs : p.reg 22=C.u ∧ p.reg 23=C.row i side ∧ p.reg 24=C.B ∧
      p.reg 25=1 ∧ p.reg 26=3*C.A := by
    simp (config := {decide:=true}) only [p,putArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.2.2,base.2.1,r.r69,r.r68,r.r51,r.r71,ri,shift,add_zero,
      show (if side then 50 else 9)≠22 by split <;> decide,
      Nat.mod_eq_of_lt uf,Nat.mod_eq_of_lt bf,Nat.mod_eq_of_lt lim,
      show C.p+(if side then C.A else 0)+address i=C.row i side by rfl,
      Nat.mod_eq_of_lt rf,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt af,and_self]
  obtain ⟨ra,rb,rl,re,rff⟩ := regs
  have bound : C.u+C.B≤C.p := by have := h.s1; have := h.s2; omega
  have pf : C.p<radix P n := (Nat.le_add_right _ _).trans_lt h.limit
  have eq : C.B=C.H^C.e := rfl
  have ha (j : ℕ) (hj : j<C.B) : C.u+j*1<radix P n := by omega
  have hb (j : ℕ) (hj : j<C.B) := (Layout.area h i side j hj).2
  have sep (j : ℕ) (hj : j<C.B) (k : ℕ) (hk : k<C.B) :
      C.u+j*1≠C.row i side+k*(3*C.A) := by have := (Layout.area h i side k hk).1; omega
  obtain ⟨z,run,k,f,out⟩ := stride_correct (x:=x) P X Y (dropTape tape 6) p (base_keep base stay)
    ra rb rl re rff bf (by have := C.posA; omega) ha hb sep
      (fun j => by rw [Nat.mul_one]; exact hx j)
  refine ⟨z,.seq (straight_exec P X Y (putArgs side) tape s) run,
    fun j hj => (k j (by omega)).trans (stay j hj),?_,out⟩
  intro m hm
  apply f m
  intro j hj
  let t : C.Digit := finFunctionFinEquiv.symm ⟨j,hj⟩
  have atj : address t=j := addr_eq hj
  simpa only [atj] using hm t

theorem getRow_correct (i : C.Slot) (x : C.Digit → ZMod (radix P n))
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s)
    (ri : s.reg 48=address i)
    (hx : ∀ j, s.mem (C.row i false+address j*(3*C.A))=(x j).val) :
    ∃ z, Exec P X Y tape getRow s (5+(9*C.B+3)) z ∧ Stable s z 47 ∧
      Frame s z C.u C.B ∧ At P n z C.u x := by
  let p := calculate P X Y tape s getArgs
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,getArgs,calculate,Prim.eval,Data.write,show k≠22 by omega,
      show k≠23 by omega,show k≠24 by omega,show k≠25 by omega,show k≠26 by omega,if_false]
  obtain ⟨uf,bf,af,_,one⟩ := Layout.sizes h
  have rf : C.p+address i<radix P n := by
    simpa [Layout.row] using (Layout.area h i false 0 (C.posB h)).2
  have regs : p.reg 22=C.row i false ∧ p.reg 23=C.u ∧ p.reg 24=C.B ∧
      p.reg 25=3*C.A ∧ p.reg 26=1 := by
    simp (config := {decide:=true}) only [p,getArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.2.2,base.2.1,r.r69,r.r68,r.r51,r.r71,ri,Layout.row,add_zero,
      Nat.mod_eq_of_lt uf,Nat.mod_eq_of_lt bf,Nat.mod_eq_of_lt rf,
      Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt af,and_self]
  obtain ⟨ra,rb,rl,re,rff⟩ := regs
  have bound : C.u+C.B≤C.p := by have := h.s1; have := h.s2; omega
  have pf : C.p<radix P n := (Nat.le_add_right _ _).trans_lt h.limit
  have eq : C.B=C.H^C.e := rfl
  have ha (j : ℕ) (hj : j<C.B) := (Layout.area h i false j hj).2
  have hb (j : ℕ) (hj : j<C.B) : C.u+j*1<radix P n := by omega
  have sep (j : ℕ) (hj : j<C.B) (k : ℕ) (hk : k<C.B) :
      C.row i false+j*(3*C.A)≠C.u+k*1 := by have := (Layout.area h i false j hj).1; omega
  obtain ⟨z,run,k,f,out⟩ := stride_correct (x:=x) P X Y (dropTape tape 5) p (base_keep base stay)
    ra rb rl re rff bf (by decide) ha hb sep hx
  refine ⟨z,.seq (straight_exec P X Y getArgs tape s) run,
    fun j hj => (k j (by omega)).trans (stay j hj),?_,?_⟩
  · intro m hm
    exact f m fun j hj => by omega
  · intro j
    simpa only [Nat.mul_one] using out j

end XYSort.RAM.FM.Multi
end

-- Solutions.FastLoad
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem Layout.input_fit {N : ℕ} (h : C.Valid N) (i : C.Slot) (side : Bool) :
    C.input side + address i*C.bits+C.bits ≤ C.U := by
  have le := Nat.mul_le_mul_right C.bits (show address i+1≤C.A from address_lt i)
  rw [Nat.succ_mul] at le
  have := h.ab
  have := h.bb
  unfold Layout.input
  split <;> omega

theorem Layout.output_fit {N : ℕ} (h : C.Valid N) (i : C.Slot) :
    C.o + address i*(2*C.bits)+2*C.bits ≤ C.U := by
  have le := Nat.mul_le_mul_right (2*C.bits) (show address i+1≤C.A from address_lt i)
  rw [Nat.succ_mul] at le
  have := h.ob
  omega

theorem Layout.table_lo {N : ℕ} (h : C.Valid N) : C.U≤C.u := by
  cases h
  omega

theorem loadRow_correct (i : C.Slot) (side : Bool) (x : ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s)
    (ri : s.reg 48=address i)
    (hx : ∀ j<C.bits, s.mem (C.input side + address i*C.bits+j)=x/2^j%2) :
    ∃ l ≤ 7+60*(C.e+1)*C.B, ∃ z, Exec P X Y tape (loadRow side) s l z ∧
      Stable s z 47 ∧ Frame s z C.u C.B ∧
      At P n z C.u (Scheme.digitInput (e:=C.e) C.K (radix P n) x) := by
  let p := calculate P X Y tape s (loadArgs side)
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,loadArgs,calculate,Prim.eval,Data.write,show k≠22 by omega,
      show k≠23 by omega,show k≠24 by omega,show k≠25 by omega,show k≠26 by omega,
      show k≠27 by omega,if_false]
  have fit := Layout.input_fit h i side
  have lo := Layout.table_lo h
  have su := h.s1
  have sv := h.s2
  have lim := h.limit
  have df : C.e<radix P n := Nat.lt_of_succ_lt (axis_room h.hk h.space).2.1
  have le : C.H≤C.B := Nat.le_self_pow h.he.ne' _
  have kl : C.K≤C.H := by unfold Layout.H; omega
  have inp : s.reg (if side then 66 else 65) = C.input side := by
    cases side <;> simp [Layout.input,r.r65,r.r66]
  have regs : p.reg 22=C.input side+address i*C.bits ∧ p.reg 23=C.u ∧
      p.reg 24=C.B ∧ p.reg 25=C.H ∧ p.reg 26=C.K ∧ p.reg 27=C.e := by
    simp (config := {decide:=true}) only [p,loadArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.2.2,r.r69,r.r51,r.r55,r.r56,r.r53,r.r57,ri,inp,add_zero,
      show (if side then 66 else 65)≠22 by split <;> decide,
      Nat.mod_eq_of_lt (show address i*C.bits<radix P n by omega),
      Nat.mod_eq_of_lt (show C.input side+address i*C.bits<radix P n by omega),
      Nat.mod_eq_of_lt (show C.u<radix P n by omega),Nat.mod_eq_of_lt (show C.B<radix P n by omega),
      Nat.mod_eq_of_lt (show C.H<radix P n by omega),Nat.mod_eq_of_lt (show C.K<radix P n by omega),
      Nat.mod_eq_of_lt df,and_self]
  obtain ⟨ra,rb,rl,rr,rk,rd⟩ := regs
  have eq : C.B=(2*C.K)^C.e := rfl
  have be : C.bits=C.K^C.e := rfl
  obtain ⟨l,hl,z,run,k,f,out⟩ := pad_correct P X Y (dropTape tape 7) p
    (C.input side+address i*C.bits) C.u x h.hk h.space (by omega) (by omega)
    (.inl (fit.trans lo)) (base_keep base stay) ra rb rl rr rk rd hx
  exact ⟨7+l,Nat.add_le_add_left hl _,z,.seq (straight_exec P X Y (loadArgs side) tape s) run,
    fun j hj => (k j (by omega)).trans (stay j hj),f,out⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastAdvance
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def fillCost (L : Layout) := (7+60*(L.e+1)*L.B)+((6+tensorCost L.H L.e)+(6+(9*L.B+3)))

def advanceCost (L : Layout) := (fillCost L+3)*L.A+4

theorem fillRow_correct (i : C.Slot) (side : Bool) (x : ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (ri : s.reg 48=address i)
    (hx : ∀ j<C.bits, s.mem (C.input side + address i*C.bits+j)=x/2^j%2) :
    ∃ l ≤ fillCost C, ∃ z, Exec P X Y tape (fillRow side) s l z ∧ Stable s z 47 ∧
      (∀ k, ¬(C.u≤k ∧ k<C.p) → (∀ j : C.Digit, k≠C.row i side+address j*(3*C.A)) →
        z.mem k=s.mem k) ∧ ∀ j : C.Digit, z.mem (C.row i side+address j*(3*C.A))=
          (Scheme.evaluate C.K (radix P n) x j).val := by
  obtain ⟨l,hl,p,r₁,k₁,f₁,v₁⟩ := loadRow_correct P X Y tape s i side x h base r ri hx
  have t' := Layout.Tables.keep h t (z:=p) (fun j _ hi => f₁ j (.inl hi))
  have lo : C.F+C.H*C.H≤C.u := by have := h.u4; have := h.u5; omega
  obtain ⟨q,r₂,k₂,f₂,v₂⟩ := bitTensor_correct P X Y (dropTape tape l) p _ h
    (base_keep base k₁) (r.keep k₁ (by decide)) (src:=63) (by decide)
    ((k₁ 63 (by decide)).trans r.r63) lo t'.tF v₁
  have k : Stable s q 47 := fun j hj => (k₂ j hj).trans (k₁ j hj)
  obtain ⟨z,r₃,k₃,f₃,out⟩ := putRow_correct P X Y
    (dropTape (dropTape tape l) (6+tensorCost C.H C.e)) q i side _ h
    (base_keep base k) (r.keep k (by decide)) ((k 48 (by decide)).trans ri) v₂
  refine ⟨_,Nat.add_le_add_right hl _,z,.seq r₁ (.seq r₂ r₃),
    fun j hj => (k₃ j hj).trans (k j hj),?_,out⟩
  intro j hj hj'
  have := h.s1
  have := h.s2
  exact (f₃ j hj').trans ((f₂ j (by omega)).trans (f₁ j (by omega)))

theorem advance_correct (x : C.Slot → ℕ) (side : Bool)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (hx : C.Bits s side x) :
    ∃ l ≤ advanceCost C, ∃ z, Exec P X Y tape (advance side) s l z ∧ Stable s z 49 ∧
      (∀ k, k<C.u ∨ C.p+C.B*(3*C.A)≤k → z.mem k=s.mem k) ∧
      (∀ i j, z.mem (C.row i (!side)+address j*(3*C.A))=
        s.mem (C.row i (!side)+address (j : C.Digit)*(3*C.A))) ∧
      C.AtBand (radix P n) z side (fun i => Scheme.evaluate C.K (radix P n) (x i)) := by
  let rng (i : C.Slot) (k : ℕ) := ∃ j : C.Digit, k=C.row i side+address j*(3*C.A)
  let val (i : C.Slot) (k m : ℕ) := ∀ j : C.Digit, k=C.row i side+address j*(3*C.A) →
    m=(Scheme.evaluate C.K (radix P n) (x i) j).val
  have lower (i : C.Slot) (k : ℕ) (hr : rng i k) : C.p≤k := by
    obtain ⟨j,rfl⟩ := hr
    exact (Layout.area h i side (address j) (address_lt j)).1
  have uv := h.s1
  have vp := h.s2
  have fit := (Layout.sizes h).2.2.2.1
  obtain ⟨l,hl,z,run,keep,fr,out⟩ := scan_correct (R:=C.R) (d:=C.d) P X Y tape s (fillRow side)
    (fillCost C) (fun k => C.u≤k ∧ k<C.p) rng val base r.r50 C.posA fit
    (fun i k hr hh => (lower i k hr).not_gt hh.2)
    (by
      intro i i' k h1 h2
      obtain ⟨j,eq⟩ := h1
      obtain ⟨j',eq'⟩ := h2
      exact (C.row_unique (eq.symm.trans eq')).1)
    (by
      intro i v w vi k g
      have same (m : ℕ) (hm : m<C.u) : v.mem m=s.mem m :=
        g m (by omega) fun a _ hr => by have := lower a m hr; omega
      have tv := Layout.Tables.keep h t (z:=v) (fun j _ hi => same j hi)
      have hi := Layout.input_fit h i side
      have hu := Layout.table_lo h
      obtain ⟨l,hl,z,run,keep,fr,out⟩ := fillRow_correct P X Y w v i side (x i) h
        (base_keep base k) (r.keep k le_rfl) tv vi
        (fun j hj => (same _ (by omega)).trans (hx i j hj))
      exact ⟨l,hl,z,run,keep,fun m hm hn => fr m hm fun j he => hn ⟨j,he⟩,
        fun _ _ j e => by rw [e]; exact out j⟩)
  refine ⟨l,hl,z,run,keep,?_,?_,fun i j => out i _ ⟨j,rfl⟩ j rfl⟩
  · intro j hj
    refine fr j (by omega) ?_
    intro i h
    obtain ⟨a,rfl⟩ := h
    have b := C.row_bound i side a
    have hd := (Layout.area h i side (address a) (address_lt a)).1
    have l := C.ptr_bound a
    unfold Region at b
    omega
  · intro i j
    have ha := (Layout.area h i (!side) (address j) (address_lt j)).1
    apply fr _ (by omega)
    intro i' hr
    obtain ⟨j',eq⟩ := hr
    have no := (C.row_unique eq).2.1
    cases side <;> contradiction

end XYSort.RAM.FM.Multi
end

-- Solutions.FastEmit
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def Layout.result (L : Layout) (x y : L.Slot → ℕ) (i : L.Slot) (j t : ℕ) : Prop :=
  (∀ (a b : Vec L.S.n L.d), i=L.S.cell a b → ∀ r<2*L.bits,
    j=L.o+address i*(2*L.bits)+r → t=L.S.dot x y a b/2^r%2) ∧
  ((¬∃ a b, L.S.cell a b=i) → ∀ r<2*L.bits, j=L.o+address i*(2*L.bits)+r → t=0)

theorem emitRow_correct (i : C.Slot) (x y : C.Slot → ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s)
    (ri : s.reg 48=address i)
    (hx : ∀ k, x k < 2^C.bits) (hy : ∀ k, y k < 2^C.bits)
    (hv : At P n s C.u (C.S.recover C.K (e:=C.e) (radix P n) x y i)) :
    ∃ l ≤ 9+100*(C.e+1)*C.B, ∃ z, Exec P X Y tape emitRow s l z ∧
      Stable s z 47 ∧ Frame s z (C.o+address i*(2*C.bits)) (2*C.bits) ∧
      ∀ j, C.result x y i j (z.mem j) := by
  let p := calculate P X Y tape s emitArgs
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,emitArgs,calculate,Prim.eval,Data.write,show k≠22 by omega,
      show k≠23 by omega,show k≠24 by omega,show k≠25 by omega,show k≠26 by omega,
      show k≠27 by omega,show k≠28 by omega,show k≠29 by omega,if_false]
  have fit := Layout.output_fit h i
  have lo := Layout.table_lo h
  have su := h.s1
  have sv := h.s2
  have lim := h.limit
  have df : C.e<radix P n := Nat.lt_of_succ_lt (axis_room h.hk h.space).2.1
  have le : C.H≤C.B := Nat.le_self_pow h.he.ne' _
  have kl : C.K≤C.H := by unfold Layout.H; omega
  have pos : 0<C.M := Nat.mul_pos (Nat.pow_pos (by have := C.S.hn; omega))
    (Nat.pow_pos (C.posB h))
  have dk : C.D<radix P n := (Nat.le_mul_of_pos_right C.D pos).trans_lt h.room
  have regs : p.reg 22=C.u ∧ p.reg 23=C.o+address i*(2*C.bits) ∧
      p.reg 24=C.B ∧ p.reg 25=C.H ∧ p.reg 26=C.K ∧ p.reg 27=C.e ∧
      p.reg 28=C.D ∧ p.reg 29=2*C.bits := by
    simp (config := {decide:=true}) only [p,emitArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.2.2,r.r69,r.r51,r.r55,r.r56,r.r53,r.r58,r.r59,r.r67,ri,add_zero,
      Nat.mod_eq_of_lt (show address i*(2*C.bits)<radix P n by omega),
      Nat.mod_eq_of_lt (show C.o+address i*(2*C.bits)<radix P n by omega),
      Nat.mod_eq_of_lt (show C.u<radix P n by omega),Nat.mod_eq_of_lt (show C.B<radix P n by omega),
      Nat.mod_eq_of_lt (show C.H<radix P n by omega),Nat.mod_eq_of_lt (show C.K<radix P n by omega),
      Nat.mod_eq_of_lt (show 2*C.bits<radix P n by omega),
      Nat.mod_eq_of_lt df,Nat.mod_eq_of_lt dk,and_self]
  obtain ⟨ra,rb,rl,rr,rk,rd,rD,rL⟩ := regs
  have eq : C.B=(2*C.K)^C.e := rfl
  have be : C.bits=C.K^C.e := rfl
  let f (j : C.Digit) := (C.S.recover C.K (radix P n) x y i j).val/C.D
  have bound (j : C.Digit) : f j≤C.M := by
    by_cases he : ∃ a b, C.S.cell a b=i
    · obtain ⟨a,b,rfl⟩ := he
      unfold f
      rw [C.S.recover_word C.K x y a b j h.room]
      exact C.S.sumCoeff_bound C.K x y a b j
    · unfold f
      rw [C.S.recover_inactive _ _ _ _ he]
      simp
  obtain ⟨l,hl,z,run,k,fr,out⟩ := repack_correct P X Y (dropTape tape 9) p f bound h.carry
    h.hk h.space (base_keep base stay) ra rb rl rr rk rd rD rL (by omega) (by omega)
    (.inr (fit.trans lo)) hv (fun _ => rfl)
  refine ⟨9+l,Nat.add_le_add_left hl _,z,.seq (straight_exec P X Y emitArgs tape s) run,
    fun j hj => (k j (by omega)).trans (stay j hj),fr,?_⟩
  intro j
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro inactive u hu he
    have zer (j : C.Digit) : f j=0 := by
      unfold f
      rw [C.S.recover_inactive _ _ _ _ inactive]
      simp
    rw [he,out u hu]
    simp [collectVal,collectCoeff,zer]
  intro a b hab u hu he
  have coeff : f=C.S.sumCoeff C.K (e:=C.e) x y a b := by
    funext t
    unfold f
    rw [hab]
    exact C.S.recover_word C.K x y a b t h.room
  rw [he,out u hu,coeff,C.S.collect_sum C.K a b hx hy]

end XYSort.RAM.FM.Multi
end

-- Solutions.FastReturn
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def returnCost (L : Layout) := (5+(9*L.B+3))+((6+tensorCost L.H L.e)+(9+100*(L.e+1)*L.B))

def finishCost (L : Layout) := (returnCost L+3)*L.A+4

theorem returnRow_correct (i : C.Slot) (x y : C.Slot → ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (ri : s.reg 48=address i)
    (hx : ∀ k, x k < 2^C.bits) (hy : ∀ k, y k < 2^C.bits)
    (hv : ∀ j : C.Digit, s.mem (C.row i false+address j*(3*C.A))=
      (C.S.evaluateMat C.K (radix P n) x y j i).val) :
    ∃ l ≤ returnCost C, ∃ z, Exec P X Y tape returnRow s l z ∧ Stable s z 47 ∧
      (∀ k, ¬(C.u≤k ∧ k<C.p) → ¬Region (C.o+address i*(2*C.bits)) (2*C.bits) k →
        z.mem k=s.mem k) ∧ ∀ j, C.result x y i j (z.mem j) := by
  obtain ⟨p,r₁,k₁,f₁,v₁⟩ := getRow_correct P X Y tape s i
    (fun j => C.S.evaluateMat C.K (radix P n) x y j i) h base r ri hv
  have t' := Layout.Tables.keep h t (z:=p) (fun j _ hi => f₁ j (.inl hi))
  obtain ⟨q,r₂,k₂,f₂,v₂⟩ := bitTensor_correct P X Y (dropTape tape (5+(9*C.B+3))) p _ h
    (base_keep base k₁) (r.keep k₁ (by decide)) (src:=64) (by decide)
    ((k₁ 64 (by decide)).trans r.r64) h.u5 t'.tG v₁
  have k : Stable s q 47 := fun j hj => (k₂ j hj).trans (k₁ j hj)
  obtain ⟨l,hl,z,r₃,k₃,f₃,out⟩ := emitRow_correct P X Y
    (dropTape (dropTape tape (5+(9*C.B+3))) (6+tensorCost C.H C.e)) q i x y h
    (base_keep base k) (r.keep k (by decide)) ((k 48 (by decide)).trans ri) hx hy v₂
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left hl _) _,z,.seq r₁ (.seq r₂ r₃),
    fun j hj => (k₃ j hj).trans (k j hj),?_,out⟩
  intro j hj hj'
  have := h.s1
  have := h.s2
  unfold Region at hj'
  exact (f₃ j (by omega)).trans ((f₂ j (by omega)).trans (f₁ j (by omega)))

theorem finish_correct (x y : C.Slot → ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (hx : ∀ k, x k < 2^C.bits) (hy : ∀ k, y k < 2^C.bits)
    (hv : C.AtBand (radix P n) s false (fun i j => C.S.evaluateMat C.K (radix P n) x y j i)) :
    ∃ l ≤ finishCost C, ∃ z, Exec P X Y tape finish s l z ∧ Stable s z 49 ∧
      (∀ k, ¬(C.u≤k ∧ k<C.p) → ¬Region C.o (C.A*(2*C.bits)) k → z.mem k=s.mem k) ∧
      (∀ a b : Vec C.S.n C.d, ∀ j<2*C.bits,
        z.mem (C.o+address (C.S.cell a b)*(2*C.bits)+j) = C.S.dot x y a b/2^j%2) ∧
      (∀ i : C.Slot, (¬∃ j k, C.S.cell j k=i) → ∀ t<2*C.bits,
        z.mem (C.o+address i*(2*C.bits)+t)=0) := by
  let rng (i : C.Slot) (k : ℕ) := Region (C.o+address i*(2*C.bits)) (2*C.bits) k
  have bound (i : C.Slot) (k : ℕ) (hr : rng i k) : Region C.o (C.A*(2*C.bits)) k := by
    have le := Nat.mul_le_mul_right (2*C.bits) (show address i+1≤C.A from address_lt i)
    rw [Nat.succ_mul] at le
    unfold rng Region at hr
    unfold Region
    omega
  have inj (i i' : C.Slot) (k : ℕ) (h1 : rng i k) (h2 : rng i' k) : i=i' := by
    have le (u v : C.Slot) (hu : rng u k) (hv : rng v k) : address u≤address v := by
      by_contra! lt
      have l := Nat.mul_le_mul_right (2*C.bits) lt
      rw [Nat.succ_mul] at l
      unfold rng Region at hu hv
      omega
    exact addr_inj (le_antisymm (le i i' h1 h2) (le i' i h2 h1))
  have uv := h.s1
  have vp := h.s2
  have hu := Layout.table_lo h
  have ob := h.ob
  have fit := (Layout.sizes h).2.2.2.1
  obtain ⟨l,hl,z,run,keep,fr,out⟩ := scan_correct (R:=C.R) (d:=C.d) P X Y tape s returnRow
    (returnCost C) (fun k => C.u≤k ∧ k<C.p) rng (C.result x y) base r.r50 C.posA fit
    (fun i k hr hh => by have := (bound i k hr).2; omega) inj (by
      intro i v w vi k g
      have same (m : ℕ) (hm : C.U≤m) (hi : m<C.u ∨ C.p≤m) : v.mem m=s.mem m :=
        g m (by omega) fun a _ hr => by have := (bound a m hr).2; omega
      have tv := Layout.Tables.keep h t (z:=v) (fun j lo hi => same j lo (.inl hi))
      obtain ⟨l,hl,z,run,keep,fr,out⟩ := returnRow_correct P X Y w v i x y h
        (base_keep base k) (r.keep k le_rfl) tv vi hx hy (by
          intro j
          have ha := (Layout.area h i false (address j) (address_lt j)).1
          exact (same _ (by omega) (.inr ha)).trans (hv i j))
      exact ⟨l,hl,z,run,keep,fr,fun m _ => out m⟩)
  refine ⟨l,hl,z,run,keep,fun j hs hn => fr j hs fun i hi => hn (bound i j hi),?_⟩
  constructor
  · intro a b j hj
    exact (out (C.S.cell a b) _ (by unfold rng Region; omega)).1 a b rfl j hj rfl
  · intro i inactive j hj
    exact (out i _ (by unfold rng Region; omega)).2 inactive j hj rfl

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMiddle
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem middleStep_correct (x y : C.Slot → ZMod (radix P n)) (j : C.Digit)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (rj : s.reg 48=address j) (hx : At P n s (C.ptr j) x) (hy : At P n s (C.ptr j+C.A) y) :
    ∃ l ≤ 10+(30*C.R+200)*(C.d+1)*C.A, ∃ z, Exec P X Y tape middleStep s l z ∧
      Stable s z 47 ∧ Frame s z (C.ptr j) (3*C.A) ∧
      At P n z (C.ptr j)
        (op (fun i k => (C.S.U i k : ZMod (radix P n))) (fun i k => (C.S.V i k : ZMod (radix P n)))
          (fun i k => (C.S.W i k : ZMod (radix P n))) x y) := by
  let p := calculate P X Y tape s middleArgs
  have stay : Stable s p 47 := by
    intro k hk
    simp only [p,middleArgs,calculate,Prim.eval,Data.write,show k≠30 by omega,
      show k≠31 by omega,show k≠32 by omega,show k≠33 by omega,show k≠34 by omega,
      show k≠35 by omega,show k≠36 by omega,show k≠37 by omega,show k≠38 by omega,if_false]
  have hr := C.hr
  have le : C.ptr j+3*C.A<radix P n := (C.ptr_bound j).trans_lt h.limit
  have len : C.R≤C.A := Nat.le_self_pow h.hd.ne' _
  have dep : C.d<C.A := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr C.d)
  have low : C.p≤C.ptr j := Nat.le_add_right _ _
  have lim : C.p+address j*(3*C.A)+3*C.A<radix P n := le
  have hd := h.hd
  cases h
  have regs : p.reg 30=C.ptr j ∧ p.reg 31=C.ptr j+C.A ∧ p.reg 32=C.ptr j+2*C.A ∧
      p.reg 33=C.A ∧ p.reg 34=C.R ∧ p.reg 35=C.d ∧ p.reg 36=C.U ∧
      p.reg 37=C.V ∧ p.reg 38=C.W := by
    simp (config := {decide:=true}) only [p,middleArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rj,base.2.2,r.r50,r.r71,r.r68,r.r54,r.r52,r.r60,r.r61,r.r62,add_zero,
      Nat.mod_eq_of_lt (show address j*(3*C.A)<radix P n by omega),
      show C.p+address j*(3*C.A)=C.ptr j by rfl,
      Nat.mod_eq_of_lt (show C.ptr j<radix P n by omega),
      Nat.mod_eq_of_lt (show C.ptr j+C.A<radix P n by omega),
      show C.ptr j+C.A+C.A=C.ptr j+2*C.A by omega,
      Nat.mod_eq_of_lt (show C.ptr j+2*C.A<radix P n by omega),
      Nat.mod_eq_of_lt (show C.A<radix P n by omega),Nat.mod_eq_of_lt (show C.R<radix P n by omega),
      Nat.mod_eq_of_lt (show C.d<radix P n by omega),Nat.mod_eq_of_lt (show C.U<radix P n by omega),
      Nat.mod_eq_of_lt (show C.V<radix P n by omega),Nat.mod_eq_of_lt (show C.W<radix P n by omega),and_self]
  obtain ⟨r30,r31,r32,r33,r34,r35,r36,r37,r38⟩ := regs
  obtain ⟨u,hu,z,run,k,f,out⟩ := kernel_correct (R:=C.R) (d:=C.d) P X Y (dropTape tape 10) p
    (base_keep base stay) r30 r31 r32 r33 r34 r35 r36 r37 r38 (by omega) hd (by omega)
    le (by omega) (by omega) (by omega) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    hx hy t.tU t.tV t.tW
  exact ⟨10+u,Nat.add_le_add_left hu _,z,.seq (straight_exec P X Y middleArgs tape s) run,
    fun i hi => (k i (by omega)).trans (stay i hi),f,out⟩

theorem middle_correct (x y : C.Slot → ℕ) (h : C.Valid (radix P n)) (base : Base n s)
    (r : C.Ready s) (t : C.Tables P n s)
    (hx : C.AtBand (radix P n) s false (fun i => Scheme.evaluate C.K (radix P n) (x i)))
    (hy : C.AtBand (radix P n) s true (fun i => Scheme.evaluate C.K (radix P n) (y i))) :
    ∃ l ≤ (10+(30*C.R+200)*(C.d+1)*C.A+3)*C.B+4, ∃ z,
      Exec P X Y tape middle s l z ∧ Stable s z 49 ∧ Frame s z C.p (C.B*(3*C.A)) ∧
      C.AtBand (radix P n) z false (fun i j => C.S.evaluateMat C.K (radix P n) x y j i) := by
  let val (j : C.Digit) (k m : ℕ) := ∀ i, k=C.ptr j+address i →
    m=(C.S.evaluateMat C.K (radix P n) x y j i).val
  have fit : C.B<radix P n := Nat.lt_of_succ_lt (axis_room h.hk h.space).1
  obtain ⟨l,hl,z,run,keep,fr,out⟩ := scan_correct (R:=C.H) (d:=C.e) P X Y tape s middleStep
    (10+(30*C.R+200)*(C.d+1)*C.A) (fun _ => False) (fun j => Region (C.ptr j) (3*C.A)) val
    base r.r51 (C.posB h) fit (fun _ _ _ h => h) (fun _ _ _ => C.ptr_unique) (by
      intro j v w vi k g
      have tv : C.Tables P n v := Layout.Tables.keep h t (by
        intro m lo hi
        apply g m (by trivial)
        intro q qj hr
        have := h.s1
        have := h.s2
        have pl : C.p≤C.ptr q := Nat.le_add_right _ _
        exact (by have := hr.1; omega))
      have same (m : ℕ) (hj : Region (C.ptr j) (3*C.A) m) : v.mem m=s.mem m :=
        g m (by trivial) fun q hq hq' => hq (C.ptr_unique hq' hj)
      have ax : At P n v (C.ptr j) (fun i => Scheme.evaluate C.K (radix P n) (x i) j) := by
        intro i
        have ai : address i<C.A := address_lt i
        rw [same _ (by unfold Region; omega)]
        convert hx i j using 2
        simp only [Layout.ptr,Layout.row,Bool.false_eq_true,if_false]
        omega
      have ay : At P n v (C.ptr j+C.A) (fun i => Scheme.evaluate C.K (radix P n) (y i) j) := by
        intro i
        have ai : address i<C.A := address_lt i
        rw [same _ (by unfold Region; omega)]
        convert hy i j using 2
        simp only [Layout.ptr,Layout.row,if_true]
        omega
      obtain ⟨l,hl,z,run,keep,fr,out⟩ := middleStep_correct P X Y w v _ _ j h
        (base_keep base k) (r.keep k le_rfl) tv vi ax ay
      refine ⟨l,hl,z,run,keep,fun m _ hm => fr m (by unfold Region at hm; omega),?_⟩
      intro m _ i hi
      rw [hi]
      exact out i)
  refine ⟨l,hl,z,run,keep,?_,?_⟩
  · intro k hk
    apply fr k (by trivial)
    intro j hj
    have lo : C.p≤C.ptr j := Nat.le_add_right _ _
    have := C.ptr_bound j
    unfold Region at hj
    omega
  · intro i j
    apply out j _ (C.row_bound i false j) i
    simp [Layout.ptr,Layout.row,add_assoc,add_comm,add_left_comm]

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatrix
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def matrixCost (L : Layout) := (100*(L.R+L.H)+1000)*(L.d+L.e+1)*L.A*L.B

theorem matrix_cost (L : Layout) {N : ℕ} (h : L.Valid N) :
    advanceCost L+(advanceCost L+((10+(30*L.R+200)*(L.d+1)*L.A+3)*L.B+4+finishCost L)) ≤
      matrixCost L := by
  have pa : 1≤L.A := L.posA
  have pb : 1≤L.B := L.posB h
  have ab := Nat.mul_le_mul_left L.A pb
  have ba := Nat.mul_le_mul_right L.B pa
  have ea := Nat.mul_le_mul_left L.e ab
  rw [Nat.mul_one] at ab ea
  rw [one_mul] at ba
  unfold advanceCost fillCost finishCost returnCost matrixCost tensorCost layerCost
  rw [show L.H^L.e=L.B by rfl]
  ring_nf at ea ab ba pa pb ⊢
  omega

theorem matrix_correct (x y : C.Slot → ℕ)
    (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) (t : C.Tables P n s)
    (hx : ∀ k, x k < 2^C.bits) (hy : ∀ k, y k < 2^C.bits)
    (vx : C.Bits s false x) (vy : C.Bits s true y) :
    ∃ l ≤ matrixCost C, ∃ z, Exec P X Y tape matrix s l z ∧ Stable s z 49 ∧
      (∀ k, k<C.u ∨ C.p+C.B*(3*C.A)≤k → ¬Region C.o (C.A*(2*C.bits)) k → z.mem k=s.mem k) ∧
      (∀ a b : Vec C.S.n C.d, ∀ j<2*C.bits,
        z.mem (C.o+address (C.S.cell a b)*(2*C.bits)+j) = C.S.dot x y a b/2^j%2) ∧
      (∀ i : C.Slot, (¬∃ j k, C.S.cell j k=i) → ∀ t<2*C.bits,
        z.mem (C.o+address i*(2*C.bits)+t)=0) := by
  obtain ⟨l,hl,p,r₁,k₁,f₁,_,x₁⟩ := advance_correct P X Y tape s x false h base r t vx
  have hu := Layout.table_lo h
  have t₁ := Layout.Tables.keep h t (z:=p) (fun i _ hi => f₁ i (.inl hi))
  have y₁ : C.Bits p true y := by
    intro i j hj
    have := Layout.input_fit h i true
    exact (f₁ _ (by omega)).trans (vy i j hj)
  let w₁ := dropTape tape l
  obtain ⟨m,hm,q,r₂,k₂,f₂,keep,y₂⟩ := advance_correct P X Y w₁ p y true h
    (base_keep base k₁) (r.keep k₁ le_rfl) t₁ y₁
  have x₂ : C.AtBand (radix P n) q false (fun i => Scheme.evaluate C.K (radix P n) (x i)) :=
    fun i j => (keep i j).trans (x₁ i j)
  have g₂ : Stable s q 49 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have t₂ := Layout.Tables.keep h t₁ (z:=q) (fun i _ hi => f₂ i (.inl hi))
  let w₂ := dropTape w₁ m
  obtain ⟨o,ho,v,r₃,k₃,f₃,out⟩ := middle_correct P X Y w₂ q x y h
    (base_keep base g₂) (r.keep g₂ le_rfl) t₂ x₂ y₂
  have g₃ : Stable s v 49 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  have up : C.u≤C.p := by have := h.s1; have := h.s2; omega
  have t₃ := Layout.Tables.keep h t₂ (z:=v) (fun i _ hi => f₃ i (by omega))
  obtain ⟨u,hu,z,r₄,k₄,f₄,done⟩ := finish_correct P X Y (dropTape w₂ o) v x y h
    (base_keep base g₃) (r.keep g₃ le_rfl) t₃ hx hy out
  exact ⟨_,(Nat.add_le_add hl (Nat.add_le_add hm (Nat.add_le_add ho hu))).trans
    (matrix_cost C h),z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi hn => (f₄ i (by omega) hn).trans
      ((f₃ i (by omega)).trans ((f₂ i hi).trans (f₁ i hi))),done⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatSpec
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def compact (S : Scheme) (K d e a b o u : ℕ) : Layout :=
  let V := u+S.R*S.R
  let W := V+S.R*S.R
  let F := W+S.R*S.R
  let G := F+(2*K)*(2*K)
  let x := G+(2*K)*(2*K)
  let y := x+(2*K)^e
  let p := y+(2*K)^e
  ⟨S,K,d,e,a,b,o,u,V,W,F,G,x,y,p⟩

structure Layout.Packed (C : Layout) : Prop where
  vEq : C.U+C.R*C.R=C.V
  wEq : C.V+C.R*C.R=C.W
  fEq : C.W+C.R*C.R=C.F
  gEq : C.F+C.H*C.H=C.G
  uEq : C.G+C.H*C.H=C.u
  yEq : C.u+C.B=C.v
  pEq : C.v+C.B=C.p

theorem compact_packed (S : Scheme) (K d e a b o u : ℕ) :
    (compact S K d e a b o u).Packed := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def MatSpec (S : Scheme) (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ {n d e a b o u : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (x y : Vec S.R d → ℕ),
    2≤K → 0<d → 0<e → 4*((2*K)^e)^3+2 < radix P n →
    S.D^d*scale K^e*(S.n^d*((2*K)^e)^2)<radix P n →
    2*((2*K)^e*(S.n^d*((2*K)^e)^2))+2<radix P n →
    a+S.R^d*K^e≤u → b+S.R^d*K^e≤u → o+S.R^d*(2*K^e)≤u →
    u+workspace S K d e < radix P n →
    Base n s → s.reg 52=d → s.reg 53=e → s.reg 60=u →
    s.reg 65=a → s.reg 66=b → s.reg 67=o →
    (∀ i, x i < 2^(K^e)) → (∀ i, y i < 2^(K^e)) →
    (∀ i, ∀ j<K^e, s.mem (a+address i*K^e+j)=x i/2^j%2) →
    (∀ i, ∀ j<K^e, s.mem (b+address i*K^e+j)=y i/2^j%2) →
    ∃ l≤charge S K d e, ∃ z, Exec P X Y tape cmd s l z ∧ Stable s z 71 ∧
      (∀ k, k<u ∨ u+workspace S K d e≤k → (k<o ∨ o+S.R^d*(2*K^e)≤k) → z.mem k=s.mem k) ∧
      (∀ i j : Vec S.n d, ∀ t<2*K^e,
        z.mem (o+address (S.cell i j)*(2*K^e)+t) = S.dot x y i j/2^t%2) ∧
      (∀ i : Vec S.R d, (¬∃ j k, S.cell j k=i) → ∀ t<2*K^e,
        z.mem (o+address i*(2*K^e)+t)=0)

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (p : ℕ) (x : ℤ) : res p x < 2^p := by
  have h : (res p x : ℤ) < 2^p := by rw [cast_res]; exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

theorem res_eq (h : x ≡ y [ZMOD (2:ℤ)^p]) : res p x = res p y := by
  simp only [res,h.eq]

theorem res_mod (p : ℕ) (x : ℤ) : (res p x : ℤ) ≡ x [ZMOD (2:ℤ)^p] := by
  rw [cast_res]
  exact Int.emod_emod _ _

end XYSort.RAM.FP
end

-- Solutions.SignedPack
section
namespace XYSort.RAM.FP
open MS DV
variable {n a p m i : ℕ} {s z : Data}
def Stride (s z : Data) (a p m B : ℕ) :=
  ∀ i<m, z.mem (a+i)=s.mem (a+i+i/p*p) % B

theorem Stride.code {x : ℤ}
    {B : ℕ} (h : Stride s z a p m B) (big : 1<B) (hp : 0<p) (hi : (i+1)*p≤m)
    (v : Code s p (a+i*(2*p)) x) : Code z p (a+i*p) x := by
  intro j hj
  have : i*p+j<m := by rw [Nat.succ_mul] at hi; omega
  have div : (i*p+j)/p=i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hj,zero_add]
  rw [Nat.add_assoc,h _ this,div,
    show a+(i*p+j)+i*p=a+i*(2*p)+j by ring,v _ hj,Nat.mod_eq_of_lt (by omega : res p x / 2^j % 2 < B)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem sub_one_xySignedPack {x b : ℕ} (h : 0<x) (f : x<b) : (x+b-1)%b = x-1 := by
  rw [show x+b-1=x-1+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 850000 in
theorem pack_correct (base : Base n s) (hm : 0<m) (lim : a+2*m<radix P n)
    (rp : s.reg 72=p) (rm : s.reg 73=m) (ra : s.reg 74=a) :
    ∃ z, Exec P X Y tape pack s (2+((6+3)*m+2)) z ∧ Stable s z 5 ∧
      Frame s z a m ∧ Stride s z a p m (radix P n) := by
  let w := calculate P X Y tape s packStart
  have ew : Exec P X Y tape (straight packStart) s 2 w := straight_exec P X Y _ _ _
  have sw : Stable s w 5 := by
    intro i hi
    simp only [w,packStart,calculate,Prim.eval,Data.write,if_false,
      show i ≠ 2 by omega,show i ≠ 3 by omega]
  have w2 : w.reg 2=0 := by simp [w,packStart,calculate,Prim.eval,Data.write]
  have w3 : w.reg 3=0+m-1 := by
    simp (config := {decide := true}) only [w,packStart,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,rm,base.2.1,sub_one_xySignedPack hm (by omega : m<radix P n),zero_add]
  let I (i : ℕ) (u : Data) := Stable s u 5 ∧ Frame s u a i ∧ Stride s u a p i (radix P n)
  have init : I 0 w := ⟨sw,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have body (i : ℕ) (hi : i<m) (u : Data) (τ : ℕ → Fin (radix P n))
      (cur : u.reg 2=0+i) (stop : u.reg 3=0+m-1) (one : u.reg 1=1) (inv : I i u) :
      ∃ v, Exec P X Y τ (straight packStep) u 6 v ∧ v.reg 2=0+i ∧ v.reg 3=0+m-1 ∧
        v.reg 1=1 ∧ I (i+1) (v.write (radix P n) 2 (0+i+1)) := by
    obtain ⟨st,fr,str⟩ := inv
    let v := calculate P X Y τ u packStep
    have ev : Exec P X Y τ (straight packStep) u 6 v := straight_exec P X Y _ _ _
    have vj (j : ℕ) (hj : j≠4 ∧ j≠5) : v.reg j=u.reg j := by
      simp only [v,packStep,calculate,Prim.eval,Data.store,Data.write,if_false,hj.1,hj.2]
    have mul := Nat.div_mul_le_self i p
    have div := Nat.div_le_self i p
    have data (j : ℕ) :
        v.mem j=if j=a+i then s.mem (a+i+i/p*p) % radix P n else u.mem j := by
      simp (config := {decide := true}) only [v,packStep,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_true,if_false,cur,zero_add,(st 72 (by decide)).trans rp,(st 74 (by decide)).trans ra,
        Nat.mod_eq_of_lt (show i/p<radix P n by omega),
        Nat.mod_eq_of_lt (show i/p*p<radix P n by omega),
        Nat.mod_eq_of_lt (show a+i<radix P n by omega),
        Nat.mod_eq_of_lt (show a+i+i/p*p<radix P n by omega),
        fr (a+i+i/p*p) (by omega)]
    refine ⟨v,ev,(vj _ (by decide)).trans cur,(vj _ (by decide)).trans stop,
      (vj _ (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      exact (show (v.write (radix P n) 2 (0+i+1)).reg j=v.reg j from if_neg (by omega)).trans
        ((vj j (by omega)).trans (st j hj))
    · intro j hj
      change v.mem j=_
      rw [data,if_neg (by omega),fr _ (by omega)]
    · intro j hj
      change v.mem (a+j)=_
      rw [data]
      split
      next eq => rw [show j=i by omega]
      next ne => exact str j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,packed⟩ :=
    exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 2)
      w (straight packStep) I 6 (by decide) (by decide) (by omega) (by omega) w2 w3 base.2.1 init body
  exact ⟨z,.seq ew ez,sz,fz,packed⟩

end XYSort.RAM.FP
end

-- Solutions.SignedMatrix
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM.Multi Finset
variable {S : Scheme} {d p m a b o u K n : ℕ} {s z : Data} {A B : MatZ S d}
def Full (s : Data) (S : Scheme) (p a : ℕ) (A : MatZ S d) :=
  (∀ i j, Code s p (a+address (S.cell i j)*p) (A i j)) ∧
  ∀ t : Vec S.R d, (¬ ∃ i j, S.cell i j=t) → Code s p (a+address t*p) 0

noncomputable def expanded (S : Scheme) (A : MatZ S d) (t : Vec S.R d) : ℤ :=
  Function.extend (fun ij : Vec S.n d × Vec S.n d => S.cell ij.1 ij.2)
    (fun ij => A ij.1 ij.2) (fun _ => 0) t

theorem active (S : Scheme) (A : MatZ S d) (i j : Vec S.n d) :
    expanded S A (S.cell i j)=A i j := by
  have inj : Function.Injective (fun ij : Vec S.n d × Vec S.n d => S.cell ij.1 ij.2) := by
    intro x y eq
    exact Prod.ext (S.cell_inj eq).1 (S.cell_inj eq).2
  exact inj.extend_apply (fun ij => A ij.1 ij.2) (fun _ => 0) (i,j)

theorem inactive (S : Scheme) (A : MatZ S d) (t : Vec S.R d) (ht : ¬ ∃ i j, S.cell i j=t) :
    expanded S A t=0 := by
  unfold expanded
  rw [Function.extend_apply' _ _ _ (fun ⟨x,e⟩ => ht ⟨x.1,x.2,e⟩)]

theorem Full.read (h : Full s S p a A) (t : Vec S.R d) :
    Code s p (a+address t*p) (expanded S A t) := by
  by_cases ht : ∃ i j, S.cell i j=t
  · obtain ⟨i,j,rfl⟩ := ht
    rw [active]; exact h.1 i j
  · rw [inactive _ _ _ ht]; exact h.2 t ht

theorem full_of_read (h : ∀ t, Code s p (a+address t*p) (expanded S A t)) : Full s S p a A := by
  refine ⟨fun i j => ?_,fun t ht => ?_⟩
  · simpa only [active] using h (S.cell i j)
  · simpa only [inactive _ _ _ ht] using h t

theorem Full.move (h : Full s S p a A) (mem : ∀ j, a ≤ j → j < a+S.R^d*p → z.mem j=s.mem j) :
    Full z S p a A := by
  apply full_of_read
  intro t i hi
  have h₀ := Nat.mul_le_mul_right p (address_lt t)
  rw [Nat.succ_mul] at h₀
  exact (mem _ (by omega) (by omega)).trans (h.read t i hi)

theorem res_dot (S : Scheme) (p : ℕ) (A B : MatZ S d) (i j : Vec S.n d) :
    S.dot (fun t => res p (expanded S A t)) (fun t => res p (expanded S B t)) i j % 2^p =
      res p ((A*B) i j) := by
  rw [←res_cast]
  apply res_eq
  simp only [Scheme.dot,active,Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]
  have modular (s : Finset (Vec S.n d)) :
      (∑ k ∈ s, (res p (A i k) : ℤ) * (res p (B k j) : ℤ)) ≡
      (∑ k ∈ s, A i k * B k j) [ZMOD (2:ℤ)^p] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s h ih =>
      rw [sum_insert h,sum_insert h]
      exact ((res_mod _ _).mul (res_mod _ _)).add ih
  exact modular _

set_option maxHeartbeats 900000 in
theorem product_correct {cmd : Cmd} (spec : MatSpec S K cmd) (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (h : Enough S K d m (radix P n))
    (ha : a+S.R^d*K^m≤u) (hb : b+S.R^d*K^m≤u) (ho : o+S.R^d*(2*K^m)≤u)
    (room : u+workspace S K d m < radix P n)
    (base : Base n s) (rd : s.reg 52=d) (rm : s.reg 53=m) (ru : s.reg 60=u)
    (ra : s.reg 65=a) (rb : s.reg 66=b) (ro : s.reg 67=o)
    (rp : s.reg 72=K^m) (rl : s.reg 73=S.R^d*K^m) (rs : s.reg 74=o)
    (arr : Full s S (K^m) a A) (brr : Full s S (K^m) b B) :
    ∃ t ≤ productCost S K d m, ∃ z, Exec P X Y tape (product cmd) s t z ∧ Stable s z 71 ∧
      (∀ k, k<u ∨ u+workspace S K d m≤k → (k<o ∨ o+S.R^d*(2*K^m)≤k) → z.mem k=s.mem k) ∧
      Full z S (K^m) o (A*B) := by
  let p := K^m
  let len := S.R^d*p
  let x := fun t => res p (expanded S A t)
  let y := fun t => res p (expanded S B t)
  obtain ⟨t,ht,w,ew,sw,fw,main,unused⟩ :=
    spec P X Y tape s x y h.hk h.hd h.hm h.size h.room h.extra ha hb ho room base rd rm ru ra rb ro
      (fun _ => res_lt _ _) (fun _ => res_lt _ _) (arr.read) (brr.read)
  have hp : 0<p := Nat.pow_pos (by have := h.hk; omega)
  have hl : 0<len := by
    have := S.hn
    have := S.width
    have : 0<S.R := (Nat.mul_pos (by omega : 0<S.n) (by omega : 0<S.n)).trans_le S.width
    unfold len; positivity
  have size : o+2*len≤u := by rw [show 2*len=S.R^d*(2*K^m) by unfold len p; ring]; exact ho
  have big : 1<radix P n := by omega
  obtain ⟨z,ez,sz,fz,copy⟩ := pack_correct P X Y (dropTape tape t) w (FM.base_keep base sw)
    hl (by omega) ((sw 72 (by decide)).trans rp) ((sw 73 (by decide)).trans rl)
    ((sw 74 (by decide)).trans rs)
  have bound (i : Vec S.R d) : (address i+1)*p≤len := Nat.mul_le_mul_right _ (address_lt i)
  refine ⟨_,Nat.add_le_add_right ht _,z,.seq ew ez,fun i hi => (sz i (by omega)).trans (sw i hi),
    ?_,?_,?_⟩
  · intro k hk sep
    rw [show S.R^d*(2*K^m)=2*len by unfold len p; ring] at sep
    exact (fz _ (by omega)).trans (fw k hk (by rwa [show S.R^d*(2*K^m)=2*len by unfold len p; ring]))
  · intro i j
    apply copy.code big hp (bound _)
    intro r hr
    rw [main i j r (by change r < K^m at hr; omega),←res_dot]
    have dv : 2^r*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hr
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv]
  · intro i hi
    apply copy.code big hp (bound _)
    intro r hr
    rw [unused i hi r (by change r < K^m at hr; omega)]
    simp [res]

end XYSort.RAM.FP
end

-- Solutions.SignedRect
section
namespace XYSort.RAM.FP
open XYSort.Fast MS
def RectFits (x y p a r c N : ℕ) :=
  ∀ (i : Fin x) (j : Fin y), a+i.val*r+j.val*c+p<N

def RectApart (x y p a r c b m : ℕ) :=
  ∀ (i : Fin x) (j : Fin y), Apart (a+i.val*r+j.val*c) p b m

def RectFrame (s z : Data) (x y p a r c : ℕ) :=
  ∀ k, (∀ (i : Fin x) (j : Fin y), k<a+i.val*r+j.val*c ∨ a+i.val*r+j.val*c+p≤k) →
    z.mem k=s.mem k

def pad {x y : ℕ} (S : Scheme) (d : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) : MatZ S d :=
  Matrix.of fun i j => if hi : address i < x then
    if hj : address j < y then A ⟨_,hi⟩ ⟨_,hj⟩ else 0 else 0

structure RectArgs (s : Data) (S : Scheme) (d x y p a r c b : ℕ) : Prop where
  r52 : s.reg 52=d
  r53 : s.reg 53=S.R^d*p
  r54 : s.reg 54=x
  r55 : s.reg 55=y
  r56 : s.reg 56=a
  r57 : s.reg 57=r
  r58 : s.reg 58=c
  r59 : s.reg 59=b
  r72 : s.reg 72=p

structure RectRoom (S : Scheme) (d x y p a r c b N : ℕ) : Prop where
  hd : 0<d
  hx : 0<x
  hy : 0<y
  hp : 0<p
  xb : x≤S.n^d
  yb : y≤S.n^d
  rect : RectFits x y p a r c N
  full : b+S.R^d*p<N
  apart : RectApart x y p a r c b (S.R^d*p)

end XYSort.RAM.FP
end

-- Solutions.SignedGrid
section
namespace XYSort.RAM.FP
open MS
namespace Grid
variable {x y n : ℕ} {s z : Data}
abbrev Frame (g : Grid) (s z : Data) (x y p : ℕ) := RectFrame s z x y p g.a g.r g.c

end Grid
namespace Update
end Update
end XYSort.RAM.FP
end

-- Solutions.SignedRectIndex
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {x y z p d a b r c N : ℕ} {s w : Data}
def coord {m : ℕ} (h : x≤m^d) (i : Fin x) : Vec m d :=
  finFunctionFinEquiv.symm ⟨i.val,i.isLt.trans_le h⟩

@[simp] theorem coord_address {m : ℕ} (h : x≤m^d) (i : Fin x) :
    address (coord h i)=i.val := addr_eq _

theorem coord_inj {m : ℕ} (h : x≤m^d) : Function.Injective (coord h) :=
  fun i j eq => Fin.ext (by rw [←coord_address h i,←coord_address h j,eq])

@[simp] theorem pad_apply (S : Scheme) (hx : x≤S.n^d) (hy : y≤S.n^d)
    (A : Matrix (Fin x) (Fin y) ℤ) (i : Fin x) (j : Fin y) :
    pad S d A (coord hx i) (coord hy j) = A i j := by
  simp [pad]

theorem pad_mul (S : Scheme) (hy : y≤S.n^d)
    (A : Matrix (Fin x) (Fin y) ℤ) (B : Matrix (Fin y) (Fin z) ℤ) :
    pad S d A * pad S d B = pad S d (A*B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : address i < x
  · by_cases hj : address j < z
    · simp only [pad,Matrix.of_apply,dif_pos hi,dif_pos hj,Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective (coord hy) (coord_inj hy)
      · intro k hk
        have ne : ¬address k < y := fun h => hk ⟨⟨_,h⟩,addr_inj (coord_address hy ⟨_,h⟩)⟩
        simp [ne]
      · intro k; simp
    · simp [pad,hj]
  · simp [pad,hi]

theorem RectArgs.keep {k : ℕ} (args : RectArgs s S d x y p a r c b)
    (st : Stable s w k) (hk : k≤49) : RectArgs w S d x y p a r c b := by
  cases args
  constructor <;> rw [st _ (by omega)] <;> assumption

abbrev Loc (x y p : ℕ) := (Fin x × Fin y) × Fin p

def flat (x y p : ℕ) : Loc x y p ≃ Fin (x*y*p) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def rectAddr (a r c : ℕ) (t : Loc x y p) := a+t.1.1.val*r+t.1.2.val*c+t.2.val

def fullAddr (S : Scheme) (hx : x≤S.n^d) (hy : y≤S.n^d) (b : ℕ) (t : Loc x y p) :=
  b+address (S.cell (coord hx t.1.1) (coord hy t.1.2))*p+t.2.val

theorem fullAddr_inj (S : Scheme) (hx : x≤S.n^d) (hy : y≤S.n^d) (b p : ℕ) :
    Function.Injective (fullAddr (p:=p) S hx hy b) := by
  intro t u eq
  unfold fullAddr at eq
  have hp : 0<p := by omega
  have div {l i : ℕ} (hi : i<p) : (l*p+i)/p=l := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hi,zero_add]
  rw [Nat.add_assoc,Nat.add_assoc b] at eq
  have eq' := congrArg (· / p) (Nat.add_left_cancel eq)
  rw [div t.2.isLt,div u.2.isLt] at eq'
  obtain ⟨hi,hj⟩ := S.cell_inj (addr_inj eq')
  rw [eq'] at eq
  exact Prod.ext (Prod.ext (coord_inj hx hi) (coord_inj hy hj))
    (Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel eq)))

theorem RectFree.inj (h : RectFree x y p a r c) :
    Function.Injective (rectAddr (x:=x) (y:=y) (p:=p) a r c) := by
  intro t u eq
  unfold rectAddr at eq
  have e : t.1=u.1 := by
    by_contra ne
    have sep := h t.1.1 t.1.2 u.1.1 u.1.2 ne
    unfold Apart at sep
    omega
  rw [e] at eq
  exact Prod.ext e (Fin.ext (Nat.add_left_cancel eq))

theorem fullAddr_range (S : Scheme) (hx : x≤S.n^d) (hy : y≤S.n^d) (b : ℕ) (t : Loc x y p) :
    b≤fullAddr S hx hy b t ∧ fullAddr S hx hy b t < b+S.R^d*p := by
  have le := Nat.mul_le_mul_right p (address_lt (S.cell (coord hx t.1.1) (coord hy t.1.2)))
  rw [Nat.succ_mul] at le
  unfold fullAddr
  omega

theorem RectRoom.separate (h : RectRoom S d x y p a r c b N) (t u : Loc x y p) :
    rectAddr a r c t ≠ fullAddr S h.xb h.yb b u := by
  have sep := h.apart t.1.1 t.1.2
  have := fullAddr_range S h.xb h.yb b u
  unfold Apart at sep
  unfold rectAddr
  omega

theorem RectRoom.sizes (h : RectRoom S d x y p a r c b N) :
    0<x*y*p ∧ x*y*p ≤ S.R^d*p ∧ S.R^d < N ∧ S.n^d ≤ S.R^d ∧ d+1 < N := by
  have hn : 2≤S.n := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  have fit := (Nat.le_mul_of_pos_right _ h.hp).trans_lt
    ((Nat.le_add_left _ _).trans_lt h.full)
  have dlt : d<S.R^d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  refine ⟨Nat.mul_pos (Nat.mul_pos h.hx h.hy) h.hp,Nat.mul_le_mul_right _ ?_,
    fit,Nat.pow_le_pow_left nr _,by omega⟩
  exact (Nat.mul_le_mul h.xb h.yb).trans (by rw [←mul_pow]; exact Nat.pow_le_pow_left S.width _)

end XYSort.RAM.FP
end

-- Solutions.SignedRectDigit
section
namespace XYSort.RAM.FP
open XYSort.Fast FM MS Finset
def zipTime (d : ℕ) := 6+((10+3)*d+2)

variable {n d : ℕ} {S : Scheme}
private def dg (S : Scheme) (i j l : ℕ) :=
  j/S.n^l%S.n+S.n*(i/S.n^l%S.n)

private def partialAddr (S : Scheme) (i j k : ℕ) :=
  ∑ l ∈ range k, dg S i j l*S.R^l

private theorem partial_full (S : Scheme) (i j : Vec S.n d) :
    partialAddr S (address i) (address j) d = address (S.cell i j) := by
  rw [partialAddr,← Fin.sum_univ_eq_sum_range (fun l => dg S (address i) (address j) l*S.R^l)]
  simp only [dg,address_digit]
  rw [address,finFunctionFinEquiv_apply]
  rfl

private theorem partial_next (S : Scheme) (i j k : ℕ) :
    partialAddr S i j (k+1) = partialAddr S i j k + dg S i j k*S.R^k := sum_range_succ _ _

private theorem partial_lt (S : Scheme) (i j k : ℕ) :
    partialAddr S i j k < S.R^k := by
  induction k with
  | zero => simp [partialAddr]
  | succ k ih =>
    have pos : 0<S.n := by have := S.hn; omega
    have digit : dg S i j k<S.R := by
      apply lt_of_lt_of_le _ S.width
      have := Nat.mod_lt (j/S.n^k) pos
      have hh := Nat.mul_le_mul_left S.n (Nat.mod_lt (i/S.n^k) pos)
      rw [Nat.mul_succ] at hh
      unfold dg
      omega
    have le := Nat.mul_le_mul_right (S.R^k) digit
    rw [Nat.succ_mul] at le
    rw [partial_next,pow_succ']
    omega

set_option maxHeartbeats 900000 in
theorem zip_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (S : Scheme) (i j : Vec S.n d)
    (hd : 0<d) (fit : S.R^d<radix P n) (base : Base n s)
    (ri : s.reg 20=address i) (rj : s.reg 21=address j) (rd : s.reg 52=d) :
    ∃ z, Exec P X Y tape (zipCmd S) s (zipTime d) z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=address (S.cell i j) := by
  let x := address i
  let y := address j
  have hn := S.hn
  have nr : S.n≤S.R := (Nat.le_mul_of_pos_left _ (by omega)).trans S.width
  have rf := (Nat.le_self_pow hd.ne' S.R).trans_lt fit
  have nf := nr.trans_lt rf
  have one : 1<radix P n := by omega
  have size := (Nat.pow_le_pow_left nr d).trans_lt fit
  have fx : x<radix P n := (address_lt i).trans size
  have fy : y<radix P n := (address_lt j).trans size
  have fd := (Nat.lt_two_pow_self (n:=d)).trans_le (Nat.pow_le_pow_left (by omega : 2≤S.R) _)
  let I := fun (k : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=partialAddr S x y k ∧ w.reg 4=S.n^k ∧
    w.reg 5=S.R^k ∧ w.reg 6=S.n ∧ w.reg 7=S.R
  let a := calculate P X Y tape s (zipInit S)
  have ea : Exec P X Y tape (straight (zipInit S)) s 6 a := straight_exec P X Y _ _ _
  have sa : Stable s a 19 := by
    intro l hl
    simp only [a,zipInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,
      show l≠6 by omega,show l≠7 by omega]
  have start : I 0 a := by
    refine ⟨rfl,sa,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [a,zipInit,calculate,Prim.eval,Data.write,partialAddr,
        Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt rf]
  have step (k : ℕ) (hk : k<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 3=1+k) (stop : w.reg 52=1+d-1) (unit : w.reg 1=1) (inv : I k w) :
      ∃ v, Exec P X Y τ (straight zipStep) w 10 v ∧
        v.reg 3=1+k ∧ v.reg 52=1+d-1 ∧ v.reg 1=1 ∧
        I (k+1) (v.write (radix P n) 3 (1+k+1)) := by
    obtain ⟨mw,sw,w2,w4,w5,w6,w7⟩ := inv
    let v := calculate P X Y τ w zipStep
    have ev : Exec P X Y τ (straight zipStep) w 10 v := straight_exec P X Y _ _ _
    have sv (l : ℕ) (hl : l≠2 ∧ l≠4 ∧ l≠5 ∧ l≠8 ∧ l≠10) : v.reg l=w.reg l := by
      simp only [v,zipStep,calculate,Prim.eval,Data.write,if_false,hl.1,hl.2.1,
        hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2]
    have qx := (Nat.div_le_self x (S.n^k)).trans_lt fx
    have qy := (Nat.div_le_self y (S.n^k)).trans_lt fy
    have dx := (Nat.mod_le (x/S.n^k) S.n).trans_lt qx
    have dy := (Nat.mod_le (y/S.n^k) S.n).trans_lt qy
    have np : S.n^(k+1)<radix P n := (Nat.pow_le_pow_right (by omega) hk).trans_lt size
    have rp : S.R^(k+1)<radix P n := (Nat.pow_le_pow_right (by omega) hk).trans_lt fit
    have sum := (partial_lt S x y (k+1)).trans rp
    rw [partial_next] at sum
    have mul : dg S x y k*S.R^k < radix P n := by omega
    have digit := (Nat.le_mul_of_pos_right (dg S x y k)
      (Nat.pow_pos (n:=k) (by omega : 0<S.R))).trans_lt mul
    unfold dg at digit mul sum
    have prod : S.n*(x/S.n^k%S.n)<radix P n := by omega
    have rx : w.reg 20=x := (sw 20 (by decide)).trans ri
    have ry : w.reg 21=y := (sw 21 (by decide)).trans rj
    rw [pow_succ] at np rp
    have vals : v.reg 2=partialAddr S x y (k+1) ∧ v.reg 4=S.n^(k+1) ∧ v.reg 5=S.R^(k+1) := by
      simp (config := {decide := true}) only [v,zipStep,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w4,w5,w6,w7,rx,ry,Nat.mod_eq_of_lt qx,Nat.mod_eq_of_lt qy,
        Nat.mod_eq_of_lt dx,Nat.mod_eq_of_lt dy,Nat.mod_eq_of_lt prod,Nat.mod_eq_of_lt digit,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt sum,Nat.mod_eq_of_lt np,Nat.mod_eq_of_lt rp,
        partial_next,dg,pow_succ,and_self]
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,mw,?_,vals.1,vals.2.1,vals.2.2,
      (sv _ (by decide)).trans w6,(sv _ (by decide)).trans w7⟩
    intro l hl
    exact (show (v.write (radix P n) 3 (1+k+1)).reg l=v.reg l from if_neg (by omega)).trans
      ((sv l (by omega)).trans (sw l hl))
  obtain ⟨z,ez,_,_,_,mz,sz,z2,_⟩ := exec_range (base:=1) (m:=d) (cur:=3) (last:=52) (one:=1)
    P X Y (dropTape tape 6) a (straight zipStep) I 10 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sa 52 (by decide)).trans (by omega))
    ((sa 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ea ez,mz,sz,z2.trans (partial_full S i j)⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRectMove
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def moveTime (d : ℕ) := 4+(zipTime d+(8+2))

private theorem locate (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (t : Loc x y p)
    (cur : s.reg 43=(flat x y p t).val) :
    ∃ z, Exec P X Y tape (straight rectLocOps) s 4 z ∧ z.mem=s.mem ∧ Stable s z 39 ∧
      z.reg 20=t.1.1.val ∧ z.reg 21=t.1.2.val ∧ z.reg 22=t.2.val := by
  let k := (flat x y p t).val
  have fk := (flat x y p t).isLt.trans_le h.sizes.2.1
  have big : k<radix P n := fk.trans ((Nat.le_add_left _ _).trans_lt h.full)
  have div := (Nat.div_le_self k p).trans_lt big
  have rem := (Nat.mod_le k p).trans_lt big
  have row := (Nat.div_le_self (k/p) y).trans_lt div
  have col := (Nat.mod_le (k/p) y).trans_lt div
  have i : k/p/y=t.1.1.val :=
    congrArg (fun u : Loc x y p => u.1.1.val) ((flat x y p).symm_apply_apply t)
  have j : k/p%y=t.1.2.val :=
    congrArg (fun u : Loc x y p => u.1.2.val) ((flat x y p).symm_apply_apply t)
  have l : k%p=t.2.val :=
    congrArg (fun u : Loc x y p => u.2.val) ((flat x y p).symm_apply_apply t)
  change s.reg 43=k at cur
  refine ⟨_,straight_exec P X Y rectLocOps tape s,rfl,?_,?_⟩
  · intro u hu
    simp only [rectLocOps,calculate,Prim.eval,Data.write,if_false,show u≠20 by omega,
      show u≠21 by omega,show u≠22 by omega]
  · simp (config := {decide := true}) only [rectLocOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,args.r55,args.r72,Nat.mod_eq_of_lt div,Nat.mod_eq_of_lt rem,
      Nat.mod_eq_of_lt row,Nat.mod_eq_of_lt col]
    exact ⟨i,j,l⟩

private theorem addresses (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (t : Loc x y p)
    (r20 : s.reg 20=t.1.1.val) (r21 : s.reg 21=t.1.2.val) (r22 : s.reg 22=t.2.val)
    (r2 : s.reg 2=address (S.cell (coord h.xb t.1.1) (coord h.yb t.1.2))) :
    ∃ z, Exec P X Y tape (straight rectAddrOps) s 8 z ∧ z.mem=s.mem ∧ Stable s z 39 ∧
      z.reg 23=rectAddr a r c t ∧ z.reg 24=fullAddr S h.xb h.yb b t := by
  have lo := h.rect t.1.1 t.1.2
  have hi := (fullAddr_range S h.xb h.yb b t).2.trans h.full
  unfold fullAddr at hi
  let u := address (S.cell (coord h.xb t.1.1) (coord h.yb t.1.2))
  change b+u*p+t.2.val < radix P n at hi
  change s.reg 2=u at r2
  refine ⟨_,straight_exec P X Y rectAddrOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [rectAddrOps,calculate,Prim.eval,Data.write,if_false,show j≠23 by omega,
      show j≠24 by omega]
  · change _=a+t.1.1.val*r+t.1.2.val*c+t.2.val ∧ _=b+u*p+t.2.val
    simp (config := {decide := true}) only [rectAddrOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r2,r20,r21,r22,args.r56,args.r57,args.r58,args.r59,args.r72,
      Nat.mod_eq_of_lt (show t.1.1.val*r<radix P n by omega),
      Nat.mod_eq_of_lt (show a+t.1.1.val*r<radix P n by omega),
      Nat.mod_eq_of_lt (show t.1.2.val*c<radix P n by omega),
      Nat.mod_eq_of_lt (show a+t.1.1.val*r+t.1.2.val*c<radix P n by omega),
      Nat.mod_eq_of_lt (show a+t.1.1.val*r+t.1.2.val*c+t.2.val<radix P n by omega),
      Nat.mod_eq_of_lt (show u*p<radix P n by omega),
      Nat.mod_eq_of_lt (show b+u*p<radix P n by omega),Nat.mod_eq_of_lt hi,and_self]

theorem rectMove_correct (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (rev : Bool) (t : Loc x y p)
    (cur : s.reg 43=(flat x y p t).val) :
    let src := if rev then fullAddr S h.xb h.yb b t else rectAddr a r c t
    let dst := if rev then rectAddr a r c t else fullAddr S h.xb h.yb b t
    ∃ z, Exec P X Y tape (rectMove S rev) s (moveTime d) z ∧ Stable s z 39 ∧
      ∀ k, z.mem k=if k=dst then s.mem src % radix P n else s.mem k := by
  obtain ⟨w,e₁,m₁,s₁,w20,w21,w22⟩ := locate P X Y tape s args h t cur
  let t₁ := dropTape tape 4
  obtain ⟨v,e₂,m₂,s₂,v2⟩ := zip_correct P X Y t₁ w S (coord h.xb t.1.1)
    (coord h.yb t.1.2) h.hd h.sizes.2.2.1 (base_keep base s₁) (by rw [coord_address,w20])
    (by rw [coord_address,w21]) ((s₁ _ (by decide)).trans args.r52)
  let t₂ := dropTape t₁ (zipTime d)
  have sv : Stable s v 39 := fun i hi => (s₂ i (by omega)).trans (s₁ i hi)
  obtain ⟨u,e₃,m₃,s₃,u23,u24⟩ := addresses P X Y t₂ v (args.keep sv (by decide)) h t
    ((s₂ _ (by decide)).trans w20) ((s₂ _ (by decide)).trans w21)
    ((s₂ _ (by decide)).trans w22) v2
  refine ⟨_,.seq e₁ (.seq e₂ (.seq e₃ (straight_exec P X Y (rectSend rev) _ _))),?_,?_⟩
  · intro i hi
    simp only [rectSend,calculate,Prim.eval,Data.store,Data.write,if_false,show i≠25 by omega,
      s₃ i hi,sv i hi]
  · intro k
    cases rev <;>
      simp (config := {decide := true}) only [rectSend,calculate,Prim.eval,Data.store,Data.write,
        if_true,if_false,u23,u24,m₃,m₂,m₁]

end XYSort.RAM.FP
end

-- Solutions.SignedRectLoop
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def rectTime (d x y p : ℕ) := 4+((moveTime d+3)*(x*y*p)+2)

def clearTime (S : Scheme) (d p : ℕ) := 2+(5*(S.R^d*p)+3)

theorem clearFull_correct (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) :
    ∃ z, Exec P X Y tape clearFull s (clearTime S d p) z ∧ Stable s z 49 ∧
      Frame s z b (S.R^d*p) ∧ ∀ j<S.R^d*p, z.mem (b+j)=0 := by
  let u := calculate P X Y tape s clearInit
  have eu : Exec P X Y tape (straight clearInit) s 2 u := straight_exec P X Y _ _ _
  have su : Stable s u 49 := by
    intro j hj
    simp only [u,clearInit,calculate,Prim.eval,Data.write,if_false,show j≠23 by omega,
      show j≠29 by omega]
  have fit := h.full
  have u23 : u.reg 23=b := by
    simp [u,clearInit,calculate,Prim.eval,Data.write,Op.eval,args.r59,base.2.2,
      Nat.mod_eq_of_lt (show b<radix P n by omega)]
  have u29 : u.reg 29=S.R^d*p := by
    simp [u,clearInit,calculate,Prim.eval,Data.write,Op.eval,args.r53,base.2.2,
      Nat.mod_eq_of_lt (show S.R^d*p<radix P n by omega)]
  obtain ⟨z,ez,sz,fz,out⟩ := empty_correct P X Y (dropTape tape 2) u
    (base_keep base su) u23 u29 fit
  exact ⟨z,.seq eu ez,fun j hj => (sz j (by omega)).trans (su j hj),fz,out⟩

set_option maxHeartbeats 900000 in
theorem rectLoop_correct (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (rev : Bool)
    (src dst : Loc x y p → ℕ)
    (es : ∀ t, src t=if rev then fullAddr S h.xb h.yb b t else rectAddr a r c t)
    (ed : ∀ t, dst t=if rev then rectAddr a r c t else fullAddr S h.xb h.yb b t)
    (inj : Function.Injective dst) (sep : ∀ t u, src t≠dst u) :
    ∃ z, Exec P X Y tape (rectLoop S rev) s (rectTime d x y p) z ∧ Stable s z 49 ∧
      (∀ k, (∀ t, k≠dst t) → z.mem k=s.mem k) ∧
      (∀ t, z.mem (dst t)=s.mem (src t) % radix P n) := by
  have pos := h.sizes.1
  have big := h.sizes.2.1.trans_lt ((Nat.le_add_left _ _).trans_lt h.full)
  have fxy := (Nat.le_mul_of_pos_right (x*y) h.hp).trans_lt big
  let u := calculate P X Y tape s rectInit
  have eu : Exec P X Y tape (straight rectInit) s 4 u := straight_exec P X Y _ _ _
  have su : Stable s u 49 := by
    intro j hj
    simp only [u,rectInit,calculate,Prim.eval,Data.write,if_false,show j≠43 by omega,
      show j≠44 by omega]
  have u40 : u.reg 43=0 := by simp [u,rectInit,calculate,Prim.eval,Data.write]
  have u41 : u.reg 44=0+x*y*p-1 := by
    simp (config := {decide := true}) only [u,rectInit,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,args.r54,args.r55,args.r72,base.2.1,Nat.mod_eq_of_lt fxy,
      Nat.mod_eq_of_lt big,show x*y*p+radix P n-1=x*y*p-1+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show x*y*p-1<radix P n by omega),zero_add]
  let f := flat x y p
  let I := fun (i : ℕ) (w : Data) =>
    Stable s w 49 ∧ (∀ k, (∀ t, (f t).val < i → k≠dst t) → w.mem k=s.mem k) ∧
    (∀ t, (f t).val < i → w.mem (dst t)=s.mem (src t) % radix P n)
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hh => absurd hh (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<x*y*p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 43=0+i) (stop : w.reg 44=0+x*y*p-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ v, Exec P X Y τ (rectMove S rev) w (moveTime d) v ∧
        v.reg 43=0+i ∧ v.reg 44=0+x*y*p-1 ∧ v.reg 1=1 ∧
        I (i+1) (v.write (radix P n) 43 (0+i+1)) := by
    obtain ⟨sw,fw,out⟩ := inv
    let t := f.symm ⟨i,hi⟩
    have ft : (f t).val=i := by unfold t; rw [Equiv.apply_symm_apply]
    obtain ⟨v,ev,sv,mem⟩ := rectMove_correct P X Y τ w (base_keep base sw)
      (args.keep sw le_rfl) h rev t (cur.trans (by rw [zero_add]; exact ft.symm))
    have mv (k : ℕ) : v.mem k=if k=dst t then s.mem (src t) % radix P n else w.mem k := by
      rw [mem,←ed,←es,fw _ (fun y _ => sep t y)]
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      exact (show (v.write (radix P n) 43 (0+i+1)).reg j=v.reg j from if_neg (by omega)).trans
        ((sv j (by omega)).trans (sw j hj))
    · intro k hk
      change v.mem k=_
      rw [mv,if_neg (hk t (by omega)),fw _ (fun l hl => hk l (by omega))]
    · intro l hl
      change v.mem (dst l)=_
      rw [mv]
      split
      next eq => rw [inj eq]
      next ne =>
        have ne' : (f l).val≠i := fun e => ne (congrArg dst (f.injective (Fin.ext (e.trans ft.symm))))
        exact out l (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,out⟩ := exec_range (base:=0) (m:=x*y*p) (cur:=43) (last:=44)
    (one:=1) P X Y (dropTape tape 4) u (rectMove S rev) I (moveTime d) (by decide)
    (by decide) (by omega) (by omega) u40 u41 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fun k hk => fz k (fun t _ => hk t),fun t => out t (f t).isLt⟩

theorem rectTime_bound {N : ℕ} (h : RectRoom S d x y p a r c b N) :
    clearTime S d p + rectTime d x y p ≤ rectCost S d p := by
  obtain ⟨pos,le,_⟩ := h.sizes
  have dlo := Nat.mul_le_mul_left d le
  unfold clearTime rectTime moveTime zipTime rectCost
  ring_nf at pos le dlo ⊢
  omega

end XYSort.RAM.FP
end

-- Solutions.SignedRectCopy
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : MatZ S d}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem addr_split {i j : Vec S.R d} {l m : ℕ} (hl : l<p) (hm : m<p)
    (eq : b+address i*p+l=b+address j*p+m) : i=j := by
  have hp : 0<p := by omega
  have div {v k : ℕ} (hk : k<p) : (v*p+k)/p=v := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hk,zero_add]
  rw [Nat.add_assoc,Nat.add_assoc b] at eq
  have hh := congrArg (· / p) (Nat.add_left_cancel eq)
  rw [div hl,div hm] at hh
  exact addr_inj hh

private theorem zero_other (S : Scheme) (hx : x≤S.n^d) (hy : y≤S.n^d)
    (A : Matrix (Fin x) (Fin y) ℤ) (t : Vec S.R d)
    (ne : ¬∃ i j, S.cell (coord hx i) (coord hy j)=t) :
    expanded S (pad S d A) t = 0 := by
  by_cases activeCell : ∃ i j, S.cell i j=t
  · obtain ⟨i,j,rfl⟩ := activeCell
    rw [active,pad,Matrix.of_apply]
    split
    next hi =>
      split
      next hj =>
        have ie : coord hx ⟨_,hi⟩=i := addr_inj (coord_address _ _)
        have je : coord hy ⟨_,hj⟩=j := addr_inj (coord_address _ _)
        exact False.elim (ne ⟨⟨_,hi⟩,⟨_,hj⟩,by rw [ie,je]⟩)
      rfl
    rfl
  · exact inactive _ _ _ activeCell

theorem toFull_correct (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (arr : Rect s p a r c A) :
    ∃ t≤rectCost S d p, ∃ z, Exec P X Y tape (toFull S) s t z ∧ Stable s z 49 ∧
      Frame s z b (S.R^d*p) ∧ Full z S p b (pad S d A) := by
  obtain ⟨v,ev,sv,fv,zv⟩ := clearFull_correct P X Y tape s base args h
  obtain ⟨z,ez,sz,fz,out⟩ := rectLoop_correct P X Y (dropTape tape (clearTime S d p)) v
    (base_keep base sv) (args.keep sv le_rfl) h false (rectAddr a r c) (fullAddr S h.xb h.yb b)
    (fun _ => rfl) (fun _ => rfl) (fullAddr_inj S _ _ _ _) h.separate
  refine ⟨_,rectTime_bound h,z,.seq ev ez,fun j hj => (sz j hj).trans (sv j hj),?_,?_⟩
  · intro k hk
    apply (fz k _).trans (fv k hk)
    intro t
    have := fullAddr_range S h.xb h.yb b t
    omega
  · apply full_of_read
    intro t
    by_cases activeCell : ∃ i j, S.cell (coord h.xb i) (coord h.yb j)=t
    · obtain ⟨i,j,rfl⟩ := activeCell
      rw [active,pad_apply]
      intro l hl
      have sep := h.apart i j
      unfold Apart at sep
      have big : 1<radix P n := by have := h.sizes.2.2.2.2; omega
      have read := out ((i,j),⟨l,hl⟩)
      change z.mem (b+address (S.cell (coord h.xb i) (coord h.yb j))*p+l) =
        v.mem (a+i.val*r+j.val*c+l)%radix P n at read
      rw [read,fv _ (by omega),arr i j l hl,Nat.mod_eq_of_lt (by omega : res p (A i j)/2^l%2<radix P n)]
    · rw [zero_other S h.xb h.yb A t activeCell]
      intro l hl
      have skip (u : Loc x y p) : b+address t*p+l ≠ fullAddr S h.xb h.yb b u := by
        intro eq
        exact activeCell ⟨u.1.1,u.1.2,(addr_split (S:=S) hl u.2.isLt eq).symm⟩
      have le := Nat.mul_le_mul_right p (address_lt t)
      rw [Nat.succ_mul] at le
      rw [fz _ skip,Nat.add_assoc,zv _ (by omega)]
      simp [res]

theorem fromFull_of (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (free : RectFree x y p a r c)
    (arr : Full s S p b B) (val : ∀ i j, B (coord h.xb i) (coord h.yb j) = A i j) :
    ∃ t≤rectCost S d p, ∃ z, Exec P X Y tape (fromFull S) s t z ∧ Stable s z 49 ∧
      RectFrame s z x y p a r c ∧ Rect z p a r c A := by
  obtain ⟨z,ez,sz,fz,out⟩ := rectLoop_correct P X Y tape s base args h true
    (fullAddr S h.xb h.yb b) (rectAddr a r c) (fun _ => rfl) (fun _ => rfl) free.inj
    (fun t u => (h.separate u t).symm)
  refine ⟨_,(Nat.le_add_left _ _).trans (rectTime_bound h),z,ez,sz,?_,?_⟩
  · intro k hk
    apply fz
    intro t
    have := hk t.1.1 t.1.2
    unfold rectAddr
    omega
  · intro i j l hl
    have big : 1<radix P n := by have := h.sizes.2.2.2.2; omega
    have read := out ((i,j),⟨l,hl⟩)
    change z.mem (a+i.val*r+j.val*c+l) =
      s.mem (b+address (S.cell (coord h.xb i) (coord h.yb j))*p+l)%radix P n at read
    rw [read,arr.1 _ _ l hl,val,Nat.mod_eq_of_lt (by omega : res p (A i j)/2^l%2<radix P n)]

theorem fromFull_correct (base : Base n s) (args : RectArgs s S d x y p a r c b)
    (h : RectRoom S d x y p a r c b (radix P n)) (free : RectFree x y p a r c)
    (arr : Full s S p b (pad S d A)) :
    ∃ t≤rectCost S d p, ∃ z, Exec P X Y tape (fromFull S) s t z ∧ Stable s z 49 ∧
      RectFrame s z x y p a r c ∧ Rect z p a r c A :=
  fromFull_of P X Y tape s base args h free arr (pad_apply S h.xb h.yb A)

end XYSort.RAM.FP
namespace XYSort.RAM.FP
end XYSort.RAM.FP
end

-- Solutions.FastMatPower
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem setPower_run (b i j d : ℕ) (hi : 50≤ i) (hj : 50≤j) (diff : i≠j)
    (hb : 0<b) (hd : 0<d) (fd : d+1<radix P n) (fb : b^d<radix P n)
    (base : Base n s) (val : s.reg i=d) :
    ∃ z, Exec P X Y tape (setPower b i j) s (3+((1+3)*d+2)) z ∧ z.mem=s.mem ∧
      (∀ l, l≠2 → l≠3 → l≠j → z.reg l=s.reg l) ∧ z.reg j=b^d := by
  have cap : 1 < radix P n := by omega
  have fit := (Nat.le_self_pow hd.ne' _).trans_lt fb
  let I (k : ℕ) (v : Data) := v.mem=s.mem ∧
    (∀ l, l≠2 → l≠3 → l≠j → v.reg l=s.reg l) ∧ v.reg j=b^k ∧ v.reg 3=b
  let y := calculate P X Y tape s [.const 2 1,.const 3 b,.const j 1]
  have init : I 0 y := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro l l2 l3 lj; simp only [y,calculate,Prim.eval,Data.write,if_neg l2,if_neg l3,if_neg lj]
    · simp [y,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt cap]
    · simp [y,calculate,Prim.eval,Data.write,show 3≠j by omega,Nat.mod_eq_of_lt fit]
  have step (k : ℕ) (hk : k<d) (v : Data) (t : ℕ → Fin (radix P n))
      (cur : v.reg 2=1+k) (stop : v.reg i=1+d-1) (unit : v.reg 1=1) (inv : I k v) :
      ∃ z, Exec P X Y t (.bin j .mul j 3) v 1 z ∧ z.reg 2=1+k ∧ z.reg i=1+d-1 ∧
        z.reg 1=1 ∧ I (k+1) (z.write (radix P n) 2 (1+k+1)) := by
    obtain ⟨mem,reg,rj,r3⟩ := inv
    have room := (Nat.pow_le_pow_right hb hk).trans_lt fb
    refine ⟨_,.prim _,?_,?_,?_,mem,?_,?_,?_⟩
    · exact (if_neg (show 2≠j by omega)).trans cur
    · exact (if_neg diff).trans stop
    · exact (if_neg (show 1≠j by omega)).trans unit
    · intro l l2 l3 lj
      simp only [Data.write,Prim.eval,if_neg l2,if_neg lj,reg l l2 l3 lj]
    · simp only [Data.write,Prim.eval,Op.eval,if_true,if_neg (show j≠2 by omega),rj,r3,
        ←pow_succ,Nat.mod_eq_of_lt room]
    · simp [Data.write,Prim.eval,show 3≠j by omega,r3]
  have cur : y.reg 2=1 := by
    simp [y,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt cap,show 2≠j by omega]
  obtain ⟨z,ez,_,_,_,mem,reg,out,_⟩ :=
    exec_range (cur:=2) (last:=i) (one:=1) (base:=1) (m:=d) P X Y (dropTape tape 3) y
      (.bin j .mul j 3) I 1 (by omega) (by decide) (by omega) (by omega)
      cur ((init.2.1 i (by omega) (by omega) diff).trans (by omega))
      ((init.2.1 1 (by decide) (by decide) (by omega)).trans base.2.1) init step
  exact ⟨z,.seq (straight_exec P X Y [.const 2 1,.const 3 b,.const j 1] tape s) ez,mem,reg,out⟩

def matPowTime (C : Layout) := 8*C.d+12*C.e+25

structure MatPowers (C : Layout) (z : Data) : Prop where
  a : z.reg 50=C.A
  b : z.reg 51=C.B
  bits : z.reg 57=C.bits
  scale1 : z.reg 59=C.S.D^C.d
  scale2 : z.reg 54=scale C.K^C.e

def MatStays (s z : Data) := ∀ i, i≠2 → i≠3 → i≠50 → i≠51 → i≠54 → i≠57 → i≠59 → z.reg i=s.reg i

theorem layoutScale {N : ℕ} (h : C.Valid N) : C.D<N := by
  have : 0<C.M := Nat.mul_pos (Nat.pow_pos (by have := C.S.hn; omega))
    (Nat.pow_pos (C.posB h))
  exact (Nat.le_mul_of_pos_right _ this).trans_lt h.room

theorem matPowers_run (h : C.Valid (radix P n)) (base : Base n s)
    (r52 : s.reg 52=C.d) (r53 : s.reg 53=C.e) :
    ∃ z, Exec P X Y tape (matPowers C.S C.K) s (matPowTime C) z ∧
      z.mem=s.mem ∧ MatStays s z ∧ MatPowers C z := by
  obtain ⟨_,fb,fa3,fa,_⟩ := Layout.sizes h
  have hd := h.hd
  have he := h.he
  have hr := C.hr
  have dd : C.d+1<radix P n := by
    have lt : C.d<C.A := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr _)
    have := C.posA; omega
  have de := (axis_room h.hk h.space).2.1
  have hk := h.hk
  have fk : C.K^C.e < radix P n := (Nat.pow_le_pow_left (show C.K≤2*C.K by omega) _).trans_lt fb
  have d1 : C.S.D^C.d < radix P n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (scale_pos C.K))).trans_lt (layoutScale h)
  have d2 : scale C.K^C.e < radix P n :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos C.S.hd)).trans_lt (layoutScale h)
  obtain ⟨v,ev,mv,rv,v50⟩ := setPower_run P X Y tape s C.R 52 50 C.d
    (by decide) (by decide) (by decide) (by omega) hd dd fa base r52
  let u := fun k => 3+((1+3)*k+2)
  have bv : Base n v := by
    unfold Base; rw [rv 0 (by decide) (by decide) (by decide),rv 1 (by decide) (by decide) (by decide),
      rv 9 (by decide) (by decide) (by decide)]; exact base
  let t₁ := dropTape tape (u C.d)
  obtain ⟨w,ew,mw,rw,w51⟩ := setPower_run P X Y t₁ v C.H 53 51 C.e
    (by decide) (by decide) (by decide) (by unfold Layout.H; omega) he de fb bv
    ((rv 53 (by decide) (by decide) (by decide)).trans r53)
  have bw : Base n w := by
    unfold Base; rw [rw 0 (by decide) (by decide) (by decide),rw 1 (by decide) (by decide) (by decide),
      rw 9 (by decide) (by decide) (by decide)]; exact bv
  let t₂ := dropTape t₁ (u C.e)
  obtain ⟨x,ex,mx,rx,x57⟩ := setPower_run P X Y t₂ w C.K 53 57 C.e
    (by decide) (by decide) (by decide) (by omega) he de fk bw
    ((rw 53 (by decide) (by decide) (by decide)).trans
      ((rv 53 (by decide) (by decide) (by decide)).trans r53))
  have bx : Base n x := by
    unfold Base; rw [rx 0 (by decide) (by decide) (by decide),rx 1 (by decide) (by decide) (by decide),
      rx 9 (by decide) (by decide) (by decide)]; exact bw
  let t₃ := dropTape t₂ (u C.e)
  obtain ⟨y,ey,my,ry,y59⟩ := setPower_run P X Y t₃ x C.S.D 52 59 C.d
    (by decide) (by decide) (by decide) C.S.hd hd dd d1 bx
    ((rx 52 (by decide) (by decide) (by decide)).trans ((rw 52 (by decide) (by decide) (by decide)).trans
      ((rv 52 (by decide) (by decide) (by decide)).trans r52)))
  have by' : Base n y := by
    unfold Base; rw [ry 0 (by decide) (by decide) (by decide),ry 1 (by decide) (by decide) (by decide),
      ry 9 (by decide) (by decide) (by decide)]; exact bx
  obtain ⟨z,ez,mz,rz,z54⟩ := setPower_run P X Y (dropTape t₃ (u C.d)) y (scale C.K) 53 54 C.e
    (by decide) (by decide) (by decide) (scale_pos C.K) he de d2 by'
    ((ry 53 (by decide) (by decide) (by decide)).trans ((rx 53 (by decide) (by decide) (by decide)).trans
      ((rw 53 (by decide) (by decide) (by decide)).trans ((rv 53 (by decide) (by decide) (by decide)).trans r53))))
  rw [show matPowTime C = u C.d+(u C.e+(u C.e+(u C.d+u C.e))) by unfold matPowTime u; omega]
  refine ⟨z,.seq ev (.seq ew (.seq ex (.seq ey ez))),mz.trans (my.trans (mx.trans (mw.trans mv))),?_,?_,?_,?_,?_,z54⟩
  · intro i h2 h3 h50 h51 h54 h57 h59
    rw [rz i h2 h3 h54,ry i h2 h3 h59,rx i h2 h3 h57,rw i h2 h3 h51,rv i h2 h3 h50]
  · simp (config := {decide := true}) only [rz 50,ry 50,rx 50,rw 50,v50]
  · simp (config := {decide := true}) only [rz 51,ry 51,rx 51,w51]
  · simp (config := {decide := true}) only [rz 57,ry 57,x57]
  · exact (rz 59 (by decide) (by decide) (by decide)).trans y59

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatStart
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
structure Supplied (C : Layout) (s : Data) : Prop where
  r52 : s.reg 52=C.d
  r53 : s.reg 53=C.e
  r60 : s.reg 60=C.U
  r65 : s.reg 65=C.a
  r66 : s.reg 66=C.b
  r67 : s.reg 67=C.o

structure Dims (C : Layout) (s : Data) : Prop extends Supplied C s where
  r50 : s.reg 50=C.A
  r51 : s.reg 51=C.B
  r54 : s.reg 54=C.R
  r55 : s.reg 55=C.H
  r56 : s.reg 56=C.K
  r57 : s.reg 57=C.bits
  r58 : s.reg 58=2*C.bits
  r59 : s.reg 59=C.D
  r71 : s.reg 71=3*C.A

theorem dims_correct (h : C.Valid (radix P n)) (vals : MatPowers C s) (r : Supplied C s) :
    ∃ z, Exec P X Y tape (straight (matDims C.R C.K)) s 7 z ∧ z.mem=s.mem ∧
      Stable s z 71 ∧ Dims C z := by
  obtain ⟨fu,fb,fa3,fa,one⟩ := Layout.sizes h
  have fr := (Nat.le_self_pow h.hd.ne' _).trans_lt fa
  have fh := (Nat.le_self_pow h.he.ne' _).trans_lt fb
  have fk : C.K<radix P n := by unfold Layout.H at fh; omega
  have fd := layoutScale h
  have ft : C.bits+C.bits<radix P n := by
    have le := Nat.le_mul_of_pos_left (2*C.bits) C.posA
    have := h.ob
    have := Layout.table_lo h
    omega
  have three : 3<radix P n := by have := C.posA; omega
  refine ⟨_,straight_exec P X Y (matDims C.R C.K) tape s,rfl,?_,⟨r.r52,r.r53,r.r60,r.r65,r.r66,r.r67⟩,vals.a,vals.b,?_,?_,?_,vals.bits,?_,?_,?_⟩
  · intro j hj
    simp only [matDims,calculate,Prim.eval,Data.write,if_false,
      show j≠54 by omega, show j≠55 by omega, show j≠56 by omega, show j≠58 by omega,
      show j≠59 by omega, show j≠71 by omega]
  all_goals
    change C.S.D^C.d*scale C.K^C.e < radix P n at fd
    change 2*C.K < radix P n at fh
    have hw : C.bits+C.bits=2*C.bits := by omega
    rw [hw] at ft
  all_goals
    simp (config := {decide:=true}) only [matDims,calculate,Prim.eval,Data.write,Op.eval,
      vals.a,vals.bits,vals.scale1,vals.scale2,if_true,if_false,Nat.mod_eq_of_lt fk,
      Nat.mod_eq_of_lt fh,Nat.mod_eq_of_lt fr,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt ft,
      Nat.mod_eq_of_lt three,Nat.mod_eq_of_lt fa3,hw] <;> rfl

theorem addr_correct (h : C.Valid (radix P n)) (packed : C.Packed) (r : Dims C s) :
    ∃ z, Exec P X Y tape (straight matAddr) s 9 z ∧ z.mem=s.mem ∧ Stable s z 71 ∧ C.Ready z := by
  have lim := h.limit
  obtain ⟨v,w,f,g,u,y,p⟩ := packed
  refine ⟨_,straight_exec P X Y matAddr tape s,rfl,?_,r.r50,r.r51,r.r52,r.r53,r.r54,r.r55,r.r56,
    r.r57,r.r58,r.r59,r.r60,?_,?_,?_,?_,r.r65,r.r66,r.r67,?_,?_,?_,r.r71⟩
  · intro j hj
    simp only [matAddr,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠61 by omega,show j≠62 by omega,show j≠63 by omega,show j≠64 by omega,
      show j≠68 by omega,show j≠69 by omega,show j≠70 by omega]
  all_goals
    simp (config := {decide:=true}) only [matAddr,calculate,Prim.eval,Data.write,Op.eval,
      r.r60,r.r54,r.r55,r.r51,if_true,if_false,v,w,f,g,u,y,p,
      Nat.mod_eq_of_lt (show C.R*C.R<radix P n by omega),
      Nat.mod_eq_of_lt (show C.H*C.H<radix P n by omega),
      Nat.mod_eq_of_lt (show C.V<radix P n by omega),
      Nat.mod_eq_of_lt (show C.W<radix P n by omega),
      Nat.mod_eq_of_lt (show C.F<radix P n by omega),
      Nat.mod_eq_of_lt (show C.G<radix P n by omega),
      Nat.mod_eq_of_lt (show C.u<radix P n by omega),
      Nat.mod_eq_of_lt (show C.v<radix P n by omega),
      Nat.mod_eq_of_lt (show C.p<radix P n by omega)]

theorem matStart_correct (h : C.Valid (radix P n)) (packed : C.Packed)
    (base : Base n s) (r : Supplied C s) :
    ∃ z, Exec P X Y tape (matStart C.S C.K) s (matPowTime C + (7+9)) z ∧
      z.mem=s.mem ∧ Stable s z 71 ∧ C.Ready z := by
  obtain ⟨v,ev,mv,sv,pow⟩ := matPowers_run P X Y tape s h base r.r52 r.r53
  have same (i : ℕ) (hi : i<2 ∨ i=9 ∨ i=52 ∨ i=53 ∨ i=60 ∨ 65≤ i) : v.reg i=s.reg i :=
    sv i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have rv : Supplied C v := by
    cases r
    constructor <;> rw [same _ (by decide)] <;> assumption
  obtain ⟨w,ew,mw,sw,dims⟩ := dims_correct P X Y (dropTape tape (matPowTime C)) v h pow rv
  obtain ⟨z,ez,mz,sz,read⟩ := addr_correct P X Y (dropTape (dropTape tape (matPowTime C)) 7) w h packed dims
  exact ⟨z,.seq ev (.seq ew ez),mz.trans (mw.trans mv),
    fun i hi => (sz i hi).trans ((sw i hi).trans (same _ (by omega))),read⟩

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatTables
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def tableTime (C : Layout) := 30*(C.R*C.R)+20*(C.H*C.H)+10

theorem loadTables_correct (h : C.Valid (radix P n)) (base : Base n s) (r : C.Ready s) :
    ∃ t ≤ tableTime C, ∃ z, Exec P X Y tape (loadTables C.S C.K) s t z ∧
      Stable s z 29 ∧ (∀ j, j<C.U ∨ C.u≤j → z.mem j=s.mem j) ∧ C.Tables P n z := by
  have := (Layout.sizes h).1
  have hu1 := h.u1
  have hu2 := h.u2
  have hu3 := h.u3
  have hu4 := h.u4
  have hu5 := h.u5
  simp only [Layout.R,Layout.H] at hu1 hu2 hu3 hu4 hu5
  obtain ⟨l₁,h₁,s₁,e₁,k₁,f₁,t₁⟩ := put_correct P X Y tape s C.S.U base r.r60 (by omega)
  let w₁ := dropTape tape l₁
  have b₁ := base_keep base k₁
  have r₁ := r.keep k₁ (by decide)
  obtain ⟨l₂,h₂,s₂,e₂,k₂,f₂,t₂⟩ := put_correct P X Y w₁ s₁ C.S.V b₁ r₁.r61 (by omega)
  let w₂ := dropTape w₁ l₂
  have b₂ := base_keep b₁ k₂
  have r₂ := r₁.keep k₂ (by decide)
  obtain ⟨l₃,h₃,s₃,e₃,k₃,f₃,t₃⟩ := put_correct P X Y w₂ s₂ C.S.W b₂ r₂.r62 (by omega)
  let w₃ := dropTape w₂ l₃
  have b₃ := base_keep b₂ k₃
  have r₃ := r₂.keep k₃ (by decide)
  obtain ⟨l₄,h₄,s₄,e₄,k₄,f₄,t₄⟩ := put_correct P X Y w₃ s₃ (forward C.K) b₃ r₃.r63 (by omega)
  let w₄ := dropTape w₃ l₄
  have b₄ := base_keep b₃ k₄
  have r₄ := r₃.keep k₄ (by decide)
  obtain ⟨l₅,h₅,s₅,e₅,k₅,f₅,t₅⟩ := put_correct P X Y w₄ s₄ (back C.K) b₄ r₄.r64 (by omega)
  refine ⟨_,?_,s₅,.seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ e₅))),?_,?_,?_,?_,?_,?_,t₅⟩
  · unfold tableTime Layout.R Layout.H
    simp only [Nat.mul_assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
    omega
  · intro i hi
    rw [k₅ i hi,k₄ i hi,k₃ i hi,k₂ i hi,k₁ i hi]
  · intro i hi
    rw [f₅ i (by omega),f₄ i (by omega),f₃ i (by omega),f₂ i (by omega),f₁ i (by omega)]
  · exact ((((t₁.move f₂ (.inl h.u1)).move f₃ (.inl (by omega))).move f₄
      (.inl (by omega))).move f₅ (.inl (by omega)))
  · exact (((t₂.move f₃ (.inl h.u2)).move f₄ (.inl (by omega))).move f₅ (.inl (by omega)))
  · exact ((t₃.move f₄ (.inl h.u3)).move f₅ (.inl (by omega)))
  · exact t₄.move f₅ (.inl h.u4)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatProduct
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
theorem compact_space (S : Scheme) (K d e a b o u : ℕ) :
    let C := compact S K d e a b o u
    C.p+C.B*(3*C.A)=u+workspace S K d e := by
  simp only [compact,Layout.A,Layout.B,Layout.H,Layout.R,workspace]
  ring

private theorem charges {C : Layout} {N : ℕ} (h : C.Valid N) :
    matPowTime C+(7+9)+(tableTime C+matrixCost C) ≤ charge C.S C.K C.d C.e := by
  let w := (C.d+C.e+1)*C.A*C.B
  have h₁ : C.d+C.e+1≤w := (Nat.le_mul_of_pos_right _ C.posA).trans (Nat.le_mul_of_pos_right _ (C.posB h))
  have h₂ : 1≤w := by omega
  have h₃ : matPowTime C+(7+9)≤50*w := by unfold matPowTime; omega
  have h₄ : tableTime C ≤ tableTime C*w := Nat.le_mul_of_pos_right _ h₂
  have h₅ : 50 + (tableTime C + (100*(C.R+C.H)+1000)) ≤ 100*(C.R*C.R+C.H*C.H)+2000 := by
    have hr := Nat.mul_le_mul_left C.R C.hr
    have hh := Nat.mul_le_mul_left C.H (show 2 ≤ C.H by have := h.hk; unfold Layout.H; omega)
    unfold tableTime
    omega
  refine (Nat.add_le_add h₃ (Nat.add_le_add h₄ le_rfl)).trans ?_
  have cost : matrixCost C=(100*(C.R+C.H)+1000)*w := by unfold matrixCost w; ring
  rw [cost,← Nat.add_mul,← Nat.add_mul]
  apply (Nat.mul_le_mul_right w h₅).trans
  unfold charge w Layout.A Layout.B Layout.R Layout.H
  exact le_of_eq (by ring)

theorem product_correct (S : Scheme) (K : ℕ) : MatSpec S K (product S K) := by
  intro n d e a b o u P X Y tape s x y hk hd he space room carry ab bb ob lim base
    r52 r53 r60 r65 r66 r67 hx hy vx vy
  let C := compact S K d e a b o u
  have eq : C.p+C.B*(3*C.A)=u+workspace S K d e := compact_space _ _ _ _ _ _ _ _
  have h : C.Valid (radix P n) :=
    ⟨hk,hd,he,space,room,carry,ab,bb,ob,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,eq.trans_lt lim⟩
  obtain ⟨p,e₁,m₁,k₁,r₁⟩ := matStart_correct P X Y tape s h
    (compact_packed _ _ _ _ _ _ _ _) base ⟨r52,r53,r60,r65,r66,r67⟩
  let w := dropTape tape (matPowTime C+(7+9))
  have b₁ := base_keep base k₁
  obtain ⟨l,hl,q,e₂,k₂,f₂,t₂⟩ := loadTables_correct P X Y w p h b₁ r₁
  have xq : C.Bits q false x := by
    intro i t ht
    have := Layout.input_fit h i false
    rw [f₂ _ (.inl (by omega)),m₁]
    exact vx i t ht
  have yq : C.Bits q true y := by
    intro i t ht
    have := Layout.input_fit h i true
    rw [f₂ _ (.inl (by omega)),m₁]
    exact vy i t ht
  obtain ⟨m,hm,z,e₃,k₃,f₃,out⟩ := matrix_correct (C:=C) P X Y (dropTape w l) q x y h
    (base_keep b₁ k₂) (r₁.keep k₂ (by decide)) t₂ hx hy xq yq
  refine ⟨_,(Nat.add_le_add le_rfl (Nat.add_le_add hl hm)).trans (charges h),z,
    .seq e₁ (.seq e₂ e₃),?_,?_,out⟩
  · intro i hi
    rw [k₃ i (by omega),k₂ i (by omega),k₁ i hi]
  · intro i hi ho
    change i<C.U ∨ u+workspace S K d e≤ i at hi
    change i<C.o ∨ C.o+C.A*(2*C.bits)≤ i at ho
    have := Layout.table_lo h
    have := h.s1
    have := h.s2
    rw [f₃ i (by omega) (by unfold Region; omega),f₂ i (by omega),m₁]

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedGridMul
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
variable {S : Scheme} {K d m x y z u N : ℕ} {a b o : Grid} {s v : Data}
theorem Args.keep (h : Args s S K d m x y z a b o u) (st : Stable s v 79) :
    Args v S K d m x y z a b o u := by
  cases h
  constructor
  all_goals first | (rw [st _ (by decide)]; assumption)
                  | (unfold Grid.Args at *; rw [st _ (by decide),st _ (by decide),st _ (by decide)]; assumption)

theorem Below.mkRoom {p w : ℕ} (h : Below a x y p u N) (hd : 0<d)
    (hx : 0<x) (hy : 0<y) (hp : 0<p) (xb : x≤S.n^d) (yb : y≤S.n^d)
    (lo : u≤w) (hi : w+S.R^d*p<N) :
    RectRoom S d x y p a.a a.r a.c w N :=
  ⟨hd,hx,hy,hp,xb,yb,fun i j => (h.endCell i j).trans_lt (by omega),hi,
   fun i j => .inl ((h.endCell i j).trans lo)⟩

theorem Room.prec (h : Room S K d m x y z a b o u N) : 0<K^m :=
  Nat.pow_pos (by have := h.enough.hk; omega)

theorem Room.limit (h : Room S K d m x y z a b o u N) :
    u+2*(S.R^d*K^m)+workspace S K d m < N := by
  rw [Nat.add_assoc]; exact h.fit

theorem Room.leftRoom (h : Room S K d m x y z a b o u N) :
    RectRoom S d x y (K^m) a.a a.r a.c u N :=
  h.left.mkRoom h.enough.hd h.hx h.hy h.prec h.xb h.yb le_rfl (by have := h.limit; omega)

theorem Room.rightRoom (h : Room S K d m x y z a b o u N) :
    RectRoom S d y z (K^m) b.a b.r b.c (u+S.R^d*K^m) N :=
  h.right.mkRoom h.enough.hd h.hy h.hz h.prec h.yb h.zb (Nat.le_add_right _ _)
    (by have := h.limit; omega)

theorem Room.outRoom (h : Room S K d m x y z a b o u N) :
    RectRoom S d x z (K^m) o.a o.r o.c u N :=
  h.out.mkRoom h.enough.hd h.hx h.hz h.prec h.xb h.zb le_rfl (by have := h.limit; omega)

end XYSort.RAM.FP.GridMul
end

-- Solutions.SignedGridPrep
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
variable {S : Scheme} {n K d m x y z p u δ : ℕ} {a b o : Grid}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem move_correct {i j g w : ℕ} (hi : 80≤ i) (hj : 80≤j) (hg : 80≤g) (hw : w=9 ∨ 80≤w)
    (base : Base n s) (room : RectRoom S d x y p a.a a.r a.c (u+δ) (radix P n))
    (low : Below a x y p u (radix P n))
    (rd : s.reg 80=d) (rl : s.reg 86=S.R^d*p) (rp : s.reg 85=p) (ru : s.reg 87=u)
    (ri : s.reg i=x) (rj : s.reg j=y) (ga : a.Args s g) (rw : s.reg w=δ) :
    ∃ v, Exec P X Y tape (straight (moveOps i j g w)) s 9 v ∧ v.mem=s.mem ∧ Stable s v 79 ∧
      RectArgs v S d x y p a.a a.r a.c (u+δ) := by
  obtain ⟨pos,lim,fit,hsize,fd⟩ := room.sizes
  have h₁ := room.xb
  have h₂ := room.yb
  have h₃ := room.full
  have h₄ := low.endCell ⟨0,room.hx⟩ ⟨0,room.hy⟩
  refine ⟨_,straight_exec P X Y (moveOps i j g w) tape s,rfl,?_,?_⟩
  · intro k hk
    simp only [moveOps,calculate,Prim.eval,Data.write,if_false,show k≠52 by omega,
      show k≠53 by omega,show k≠54 by omega,show k≠55 by omega,show k≠56 by omega,
      show k≠57 by omega,show k≠58 by omega,show k≠59 by omega,show k≠72 by omega]
  constructor <;>
    simp (config := {decide := true}) only [moveOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rd,rl,rp,ru,ri,rj,ga.1,ga.2.1,ga.2.2,rw,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show d<radix P n by omega),
      Nat.mod_eq_of_lt (show S.R^d*p<radix P n by omega),
      Nat.mod_eq_of_lt (show x<radix P n by omega),Nat.mod_eq_of_lt (show y<radix P n by omega),
      Nat.mod_eq_of_lt (show a.a<radix P n by omega),Nat.mod_eq_of_lt low.row,
      Nat.mod_eq_of_lt low.col,Nat.mod_eq_of_lt (show u+δ<radix P n by omega),
      Nat.mod_eq_of_lt (show p<radix P n by omega)] <;>
    (repeat' first | (rw [if_neg (by omega)]) |
      (simp only [ri,rj,ga.1,ga.2.1,ga.2.2,rw,Nat.add_zero,
        Nat.mod_eq_of_lt (show x<radix P n by omega),Nat.mod_eq_of_lt (show y<radix P n by omega),
        Nat.mod_eq_of_lt (show a.a<radix P n by omega),Nat.mod_eq_of_lt low.row,
        Nat.mod_eq_of_lt low.col,Nat.mod_eq_of_lt (show u+δ<radix P n by omega)]))

theorem kernel_correct {A : MatZ S d} {B : MatZ S d}
    (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n))
    (arr : Full s S (K^m) u A) (brr : Full s S (K^m) (u+S.R^d*K^m) B) :
    ∃ t≤9+productCost S K d m, ∃ v, Exec P X Y tape (kernel S K) s t v ∧ Stable s v 79 ∧
      Frame s v u (size S K d m) ∧ Full v S (K^m) u (A*B) := by
  let v := calculate P X Y tape s kernelOps
  have ev : Exec P X Y tape (straight kernelOps) s 9 v := straight_exec P X Y _ _ _
  have sv : Stable s v 79 := by
    intro k hk
    simp only [v,kernelOps,calculate,Prim.eval,Data.write,if_false,show k≠52 by omega,
      show k≠53 by omega,show k≠65 by omega,show k≠66 by omega,show k≠67 by omega,
      show k≠60 by omega,show k≠72 by omega,show k≠73 by omega,show k≠74 by omega]
  have lim := h.limit
  have fd := h.leftRoom.sizes.2.2.2.2
  have prec := h.left.endCell ⟨0,h.hx⟩ ⟨0,h.hy⟩
  have dm := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h.enough.hk m)
  have recombine : u+S.R^d*K^m+S.R^d*K^m = u+2*(S.R^d*K^m) := by omega
  have args' : v.reg 52=d ∧ v.reg 53=m ∧ v.reg 60=u+2*(S.R^d*K^m) ∧
      v.reg 65=u ∧ v.reg 66=u+S.R^d*K^m ∧ v.reg 67=u ∧ v.reg 72=K^m ∧
      v.reg 73=S.R^d*K^m ∧ v.reg 74=u := by
    simp (config := {decide := true}) only [v,kernelOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,args.rd,args.rm,args.rl,args.rp,args.ru,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show d<radix P n by omega),Nat.mod_eq_of_lt (show m<radix P n by omega),
      Nat.mod_eq_of_lt (show S.R^d*K^m<radix P n by omega),
      Nat.mod_eq_of_lt (show K^m<radix P n by omega),
      Nat.mod_eq_of_lt (show u<radix P n by omega),
      Nat.mod_eq_of_lt (show u+S.R^d*K^m<radix P n by omega),recombine,
      Nat.mod_eq_of_lt (show u+2*(S.R^d*K^m)<radix P n by omega),and_self]
  obtain ⟨rd,rm,ru,ra,rb,ro,rp,rl,rs⟩ := args'
  have twice : S.R^d*(2*K^m)=2*(S.R^d*K^m) := by ring
  obtain ⟨l,hl,w,ew,sw,fw,out⟩ := FP.product_correct (FM.Multi.product_correct S K)
    P X Y (dropTape tape 9) v h.enough (by omega) (by omega) (by omega) lim
    (FM.base_keep base sv) rd rm ru ra rb ro rp rl rs arr brr
  refine ⟨_,Nat.add_le_add_left hl _,w,.seq ev ew,
    fun j hj => (sw j (by omega)).trans (sv j hj),?_,out⟩
  intro j hj
  unfold size at hj
  exact fw j (by omega) (by omega)

end XYSort.RAM.FP.GridMul
end

-- Solutions.SignedGridRun
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
variable {S : Scheme} {n K d m x y z u : ℕ} {a b o : Grid}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : Matrix (Fin y) (Fin z) ℤ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem left_correct (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n)) (arr : a.Holds s (K^m) A) :
    ∃ t≤9+rectCost S d (K^m), ∃ v, Exec P X Y tape (left S) s t v ∧ Stable s v 79 ∧
      Frame s v u (S.R^d*K^m) ∧ Full v S (K^m) u (pad S d A) := by
  obtain ⟨v,ev,mv,sv,args'⟩ := move_correct (w:=9) (δ:=0) P X Y tape s
    (by decide) (by decide) (by decide) (by decide) base h.leftRoom h.left
    args.rd args.rl args.rp args.ru args.rx args.ry args.ra base.2.2
  have av : a.Holds v (K^m) A := by
    intro i j l hl; rw [mv]; exact arr i j l hl
  obtain ⟨l,hl,w,ew,sw,fw,out⟩ := toFull_correct P X Y (dropTape tape 9) v
    (FM.base_keep base sv) args' h.leftRoom av
  exact ⟨_,Nat.add_le_add_left hl _,w,.seq ev ew,
    fun j hj => (sw _ (by omega)).trans (sv _ hj),
    fun j hj => (fw _ hj).trans (congrFun mv _),out⟩

theorem right_correct (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n)) (brr : b.Holds s (K^m) B) :
    ∃ t≤9+rectCost S d (K^m), ∃ v, Exec P X Y tape (right S) s t v ∧ Stable s v 79 ∧
      Frame s v (u+S.R^d*K^m) (S.R^d*K^m) ∧ Full v S (K^m) (u+S.R^d*K^m) (pad S d B) := by
  obtain ⟨v,ev,mv,sv,args'⟩ := move_correct (w:=86) (δ:=S.R^d*K^m) P X Y tape s
    (by decide) (by decide) (by decide) (by decide) base h.rightRoom h.right
    args.rd args.rl args.rp args.ru args.ry args.rz args.rb args.rl
  have bv : b.Holds v (K^m) B := by
    intro i j l hl; rw [mv]; exact brr i j l hl
  obtain ⟨l,hl,w,ew,sw,fw,out⟩ := toFull_correct P X Y (dropTape tape 9) v
    (FM.base_keep base sv) args' h.rightRoom bv
  exact ⟨_,Nat.add_le_add_left hl _,w,.seq ev ew,
    fun j hj => (sw _ (by omega)).trans (sv _ hj),
    fun j hj => (fw _ hj).trans (congrFun mv _),out⟩

theorem result_correct {C : Matrix (Fin x) (Fin z) ℤ}
    (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n)) (arr : Full s S (K^m) u (pad S d C)) :
    ∃ t≤9+rectCost S d (K^m), ∃ v, Exec P X Y tape (result S) s t v ∧ Stable s v 79 ∧
      o.Frame s v x z (K^m) ∧ o.Holds v (K^m) C := by
  obtain ⟨v,ev,mv,sv,args'⟩ := move_correct (w:=9) (δ:=0) P X Y tape s
    (by decide) (by decide) (by decide) (by decide) base h.outRoom h.out
    args.rd args.rl args.rp args.ru args.rx args.rz args.ro base.2.2
  obtain ⟨l,hl,w,ew,sw,fw,out⟩ := fromFull_correct P X Y (dropTape tape 9) v
    (FM.base_keep base sv) args' h.outRoom h.free (arr.move (fun _ _ _ => congrFun mv _))
  exact ⟨_,Nat.add_le_add_left hl _,w,.seq ev ew,
    fun j hj => (sw _ (by omega)).trans (sv _ hj),
    fun j hj => (fw _ hj).trans (congrFun mv _),out⟩



end XYSort.RAM.FP.GridMul
end

section
open XYSort XYSort.RAM XYSort.RAM.FP XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
variable {S : Scheme} {n K d m x y z u : ℕ} {a b o : Grid}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : Matrix (Fin y) (Fin z) ℤ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem solution (base : Base n s) (args : Args s S K d m x y z a b o u)
    (h : Room S K d m x y z a b o u (radix P n)) (arr : a.Holds s (K^m) A)
    (brr : b.Holds s (K^m) B) :
    ∃ t≤cost S K d m, ∃ v, Exec P X Y tape (mul S K) s t v ∧ Stable s v 79 ∧
      (∀ k, k<u ∨ u+size S K d m≤k →
        (∀ (i : Fin x) (j : Fin z), k<o.atCell i j ∨ o.atCell i j+K^m≤k) → v.mem k=s.mem k) ∧
      o.Holds v (K^m) (A*B) := by
  obtain ⟨l,hl,q,e₁,k₁,f₁,out₁⟩ := left_correct P X Y tape s base args h arr
  have bq : b.Holds q (K^m) B := by
    intro i j t ht
    have := h.right.endCell i j
    exact (f₁ _ (.inl (by omega))).trans (brr i j t ht)
  let w₁ := dropTape tape l
  have b₁ := FM.base_keep base k₁
  have r₁ := args.keep k₁
  obtain ⟨j,hj,v,e₂,k₂,f₂,out₂⟩ := right_correct P X Y w₁ q b₁ r₁ h bq
  let w₂ := dropTape w₁ j
  have b₂ := FM.base_keep b₁ k₂
  have r₂ := r₁.keep k₂
  obtain ⟨k,hk,w,e₃,k₃,f₃,out₃⟩ := kernel_correct P X Y w₂ v b₂ r₂ h
    (out₁.move (fun t _ lt => f₂ _ (.inl lt))) out₂
  rw [pad_mul S h.yb] at out₃
  obtain ⟨i,hi,res,e₄,k₄,f₄,out₄⟩ := result_correct P X Y (dropTape w₂ k) w
    (FM.base_keep b₂ k₃) (r₂.keep k₃) h out₃
  refine ⟨_,?_,res,.seq e₁ (.seq e₂ (.seq e₃ e₄)),?_,?_,out₄⟩
  · unfold cost; omega
  · intro t ht; rw [k₄ t ht,k₃ t ht,k₂ t ht,k₁ t ht]
  · intro t ht ho
    rw [f₄ _ ho,f₃ _ ht]
    unfold size at ht
    rw [f₂ _ (by omega),f₁ _ (by omega)]
end
