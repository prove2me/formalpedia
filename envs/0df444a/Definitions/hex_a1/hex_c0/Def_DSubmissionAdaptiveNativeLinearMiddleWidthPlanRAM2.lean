-- Prove2me | Definitions.hex_a1.hex_c0.Def_DSubmissionAdaptiveNativeLinearMiddleWidthPlanRAM2
-- name    : DSubmissionAdaptiveNativeLinearMiddleWidthPlanRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:58:00.807905+00:00
-- url     : https://prove2.me/theorems/a1c00088-3935-583e-b69d-006a97f4104a
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleWidthPlanRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Width-only preparation for the repair-free flat scheduler

The program takes the logarithmic input width. It computes the middle
binomial by exact multiplicative updates and reserves its ceiling binary
logarithm. Both use a width-bounded number of iterations. -/

namespace AdaptiveDFT.LinearMiddleWidthPlanRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveWalshRecurrence (linearQueryCount linearLabelWidth linearAlphabetBits linearMiddleDimension linearMiddleColumns)
noncomputable section

def m := linearQueryCount
def L (k : ℕ) := linearLabelWidth (m k)
def b (k : ℕ) := linearAlphabetBits (m k)
def q (k : ℕ) := 2^b k
def t (k : ℕ) := (m k+1)/2
def d (k : ℕ) := linearMiddleDimension (m k)
def arity (k : ℕ) := 2*(m k+d k-1)
def B (k : ℕ) := (m k+1).choose (t k)
def reserve (k : ℕ) := Nat.clog 2 (B k)
def labelBits (k : ℕ) := L k*b k
def W (k : ℕ) := 2^(labelBits k)
def slots (k : ℕ) := 2^(reserve k)
def f (k : ℕ) := linearMiddleColumns k (reserve k)
def low (k : ℕ) := f k*arity k
def tail (k : ℕ) := k-low k
def volume (k : ℕ) := 2^(low k)
def groups (k : ℕ) := 2^(tail k-(reserve k+labelBits k))
def active (k : ℕ) : ℕ := if k<32 then 0 else if 0<f k then 1 else 0

abbrev Param := p w (p w w)
abbrev Four := p w (p w (p w w))
abbrev Output := p Param (p Four (p Param (p Four (p FlatMiddleSchedulerRAM.Dims w))))

def layout (k : ℕ) : Output.T :=
  ((m k,q k,L k),(t k,b k,d k,arity k),(B k,reserve k,f k),(low k,tail k,groups k,labelBits k),
    FlatMiddleSchedulerRAM.dims (W k) (B k) (volume k) (slots k),active k)

theorem twice_t (k : ℕ) : 2*t k=m k+1 := by
  cases he : Nat.log 2 k / 3 with
  | zero => simp [t,m,linearQueryCount,he]
  | succ n =>
    have h : 0<2^n := Nat.two_pow_pos _
    have h' : 3 ≤ 2^n*2+1 := by omega
    simp only [t,m,linearQueryCount,he,pow_succ,max_eq_right h']
    omega

theorem middle_size (k : ℕ) : B k=Nat.centralBinom (t k) := by
  change (m k+1).choose (t k)=(2*t k).choose (t k)
  rw [twice_t]

theorem slots_fit (k : ℕ) : B k ≤ slots k ∧ slots k ≤ 2*B k := by
  have hp : 0<B k := by rw [middle_size]; exact Nat.centralBinom_pos _
  constructor
  · exact Nat.le_pow_clog (by decide : 1<2) _
  · by_cases hz : reserve k=0
    · simp [slots,hz]; omega
    · have hB : 1<B k := by
        by_contra! h
        exact hz (Nat.clog_of_right_le_one h 2)
      have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hB
      change 2^(reserve k-1)<B k at h
      have he : reserve k=reserve k-1+1 := by omega
      change 2^(reserve k) ≤ _
      conv_lhs => rw [he,pow_succ]
      omega

theorem low_le (k : ℕ) : low k ≤ k := (Nat.div_mul_le_self (k-(reserve k+labelBits k)) (arity k)).trans (Nat.sub_le ..)
theorem split (k : ℕ) : low k+tail k=k := Nat.add_sub_of_le (low_le k)

theorem active_iff (k : ℕ) : active k=1 ↔ 32 ≤ k ∧ 0<f k := by
  by_cases h : k<32 <;> by_cases hf : 0<f k <;> simp [active,h,hf]
  omega

theorem scheduled_split (k : ℕ) (hf : 0<f k) :
    2^k=groups k * FlatMiddleSchedulerRAM.capacity (W k) (volume k) (slots k) ∧
    tail k < reserve k+labelBits k+arity k := by
  let r := reserve k+labelBits k
  have ha : 0<arity k := by
    have hh : 3 ≤ m k := le_max_left _ _
    dsimp [arity]; omega
  have hf' : 0<(k-r)/arity k := hf
  have hfit : r ≤ k := by by_contra! h; rw [Nat.sub_eq_zero_of_le h.le] at hf'; simp at hf'
  have hlow : low k ≤ k-r := Nat.div_mul_le_self _ _
  have hrem := Nat.mod_lt (k-r) ha
  have hwhole := Nat.mod_add_div (k-r) (arity k)
  change _+(arity k)*f k=k-r at hwhole
  rw [Nat.mul_comm] at hwhole
  change _+low k=k-r at hwhole
  constructor
  · simp only [groups,W,volume,slots,FlatMiddleSchedulerRAM.capacity,←pow_add]
    congr 1
    change k=(tail k-r)+(labelBits k+reserve k+low k)
    dsimp [tail,r] at *
    omega
  · dsimp [tail,r] at *
    omega

theorem choose_ram {I : Type} {bench : Bench false I} {S n r : I → ℕ} (hn : bench.Grain S n)
    (hr : bench.Grain S r) (hrs : Small S r) (hp : Small bench.size fun i => 2^(n i)) :
    bench.Grain S fun i => (n i).choose (r i) := by
  let v (i : I) (j : ℕ) := (n i).choose j
  let env := bench.climbs r w v
  have hc : env.Grain (fun i => S i.i) (fun i => v i.i i.j) :=
    ⟨Bench.Dry.token (t:=w) bench r S v,(hp.reindex During.i).mono (fun _ => Nat.choose_le_two_pow ..)⟩
  have htop := hn.transfer (Bench.Instant.climbs (t:=w) bench r v)
  have hi := Bench.strideG (t:=w) hr v
  have hnext := (hc.mul (htop.sub hi)).div (hi.add (Bench.Grain.wc 1))
  have h := Bench.cycleG (t:=w) hr hrs v ((Bench.Dry.wc 1).congr (by simp [v]))
    (hnext.dry.congr fun i => by
      change (n i.i).choose i.j*(n i.i-i.j)/(i.j+1)=(n i.i).choose (i.j+1)
      rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)])
  exact ⟨h,hp.mono (fun _ => Nat.choose_le_two_pow ..)⟩

theorem clog_ram {I : Type} {bench : Bench false I} {S n x : I → ℕ}
    (hn : bench.Grain S n) (hx : bench.Grain S x) (hns : Small S n)
    (hp : Small bench.size fun i => 2^(n i)) (hfit : ∀ i, x i ≤ 2^(n i)) :
    bench.Grain S fun i => Nat.clog 2 (x i) := by
  let v (i : I) (j : ℕ) : (p w w).T := (2^j,min j (Nat.clog 2 (x i)))
  let env := bench.climbs n (p w w) v
  have hv := Bench.Dry.token (t:=p w w) bench n S v
  have he : env.Grain (fun i => S i.i) (fun i => (v i.i i.j).1) :=
    ⟨hv.fst,(hp.reindex During.i).mono (fun i => Nat.pow_le_pow_right (by decide) i.hj.le)⟩
  have hm : env.Grain (fun i => S i.i) (fun i => (v i.i i.j).2) :=
    ⟨hv.snd,(hn.small.reindex During.i).mono (fun i => (min_le_left ..).trans i.hj.le)⟩
  have hinit : bench.Dry S (p w w) (fun i => v i 0) :=
    ((Bench.Dry.wc 1).pair (Bench.Dry.wc 0)).congr fun i => by simp [v]
  have hnext := (he.mul (Bench.Grain.wc 2)).dry.pair (hm.add (he.cmp (hx.transfer (Bench.Instant.climbs bench n v)))).dry
  have h := Bench.cycleG hn hns v hinit (hnext.congr fun i => by
    simp only [v,pow_succ,Prod.mk.injEq,true_and]
    simp only [←Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    split <;> rename_i hh
    · simp [min_eq_left hh.le,min_eq_left (Nat.succ_le_of_lt hh)]
    · simp [min_eq_right (by omega : Nat.clog 2 (x i.i) ≤ i.j),
        min_eq_right (by omega : Nat.clog 2 (x i.i) ≤ i.j+1)])
  have hb (i : I) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (hfit i)
  exact ⟨h.snd.congr (fun i => min_eq_right (hb i)),hn.small.mono hb⟩

def N (k : ℕ) := 2^k
def env : Bench false ℕ := ⟨N,w,id⟩

theorem dry : env.Dry id Output layout := by
  let G := env.Grain id
  have hw : Small N id := (Small.self N).mono fun i => Nat.le_of_lt Nat.lt_two_pow_self
  have hk : G id := ⟨PolyCan.id,hw⟩
  have hp := AdaptiveWalshRecurrence.linearParameters_ram (b:=env) hk (Small.self id) (Small.self N)
  have hmS : Small id m := ((Small.self id).add (Small.const _ 3)).mono fun i =>
    AdaptiveWalshRecurrence.linearQueryCount_le i
  have hm : G m := ⟨hp.fst,hmS.trans hw⟩
  have hLmin (i : ℕ) : 2 ≤ L i := le_max_left _ _
  have hmmin (i : ℕ) : 2 ≤ m i := (by decide : 2≤3).trans (le_max_left _ _)
  have hLS : Small id L := (hmS.add (Small.const _ 2)).mono fun i =>
    max_le (Nat.le_add_left ..) ((Nat.sqrt_le_self _).trans ((Nat.log_le_self 3 _).trans (Nat.le_add_right ..)))
  have hWS : Small id W := ((Small.const id 8).mul (hmS.pow 3)).mono fun i => by
    change 2^(L i * b i) ≤ 8*(m i)^3
    rw [Nat.mul_comm,pow_mul]
    exact AdaptiveWalshRecurrence.linearLabelCount_le (m i) (hmmin i)
  have hqS : Small id q := hWS.mono fun i => by
    change 2^(b i) ≤ 2^(L i*b i)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by have := hLmin i; omega))
  have hq : G q := ⟨hp.snd.fst,hqS.trans hw⟩
  have hL : G L := ⟨hp.snd.snd,hLS.trans hw⟩
  have hbS : Small id b := hqS.mono fun i => Nat.le_of_lt Nat.lt_two_pow_self
  have hb : G b := (hq.logtwo hqS).congr fun i => Nat.log_pow (by decide) _
  have hlabel := hL.mul hb
  have hW : G W := hlabel.twoPow (hLS.mul hbS) (hWS.trans hw)
  have hM := hm.add (Bench.Grain.wc 1)
  have hMS := hmS.add (Small.const id 1)
  have ht : G t := hM.div (Bench.Grain.wc 2)
  have htS : Small id t := hMS.mono fun _ => Nat.div_le_self _ _
  have hP : Small env.size (fun k => 2^(m k+1)) :=
    ((Small.self N).mul (Small.const N 16)).mono fun i => calc
      2^(m i+1) ≤ 2^(i+4) := Nat.pow_le_pow_right (by decide) (by have := AdaptiveWalshRecurrence.linearQueryCount_le i; change m i ≤ i+3 at this; omega)
      _ = _ := by simp [N,pow_add]
  have hB : G B := choose_ram hM ht htS hP
  have hr : G reserve := clog_ram hM hB hMS hP (fun _ => Nat.choose_le_two_pow ..)
  have hrle (i : ℕ) : reserve i ≤ m i+1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.choose_le_two_pow ..)
  have hslots : G slots := hr.twoPow (hMS.mono hrle) (hP.mono fun i => Nat.pow_le_pow_right (by decide) (hrle i))
  have hd : G d := (Bench.Grain.wc 2).add (hL.mul (hq.sub (Bench.Grain.wc 2)))
  have hA : G arity := (Bench.Grain.wc 2).mul ((hm.add hd).sub (Bench.Grain.wc 1))
  have hf : G f := (hk.sub (hr.add hlabel)).div hA
  have hlow : G low := hf.mul hA
  have htail : G tail := hk.sub hlow
  have hV : G volume := hlow.twoPow ((Small.self id).mono low_le)
    ((Small.self N).mono fun i => Nat.pow_le_pow_right (by decide) (low_le i))
  have hgBits (i : ℕ) : tail i-(reserve i+labelBits i) ≤ i := (Nat.sub_le ..).trans (Nat.sub_le ..)
  have hg : G groups := (htail.sub (hr.add hlabel)).twoPow ((Small.self id).mono hgBits)
    ((Small.self N).mono fun i => Nat.pow_le_pow_right (by decide) (hgBits i))
  have hact : env.Dry id w active := ((hk.cmp (Bench.Grain.wc 32)).dry.branch
    (((Bench.Grain.wc 0).cmp hf).dry) (Bench.Dry.wc 0)).congr fun i => by
      by_cases h : i<32 <;> simp [active,h]
  exact hp.pair ((ht.dry.pair (hb.dry.pair (hd.dry.pair hA.dry))).pair
    ((hB.dry.pair (hr.dry.pair hf.dry)).pair ((hlow.dry.pair (htail.dry.pair (hg.dry.pair hlabel.dry))).pair
    (((hW.dry.pair hB.dry).pair (hV.dry.pair hslots.dry)).pair hact))))

theorem fixed : ∃ (pr : Prog false w Output) (a b : ℕ), ∀ k : ℕ,
    (run pr k).OK (layout k) ((k+2)^a) ((2^k+2)^b) := by
  obtain ⟨e,he⟩ := dry
  obtain ⟨pr,C,b,h⟩ := he.unfold_bound
  have cost : Small (id : ℕ → ℕ) (fun k => C*((k+2)^e+1)) :=
    (Small.const id C).mul (((((Small.self id).add (Small.const id 2)).pow e)).add (Small.const id 1))
  obtain ⟨a,ha⟩ := cost
  exact ⟨pr,a,b,fun k => (h k).mono (ha k) le_rfl⟩

/-- A single closed width-only program, assembled by the RAM preparation combinators. -/
def plan : Prog false w Output := fixed.choose
def workDegree : ℕ := fixed.choose_spec.choose
def wordDegree : ℕ := fixed.choose_spec.choose_spec.choose

theorem plan_ok (k : ℕ) : (run plan k).OK (layout k) ((k+2)^workDegree) ((2^k+2)^wordDegree) :=
  fixed.choose_spec.choose_spec.choose_spec k

/-- The reserve is the bit length of the predecessor of the middle row count. -/
theorem reserve_width (k : ℕ) : reserve k=AdaptiveWalshRecurrence.widthBits (B k-1) := by
  have hm : 3 ≤ m k := le_max_left _ _
  have ht : 0<t k := by dsimp [t]; omega
  have hB : 2 ≤ B k := (middle_size k).symm ▸ Nat.two_le_centralBinom _ ht
  have hn : B k-1 ≠ 0 := by omega
  apply Nat.le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) (B k-1)
    dsimp [AdaptiveWalshRecurrence.widthBits]; omega
  · unfold AdaptiveWalshRecurrence.widthBits
    have h := Nat.pow_log_le_self 2 hn
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).2 (by omega)

theorem alphabet_le (k : ℕ) : q k ≤ 2*m k := by
  let u := AdaptiveWalshRecurrence.widthBits (m k-1)
  let g := AdaptiveWalshRecurrence.linearLabelGap (m k)
  have hL : 2 ≤ L k := le_max_left _ _
  have hg : 0<g := by change 0<L k-L k/2; omega
  have hu : 0<u := Nat.succ_pos _
  have hb : b k ≤ u := by
    change (u+g-1)/g ≤ u
    have hm := Nat.le_mul_of_pos_right u hg
    have h := (Nat.div_lt_iff_lt_mul hg).2 (show u+g-1<(u+1)*g by rw [Nat.succ_mul]; omega)
    omega
  have hm : 3 ≤ m k := le_max_left _ _
  calc
    q k ≤ 2^u := Nat.pow_le_pow_right (by decide) hb
    _ = 2^(Nat.log 2 (m k-1))*2 := pow_succ _ _
    _ ≤ 2*m k := by
      have h := Nat.pow_log_le_self 2 (show m k-1≠0 by omega)
      omega

theorem query_cube (k : ℕ) : (m k)^3 ≤ 27*(k+1) := by
  rcases k with _|k
  · decide
  · let a := 2^(Nat.log 2 (k+1)/3)
    have hpos : 0<a := Nat.two_pow_pos _
    have hm : m (k+1) ≤ 3*a := max_le (by omega) (by change a+1 ≤ _; omega)
    have ha : a^3 ≤ k+1 := by
      dsimp [a]
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self 2 (by omega))
    calc
      m (k+1)^3 ≤ (3*a)^3 := Nat.pow_le_pow_left hm _
      _ = 27*a^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ha.trans (Nat.le_succ _))

theorem overhead_sq (k : ℕ) : (reserve k+labelBits k+arity k)^2 ≤ 5400*(k+1) := by
  have hL : 2 ≤ L k := le_max_left _ _
  have hm : 3 ≤ m k := le_max_left _ _
  have hq := alphabet_le k
  have hb : b k ≤ q k := Nat.le_of_lt Nat.lt_two_pow_self
  have hr : reserve k ≤ m k+1 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.choose_le_two_pow ..)
  have hD : d k ≤ 2+L k*(2*m k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.sub_le (q k) 2).trans hq)) _
  have hA : arity k ≤ 2*(m k+d k) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hLb : labelBits k ≤ L k*(2*m k) := Nat.mul_le_mul_left _ (hb.trans hq)
  have hLm : 2*m k ≤ L k*m k := Nat.mul_le_mul_right _ hL
  have htot : reserve k+labelBits k+arity k ≤ 10*(L k*m k) := by
    nlinarith only [hD,hA,hLb,hLm,hm,hr]
  have hsq : (L k)^2 ≤ 2*m k := by
    change (max 2 (Nat.sqrt (Nat.log 3 (m k))))^2 ≤ _
    rcases le_total 2 (Nat.sqrt (Nat.log 3 (m k))) with h|h
    · rw [max_eq_right h]
      exact (Nat.sqrt_le' _).trans ((Nat.log_le_self _ _).trans (by omega))
    · rw [max_eq_left h]; omega
  calc
    _ ≤ (10*(L k*m k))^2 := Nat.pow_le_pow_left htot _
    _ = 100*((L k)^2*(m k)^2) := by ring
    _ ≤ 100*((2*m k)*(m k)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
    _ = 200*(m k)^3 := by ring
    _ ≤ 200*(27*(k+1)) := Nat.mul_le_mul_left _ (query_cube k)
    _ = _ := by ring

/-- The direct final butterfly has at most square-root many layers,
uniformly including widths where the adaptive branch is disabled. -/
theorem tail_sq (k : ℕ) : tail k^2 ≤ 5400*(k+1) := by
  have hh : tail k ≤ reserve k+labelBits k+arity k := by
    by_cases h : 0<f k
    · exact (scheduled_split k h).2.le
    · have hz : (k-(reserve k+labelBits k))/arity k=0 := Nat.eq_zero_of_not_pos h
      have ha : 0<arity k := by have : 3 ≤ m k := le_max_left _ _; dsimp [arity]; omega
      have hrest := (Nat.div_eq_zero_iff_lt ha).1 hz
      exact (Nat.sub_le ..).trans (by omega)
  exact (Nat.pow_le_pow_left hh _).trans (overhead_sq k)

/-- Beyond a single fixed cutoff the column count is positive and the
scheduled branch is selected. -/
theorem active_large {k : ℕ} (hk : 10800 ≤ k) : active k=1 := by
  have hh := overhead_sq k
  have hfit : reserve k+labelBits k+arity k ≤ k := by
    by_contra! hn
    have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt hn) 2
    have hr := Nat.mul_le_mul_right (k+1) hk
    nlinarith only [h,hh,hr]
  have ha : 0<arity k := by have : 3 ≤ m k := le_max_left _ _; dsimp [arity]; omega
  exact (active_iff k).2 ⟨by omega,Nat.div_pos (by omega : arity k ≤ k-(reserve k+labelBits k)) ha⟩

/-- The data-independent scheduler overhead for an active width. -/
theorem scheduler_bounds (k : ℕ) (hf : 0<f k) :
    FlatMiddleSchedulerRAM.chunks (B k) (slots k) ≤ 2 ∧
      FlatMiddleSchedulerRAM.peak (W k) (B k) (volume k) (slots k) (2^k) ≤ 10*2^k+20 := by
  have hB : 0<B k := by rw [middle_size]; exact Nat.centralBinom_pos _
  exact ⟨FlatMiddleSchedulerRAM.chunks_le_two hB (slots_fit k).2,
    FlatMiddleSchedulerRAM.peak_linear (Nat.two_pow_pos _) hB (Nat.two_pow_pos _)
      (slots_fit k).1 (Nat.two_pow_pos _) (scheduled_split k hf).1⟩

/-- The fixed polynomial width-planning bill eventually fits in one signal
length. This comparison also covers the unknown absolute compiler degree. -/
theorem eventually_plan_linear :
    ∀ᶠ k : ℕ in Filter.atTop, (run plan k).OK (layout k) (2^k) ((2^k+2)^wordDegree) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) workDegree
    (by norm_num : (1:ℝ)<2)).def (show (0:ℝ)<1/4 by norm_num)
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp h
  apply Filter.eventually_atTop.mpr
  refine ⟨n,fun k hk => (plan_ok k).mono ?_ le_rfl⟩
  have ha := hn (k+2) (by omega)
  change ‖((k+2:ℕ):ℝ)^workDegree‖ ≤ 1/4*‖(2:ℝ)^(k+2)‖ at ha
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_add] at ha
  have hh : ((k+2:ℕ):ℝ)^workDegree ≤ (2:ℝ)^k := by nlinarith only [ha]
  exact_mod_cast hh

theorem tail_real (k : ℕ) : (tail k : ℝ) ≤ 74*Real.sqrt ((k:ℝ)+1) := by
  have h : (tail k:ℝ)^2 ≤ 5400*((k:ℝ)+1) := by exact_mod_cast tail_sq k
  have hs := Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
  nlinarith only [h,hs, Real.sqrt_nonneg ((k:ℝ)+1),Nat.cast_nonneg (α:=ℝ) k]

end
end AdaptiveDFT.LinearMiddleWidthPlanRAM


