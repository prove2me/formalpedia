-- Prove2me | Definitions.hex_d1.hex_f9.Def_CMatch_IMA
-- name    : CMatch_IMA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:45:49.151447+00:00
-- url     : https://prove2.me/theorems/d1f90b10-7d9f-57aa-8b1b-049d2746de4b
-- title:
--   Catalytic matching: improvement search (part 1)
-- statement:
--   First part of the verified search for a Geelen improvement $(e,y)$ of the current evaluation: program, loop structure and inner loops. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def mkP (P : OPar) (pe pi py zf zu : ℕ) : OPar :=
  { P with pe := pe, pi := pi, py := py, zf := zf, zu := zu }
theorem adjM_mkP (x cat : List Bool) (n n2 : ℕ) (P : OPar) (a b c d e : ℕ) :
    adjM x cat n n2 (mkP P a b c d e) = adjM x cat n n2 P := rfl
theorem adjM_pert (x cat : List Bool) (n n2 : ℕ) (P : OPar) (e y : ℕ) :
    adjM x cat n n2 (P.pert e y) = adjM x cat n n2 P := rfl
theorem tutteZ_mkP0 (x cat : List Bool) (n : ℕ) (P : OPar) (hpe : P.pe = 0) (hzf : P.zf = 0)
    (a b c : ℕ) : tutteZ x cat n (gN2 n) (mkP P 0 a b 0 c) = tutteZ x cat n (gN2 n) P := by
  funext i j
  simp only [tutteZ, adjM_mkP]
  simp [mkP, aV, hpe, hzf]
theorem M1_mkP0 (x cat : List Bool) (n : ℕ) (P : OPar) (hpe : P.pe = 0) (hzf : P.zf = 0)
    (a b c : ℕ) : M1 x cat n (mkP P 0 a b 0 c) = M1 x cat n P := by
  unfold M1; rw [tutteZ_mkP0 x cat n P hpe hzf]; rfl
theorem tutteZ_mkP_pert (x cat : List Bool) (n : ℕ) (P : OPar) (hzf : P.zf = 0) (e y c : ℕ) :
    tutteZ x cat n (gN2 n) (mkP P 1 e y 0 c) = tutteZ x cat n (gN2 n) (P.pert e y) := by
  funext i j
  simp only [tutteZ, adjM_mkP, adjM_pert]
  simp [mkP, OPar.pert, aV, hzf]
theorem M1_mkP_pert (x cat : List Bool) (n : ℕ) (P : OPar) (hzf : P.zf = 0) (e y c : ℕ) :
    M1 x cat n (mkP P 1 e y 0 c) = M1 x cat n (P.pert e y) := by
  unfold M1; rw [tutteZ_mkP_pert x cat n P hzf]; rfl
theorem M1_apply (x cat : List Bool) (n : ℕ) (P : OPar) (i j : Fin P.N) :
    M1 x cat n P i j = ((tutteZ x cat n (gN2 n) P i.val j.val : ℤ) : ℚ) := rfl
theorem M1_zrc (x cat : List Bool) (n : ℕ) (P : OPar) (pe pi py u : ℕ) (hu : u < P.N) :
    M1 x cat n (mkP P pe pi py 1 u) = zrc (M1 x cat n (mkP P pe pi py 0 u)) ⟨u, hu⟩ := by
  funext i j
  change ((tutteZ x cat n (gN2 n) (mkP P pe pi py 1 u) i.val j.val : ℤ) : ℚ) =
    (if i = ⟨u, by exact hu⟩ ∨ j = ⟨u, by exact hu⟩ then 0 else
      ((tutteZ x cat n (gN2 n) (mkP P pe pi py 0 u) i.val j.val : ℤ) : ℚ))
  have hiff : (i = ⟨u, by exact hu⟩ ∨ j = ⟨u, by exact hu⟩) ↔ (i.val = u ∨ j.val = u) := by
    simp [Fin.ext_iff]
  by_cases h : i.val = u ∨ j.val = u
  · rw [if_pos (hiff.mpr h)]
    simp [tutteZ, mkP, h]
  · rw [if_neg (fun h' => h (hiff.mp h'))]
    have ha : ∀ a b, aV cat (gN2 n) (mkP P pe pi py 1 u) a b = aV cat (gN2 n) (mkP P pe pi py 0 u) a b :=
      fun _ _ => rfl
    simp only [tutteZ, adjM_mkP, ha]
    have h1 : ¬ ((mkP P pe pi py 1 u).zf ≠ 0 ∧ (i.val = (mkP P pe pi py 1 u).zu ∨ j.val = (mkP P pe pi py 1 u).zu)) := by
      simp [mkP]; tauto
    have h0 : ¬ ((mkP P pe pi py 0 u).zf ≠ 0 ∧ (i.val = (mkP P pe pi py 0 u).zu ∨ j.val = (mkP P pe pi py 0 u).zu)) := by
      simp [mkP]
    rw [if_neg h1, if_neg h0]; rfl
theorem mem_defi_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (u : Fin N) :
    u ∈ defi A ↔ (zrc A u).rank = A.rank := by
  simp [defi]
theorem rank_le_dim {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : A.rank ≤ N := by
  simpa using Matrix.rank_le_card_width A
theorem defi_card_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : (defi A).card ≤ N := by
  simpa using Finset.card_le_univ (defi A)
noncomputable def pot {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : ℕ := (N + 1) * A.rank + (defi A).card
theorem pot_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : pot A ≤ (N + 1) * N + N := by
  unfold pot
  have := rank_le_dim A
  have := defi_card_le A
  have : (N + 1) * A.rank ≤ (N + 1) * N := Nat.mul_le_mul_left _ (by assumption)
  omega
theorem lg_big (n : ℕ) : 4 * n * n + 4 * n + 4 < 2 ^ gLg n := by
  unfold gLg
  exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem two_pow_lg_le_B (n : ℕ) : 2 ^ gLg n ≤ 2 ^ gB n := by
  apply Nat.pow_le_pow_right (by norm_num); unfold gB; omega
theorem N2_lt_lg (n : ℕ) : 2 * n + 2 < 2 ^ gLg n := by
  have := lg_big n; nlinarith
theorem gY_le_B (n : ℕ) : gY n ≤ 2 ^ gB n := by
  have := N2_lt_lg n; have := two_pow_lg_le_B n; unfold gY gN2; omega
theorem pow8_le_B (n : ℕ) : (2 * n + 2) ^ 8 ≤ 2 ^ gB n := by
  have h := N2_lt_lg n
  have : (2 * n + 2) ^ 8 ≤ (2 ^ gLg n) ^ 8 := Nat.pow_le_pow_left h.le 8
  calc (2 * n + 2) ^ 8 ≤ (2 ^ gLg n) ^ 8 := this
    _ = 2 ^ gB n := by unfold gB; rw [← pow_mul]; ring_nf
theorem rank_K_bound (n N : ℕ) (hN : N ≤ 2 * n) :
    (N * (N * (2 ^ gB n) ^ 2) + 1) ^ N < 2 ^ gK n := by
  have hlg := lg_big n
  set lg := gLg n
  set b := gB n
  have h1 : N * (N * (2 ^ b) ^ 2) + 1 ≤ 2 ^ (lg + 2 * b) := by
    have hNN : N * N + 1 ≤ 2 ^ lg := by nlinarith
    have hX : 1 ≤ (2 ^ b) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    calc N * (N * (2 ^ b) ^ 2) + 1 ≤ (N * N + 1) * (2 ^ b) ^ 2 := by nlinarith
      _ ≤ 2 ^ lg * (2 ^ b) ^ 2 := Nat.mul_le_mul_right _ hNN
      _ = 2 ^ (lg + 2 * b) := by rw [pow_add, ← pow_mul, mul_comm b 2]
  have h2 : (N * (N * (2 ^ b) ^ 2) + 1) ^ N ≤ 2 ^ ((lg + 2 * b) * (2 * n)) := by
    calc (N * (N * (2 ^ b) ^ 2) + 1) ^ N ≤ (2 ^ (lg + 2 * b)) ^ N := Nat.pow_le_pow_left h1 N
      _ = 2 ^ ((lg + 2 * b) * N) := by rw [← pow_mul]
      _ ≤ 2 ^ ((lg + 2 * b) * (2 * n)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hN)
  have h3 : (lg + 2 * b) * (2 * n) < gK n := by
    have : 2 * n * (gLg n + 2 * gB n) + 2 ≤ gK n := by unfold gK gN2; omega
    have e : (lg + 2 * b) * (2 * n) = 2 * n * (gLg n + 2 * gB n) := by ring
    omega
  exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def ops : List (Op NR) → Prog NR
  | [] => .skip
  | o :: l => .seq (.op o) (ops l)
def runOps (x : List Bool) (w : ℕ) (l : List (Op NR)) (s : St NR) : St NR :=
  l.foldl (fun s o => o.sem x w s) s
theorem Terminates.ops' : ∀ (l : List (Op NR)) (s : St NR) (Q : St NR → Prop),
    Q (runOps x w l s) → Terminates x w (ops l) s Q l.length
  | [], s, Q, h => Terminates.skip h
  | o :: l, s, Q, h => by
    have := Terminates.ops' l (o.sem x w s) Q h
    have h2 := Terminates.seq (P := .op o) (Q := ops l) (s := s) (B₁ := 1)
      (M := fun s' => s' = o.sem x w s) (Terminates.op rfl le_rfl) (fun s' hs => hs ▸ this)
    show Terminates x w (.seq (.op o) (ops l)) s Q (l.length + 1)
    exact h2.mono (fun _ h => h) (by omega)
theorem setReg_reg (s : St NR) (r q : Reg) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  simp [setReg, Function.update_apply]
def oR (ob k : ℕ) : Reg := rg (ob + k)
theorem oR_val {ob k : ℕ} (h : ob + k < NR) : (oR ob k).val = ob + k := rg_val h
theorem reg_eq_iff (q r : Reg) : q = r ↔ q.val = r.val := Fin.ext_iff
theorem Terminates.forUp2 {i n : Reg} {body : Prog NR} (I : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hIi : ∀ k s, k < N → I (k + 1) s → s.reg i = k → I (k + 1) (setReg s i (k + 1)))
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) s' ∧ s'.reg i = k ∧ s'.reg n = N) B) :
    ∀ k₀ s, k₀ ≤ N → I k₀ s → s.reg i = k₀ → s.reg n = N →
      Terminates x w (CatalyticMatching.Impl.forUp i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N - k₀ + 1) * (B + 2)) := by
  intro k₀ s hk₀ hI hi hn
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ I k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      have h1 := hbody k s hkN hIk hik hnk
      refine (Terminates.seq h1 (fun s' hs' => Terminates.op ?_ le_rfl)).mono (fun s' h => h) le_rfl
      obtain ⟨hI', hi', hn'⟩ := hs'
      have hv : (s'.reg i + 1) % 2 ^ w = k + 1 := by
        rw [hi']; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨k + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Op.sem, hv]; exact hIi k s' hkN hI' hi'
      · simp [Op.sem, setReg, hv]
      · simp [Op.sem, setReg, Function.update_of_ne hin.symm, hn']
      · simp [Op.sem, setReg, hv]; omega)
    s ⟨k₀, hk₀, hI, hi, hn⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    have : k = N := by omega
    subst this
    exact ⟨hIk, hik, hnk⟩
  · simp [hi]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem StdPre.globals {n : ℕ} {s : St NR} (h : StdPre x w n s) : Globals n s := h.2.2.1
theorem StdPre.rok {n : ℕ} {s : St NR} (h : StdPre x w n s) : RegOK w s := h.2.2.2.1
theorem StdPre.heads {n : ℕ} {s : St NR} (h : StdPre x w n s) : HeadsOK x s := h.2.2.2.2.1
def wB (n C : ℕ) : ℕ := 2 ^ gB n + C + gK n + 16
theorem wB_pow_lt {n C k : ℕ} (hk : k ≤ 8) (h : WideOK n C w) : wB n C ^ k < 2 ^ w := by
  have h16 : 16 ≤ wB n C := Nat.le_add_left _ _
  have h1 : 1 ≤ wB n C := by omega
  have : wB n C ^ k ≤ wB n C ^ 8 := Nat.pow_le_pow_right h1 hk
  have h' : wB n C ^ 8 < 2 ^ w := h
  exact lt_of_le_of_lt this h'
theorem wB_lt {n C : ℕ} (h : WideOK n C w) : wB n C < 2 ^ w := by
  simpa using wB_pow_lt (k := 1) (by norm_num) h
theorem OParOK.N_le {n : ℕ} {P : OPar} (h : OParOK n w P) : P.N ≤ 2 * n := by
  obtain ⟨h1, h2, _⟩ := h; omega
theorem tutteZ_bound {n : ℕ} {P : OPar} (h : OParOK n w P) (cat : List Bool) (i j : ℕ) :
    |tutteZ x cat n (gN2 n) P i j| ≤ 2 ^ gB n := by
  obtain ⟨_, _, _, hsp, _, _, _, _, _, hsw, hpy⟩ := h
  have haV : ∀ a b, aV cat (gN2 n) P a b ≤ 2 ^ gB n := by
    intro a b
    unfold aV srcV
    split_ifs
    · exact hpy
    · have := bitsVal_lt cat P.sw (P.sb + (a * gN2 n + b) * P.st)
      omega
  have hpos : (0 : ℤ) ≤ 2 ^ gB n := pow_nonneg (by norm_num) _
  have key : tutteZ x cat n (gN2 n) P i j = 0 ∨ tutteZ x cat n (gN2 n) P i j = (aV cat (gN2 n) P i j : ℤ) ∨
      tutteZ x cat n (gN2 n) P i j = -(aV cat (gN2 n) P j i : ℤ) := by
    unfold tutteZ; split_ifs <;> simp
  have c1 : ((aV cat (gN2 n) P i j : ℕ) : ℤ) ≤ 2 ^ gB n := by exact_mod_cast haV i j
  have c2 : ((aV cat (gN2 n) P j i : ℕ) : ℤ) ≤ 2 ^ gB n := by exact_mod_cast haV j i
  rcases key with h0 | h0 | h0 <;> rw [h0]
  · rw [abs_zero]; exact hpos
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact c1
  · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact c2
theorem rank1 {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} (hE : EngOK E) (hR : RankOK E R)
    (hO : OracleOK ent1 ent2) (hCB : CharpolyRevBound) (hRV : RankViaCharpolyRev)
    {n : ℕ} {s : St NR} (hS : StdPre x w n s) (hP : OParOK n w (opar s)) {out : Reg} {tb : ℕ}
    (htb : 64 ≤ tb) (htb2 : tb + rkScr + oScr ≤ NR) (hout : 64 ≤ out.val)
    (hout2 : ¬ Scr tb (rkScr + oScr) out) :
    Terminates x w (R.rank ent1 oScr out tb) s
      (fun s' => s'.reg out = (M1 x s.cat n (opar s)).rank ∧ RkPost x w tb (rkScr + oScr) out s s')
      (rkCost (opar s).N (gK n) (s.cat.length + w + entCost x.length s.cat.length w + 2)) := by
  have hp2 : 0 < 2 ^ gB n := by positivity
  have hG := hS.globals
  obtain ⟨hn1, hxl, _, hrok, hhd, hU, hW⟩ := hS
  have hK : s.reg RK = gK n := hG.2.2.2.2.2.2.1
  have hEB : s.reg REB = gEB n := hG.2.2.2.2.2.2.2.2.1
  have hNd : (opar s).N ≤ 2 * n := hP.N_le
  have hNdim : s.reg RDim = (opar s).N := rfl
  have hb8 := pow8_le_B n
  have hBw := wB_lt hW
  have hsz : E.size (opar s).N (gK n) ≤ gESZ n := by
    have := hE.size_le (opar s).N (gK n)
    unfold gESZ gN2
    have : ((opar s).N + 2) ^ 3 ≤ (2 * n + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc E.size (opar s).N (gK n) ≤ 64 * ((opar s).N + 2) ^ 3 * (gK n + 1) := by assumption
      _ ≤ 64 * (2 * n + 3) ^ 3 * (gK n + 1) := by gcongr
  have hN2b : (opar s).N + 2 ≤ 2 ^ gB n := by
    have : 2 * n + 2 ≤ (2 * n + 2) ^ 8 := Nat.le_self_pow (by norm_num) _
    omega
  have hRk := hR.rank hCB hRV x w ent1 oScr (OInv n s) (tutteZ x s.cat n (gN2 n) (opar s))
    (2 ^ gB n) (entCost x.length s.cat.length w) out tb s
  rw [hK] at hRk
  refine hRk ?_ (hO.ent1 x w n s ⟨hn1, hxl, hG, hrok, hhd, hU, hW⟩ hP)
    (fun i j _ _ => tutteZ_bound hP s.cat i j) ?_ (rank_K_bound n _ hNd)
  · refine ⟨htb, htb2, hout2, hout, ?_, ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩, hrok, hhd, ?_, ?_, ?_, ?_⟩
    · intro s1 s2 h1 h2 h3 h4 h5
      refine ⟨fun q hq => ?_, h3.trans h1.2.1, fun i hi => ?_⟩
      · rw [h2 q (by simp; intro h; rw [h] at hq; omega) (by unfold Scr; omega)]; exact h1.1 q hq
      · rw [h5 i (Or.inl (by rw [hEB]; exact hi))]; exact h1.2.2 i hi
    · rw [hK]; unfold gK; omega
    · rw [hEB, hK, hNdim]; unfold gU at hU; omega
    · unfold wB at hBw; omega
    · have : (s.reg RDim + 2) ^ 3 ≤ wB n s.cat.length ^ 3 :=
        Nat.pow_le_pow_left (by rw [hNdim]; unfold wB; omega) 3
      have := wB_pow_lt (n := n) (C := s.cat.length) (k := 3) (by norm_num) hW
      omega
  · have h4 : 4 * ((opar s).N + 1) ≤ 2 ^ gB n := by
      have : 4 * (2 * n + 1) ≤ (2 * n + 2) ^ 8 := by
        have : (2 * n + 2) ^ 2 ≤ (2 * n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        nlinarith
      omega
    have h5 : 4 * ((opar s).N + 1) * (2 ^ gB n + 1) ^ 2 ≤ wB n s.cat.length ^ 3 := by
      have hb : 2 ^ gB n + 1 ≤ wB n s.cat.length := by unfold wB; omega
      calc 4 * ((opar s).N + 1) * (2 ^ gB n + 1) ^ 2 ≤ wB n s.cat.length * wB n s.cat.length ^ 2 := by
            gcongr; unfold wB; omega
        _ = wB n s.cat.length ^ 3 := by ring
    have := wB_pow_lt (n := n) (C := s.cat.length) (k := 3) (by norm_num) hW
    show 4 * (s.reg RDim + 1) * (2 ^ gB n + 1) ^ 2 < 2 ^ w
    rw [hNdim]; omega
theorem ent1Call {ent1 ent2 : EntCode} (hO : OracleOK ent1 ent2)
    {n : ℕ} {s : St NR} (hS : StdPre x w n s) (hP : OParOK n w (opar s))
    (ei ej osg omag osh : Reg) (ob : ℕ) (hob : ob + oScr ≤ NR) (hob64 : 64 ≤ ob)
    (hsc : ∀ q ∈ [ei, ej, osg, omag, osh], ¬ Scr ob oScr q) (hnd : [ei, ej, osg, omag, osh].Nodup)
    (hi : s.reg ei < (opar s).N) (hj : s.reg ej < (opar s).N) :
    Terminates x w (ent1 ei ej osg omag osh ob) s
      (fun s' => entVal (s'.reg osg) (s'.reg omag) (s'.reg osh) =
          tutteZ x s.cat n (gN2 n) (opar s) (s.reg ei) (s.reg ej) ∧
        s'.reg osh = 0 ∧
        Frame (fun q => q = osg ∨ q = omag ∨ q = osh ∨ Scr ob oScr q) s s' ∧
        RegOK w s' ∧ HeadsOK x s' ∧ 2 * s'.reg omag < 2 ^ w)
      (entCost x.length s.cat.length w) :=
  hO.ent1 x w n s hS hP ei ej osg omag osh ob s hob hob64
    (fun s₁ s₂ h1 h2 h3 _ => ⟨fun q hq => by rw [h2 q (by unfold Scr; omega)]; exact h1.1 q hq,
      by rw [h3]; exact h1.2.1, fun i hi => by rw [h3]; exact h1.2.2 i hi⟩)
    hsc hnd ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩ hS.rok hS.heads hi hj
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
structure FS (x : List Bool) (w : ℕ) (M : Reg → Prop) (s0 s : St NR) : Prop where
  cat : s.cat = s0.cat
  out : s.out = s0.out
  rok : RegOK w s
  hd : HeadsOK x s
  fr : ∀ q, ¬ M q → s.reg q = s0.reg q
theorem FS.refl (M : Reg → Prop) {s : St NR} (h1 : RegOK w s) (h2 : HeadsOK x s) : FS x w M s s :=
  ⟨rfl, rfl, h1, h2, fun _ _ => rfl⟩
theorem FS.setReg {M : Reg → Prop} {s0 s : St NR} (h : FS x w M s0 s) {r : Reg} (hr : M r) {v : ℕ}
    (hv : v < 2 ^ w) : FS x w M s0 (setReg s r v) :=
  ⟨h.cat, h.out, h.rok.setReg hv, h.hd, fun q hq => by
    rw [setReg_reg_ne _ _ (fun h' => hq (by rw [h']; exact hr))]; exact h.fr q hq⟩
def RegOp (M : Reg → Prop) : Op NR → Prop
  | .inc r => M r
  | .dec r => M r
  | .clr r => M r
  | .mov r _ => M r
  | .add r _ => M r
  | .sub r _ => M r
  | _ => False
theorem FS.sem {M : Reg → Prop} {s0 s : St NR} (h : FS x w M s0 s) (o : Op NR) (ho : RegOp M o) :
    FS x w M s0 (o.sem x w s) := by
  have hp : 0 < 2 ^ w := by positivity
  cases o with
  | inc r => exact h.setReg ho (Nat.mod_lt _ hp)
  | dec r => exact h.setReg ho (lt_of_le_of_lt (Nat.sub_le _ _) (h.rok r))
  | clr r => exact h.setReg ho hp
  | mov r t => exact h.setReg ho (h.rok t)
  | add r t => exact h.setReg ho (Nat.mod_lt _ hp)
  | sub r t => exact h.setReg ho (lt_of_le_of_lt (Nat.sub_le _ _) (h.rok r))
  | _ => exact ho.elim
theorem FS.runOps {M : Reg → Prop} {s0 : St NR} : ∀ (l : List (Op NR)) (s : St NR),
    FS x w M s0 s → (∀ o ∈ l, RegOp M o) → FS x w M s0 (runOps x w l s)
  | [], s, h, _ => h
  | o :: l, s, h, hl => by
    have := FS.runOps l (o.sem x w s) (h.sem o (hl o (by simp))) (fun o' ho' => hl o' (by simp [ho']))
    simpa [CatalyticMatching.Impl.runOps] using this
theorem FS.mono {M M' : Reg → Prop} {s0 s : St NR} (h : FS x w M s0 s) (hM : ∀ q, M q → M' q) :
    FS x w M' s0 s :=
  ⟨h.cat, h.out, h.rok, h.hd, fun q hq => h.fr q (fun h' => hq (hM q h'))⟩
theorem FS.trans {M : Reg → Prop} {s0 s1 s2 : St NR} (h1 : FS x w M s0 s1) (h2 : FS x w M s1 s2) :
    FS x w M s0 s2 :=
  ⟨h2.cat.trans h1.cat, h2.out.trans h1.out, h2.rok, h2.hd, fun q hq => (h2.fr q hq).trans (h1.fr q hq)⟩
def Is5 (q : Reg) : Prop := q.val = 22 ∨ q.val = 23 ∨ q.val = 24 ∨ q.val = 25 ∨ q.val = 26
def LowSame (s0 s : St NR) : Prop := ∀ q : Reg, q.val < 64 → ¬ Is5 q → s.reg q = s0.reg q
theorem opar_of_low {s0 s : St NR} (h : LowSame s0 s) :
    opar s = mkP (opar s0) (s.reg RPe) (s.reg RPi) (s.reg RPy) (s.reg RZf) (s.reg RZu) := by
  have e : ∀ k (hk : k < 64), ¬ (k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26) →
      s.reg (rg k) = s0.reg (rg k) := by
    intro k hk hk5
    have hNR : NR = 512 := rfl
    apply h (rg k) (by rw [rg_val (by omega)]; exact hk)
    unfold Is5; rw [rg_val (by omega)]; exact hk5
  simp only [opar, mkP, RDim, RDd, RSb, RSt, RSw, RSp, RMf, RMb, RMst, RWb, RWst, RWw, RMd, RMi, RMj,
    RPe, RPi, RPy, RZf, RZu]
  rw [e 16 (by norm_num) (by omega), e 17 (by norm_num) (by omega), e 18 (by norm_num) (by omega),
    e 19 (by norm_num) (by omega), e 20 (by norm_num) (by omega), e 21 (by norm_num) (by omega),
    e 27 (by norm_num) (by omega), e 28 (by norm_num) (by omega), e 29 (by norm_num) (by omega),
    e 30 (by norm_num) (by omega), e 31 (by norm_num) (by omega), e 32 (by norm_num) (by omega),
    e 33 (by norm_num) (by omega), e 34 (by norm_num) (by omega), e 35 (by norm_num) (by omega)]
theorem globals_of_low {n : ℕ} {s0 s : St NR} (h : LowSame s0 s) (hG : Globals n s0) : Globals n s := by
  have e : ∀ k (hk : k < 22), s.reg (rg k) = s0.reg (rg k) := by
    intro k hk
    have hNR : NR = 512 := rfl
    apply h (rg k) (by rw [rg_val (by omega)]; omega)
    unfold Is5; rw [rg_val (by omega)]; omega
  unfold Globals at *
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg] at *
  rw [e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num),
    e 6 (by norm_num), e 7 (by norm_num), e 8 (by norm_num), e 9 (by norm_num), e 10 (by norm_num),
    e 11 (by norm_num), e 12 (by norm_num), e 13 (by norm_num), e 14 (by norm_num)]
  exact hG
theorem stdPre_of_FS {n : ℕ} {M : Reg → Prop} {s0 s : St NR} (h : FS x w M s0 s) (hl : LowSame s0 s)
    (hS : StdPre x w n s0) : StdPre x w n s := by
  obtain ⟨h1, h2, h3, _, _, h6, h7⟩ := hS
  refine ⟨h1, h2, globals_of_low hl h3, h.rok, h.hd, ?_, ?_⟩ <;> rw [h.cat] <;> assumption
theorem oparOK_mkP {n : ℕ} {P : OPar} (h : OParOK n w P) {pe pi py zf zu : ℕ} (hpe : pe ≤ 1)
    (hzf : zf ≤ 1) (hpy : py ≤ 2 ^ gB n) : OParOK n w (mkP P pe pi py zf zu) := by
  obtain ⟨a1, a2, a3, a4, _, _, a7, a8, a9, a10, _⟩ := h
  exact ⟨a1, a2, a3, a4, hpe, hzf, a7, a8, a9, a10, hpy⟩
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
section
variable (R : RankOps) (ent1 : EntCode) (rf re ry rk ru : Reg) (ob rb : ℕ)
abbrev fSvPi := oR ob 0
abbrev fSvPy := oR ob 1
abbrev fSvZu := oR ob 2
abbrev fR0 := oR ob 3
abbrev fI := oR ob 4
abbrev fJ := oR ob 5
abbrev fEb := oR ob 6
abbrev fE := oR ob 7
abbrev fK := oR ob 8
abbrev fR1 := oR ob 9
abbrev fU := oR ob 10
abbrev fRa := oR ob 11
abbrev fRb := oR ob 12
abbrev fTa := oR ob 13
abbrev fTb := oR ob 14
abbrev fSub := oR ob 15
abbrev fFound := oR ob 16
abbrev fUu := oR ob 17
abbrev fOsg := oR ob 18
abbrev fOmag := oR ob 19
abbrev fOsh := oR ob 20
abbrev fTmp := oR ob 21
def absDiff (t a b tmp : Reg) : List (Op NR) := [.mov t a, .sub t b, .mov tmp b, .sub tmp a, .add t tmp]
def uOps1 : List (Op NR) := [.clr RPe, .clr RZf, .inc RZf, .mov RZu (fU ob)]
def uOps2 : List (Op NR) := [.clr RPe, .inc RPe]
def uOps3 : List (Op NR) :=
  absDiff (fTa ob) (fRa ob) (fR0 ob) (fTmp ob) ++ absDiff (fTb ob) (fRb ob) (fR1 ob) (fTmp ob)
def uTail : Prog NR :=
  .ite (.zero (fTa ob)) (.ite (.zero (fTb ob)) .skip (.op (.clr (fSub ob))))
    (.ite (.zero (fTb ob)) (ops [.clr (fFound ob), .inc (fFound ob), .mov (fUu ob) (fU ob)]) .skip)
def uBody : Prog NR :=
  .seq (ops (uOps1 ob)) (.seq (R.rank ent1 oScr (fRa ob) rb) (.seq (ops uOps2)
    (.seq (R.rank ent1 oScr (fRb ob) rb) (.seq (ops (uOps3 ob)) (uTail ob)))))
def recK : List (Op NR) := [.clr rf, .inc rf, .mov re (fE ob), .mov ry RPy, .clr rk]
def recD : List (Op NR) :=
  [.clr rf, .inc rf, .mov re (fE ob), .mov ry RPy, .clr rk, .inc rk, .mov ru (fUu ob)]
def yOps1 : List (Op NR) := [.clr RPe, .inc RPe, .mov RPi (fE ob), .mov RPy (fK ob), .inc RPy, .clr RZf]
def yOps2 : List (Op NR) := [.clr (fSub ob), .inc (fSub ob), .clr (fFound ob), .clr (fU ob)]
def yDefi : Prog NR :=
  .seq (ops (yOps2 ob)) (.seq (forUp (fU ob) RDim (uBody R ent1 ob rb))
    (.ite (.zero (fSub ob)) .skip (.ite (.zero (fFound ob)) .skip (ops (recD rf re ry rk ru ob)))))
def yBody : Prog NR :=
  .seq (ops (yOps1 ob)) (.seq (R.rank ent1 oScr (fR1 ob) rb)
    (.ite (.lt (fR0 ob) (fR1 ob)) (ops (recK rf re ry rk ob))
      (.ite (.lt (fR1 ob) (fR0 ob)) .skip (yDefi R ent1 rf re ry rk ru ob rb))))
def jOps1 : List (Op NR) :=
  [.mov (fE ob) (fEb ob), .add (fE ob) (fJ ob), .clr RPe, .inc RPe, .mov RPi (fE ob), .clr RPy,
   .inc RPy, .clr RZf]
def jInner : Prog NR :=
  .seq (ops (jOps1 ob)) (.seq (ent1 (fI ob) (fJ ob) (fOsg ob) (fOmag ob) (fOsh ob) rb)
    (.ite (.zero (fOmag ob)) .skip
      (.seq (ops [.clr (fK ob)]) (forUp (fK ob) RY (yBody R ent1 rf re ry rk ru ob rb)))))
def jBody : Prog NR := .ite (.lt (fI ob) (fJ ob)) (jInner R ent1 rf re ry rk ru ob rb) .skip
def iBody : Prog NR :=
  .seq (ops [.clr (fJ ob)]) (.seq (forUp (fJ ob) RDim (jBody R ent1 rf re ry rk ru ob rb))
    (ops [.add (fEb ob) RN2]))
def fOps0 : List (Op NR) := [.mov (fSvPi ob) RPi, .mov (fSvPy ob) RPy, .mov (fSvZu ob) RZu, .clr rf]
def fOpsEnd : List (Op NR) :=
  [.clr RPe, .clr RZf, .mov RPi (fSvPi ob), .mov RPy (fSvPy ob), .mov RZu (fSvZu ob)]
def findImpI : Prog NR :=
  .seq (ops (fOps0 rf ob)) (.seq (R.rank ent1 oScr (fR0 ob) rb)
    (.seq (ops [.clr (fI ob), .clr (fEb ob)])
      (.seq (forUp (fI ob) RDim (iBody R ent1 rf re ry rk ru ob rb)) (ops (fOpsEnd ob)))))
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
abbrev rTot : ℕ := rkScr + oScr
structure FC (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (x : List Bool) (w n : ℕ) (s0 : St NR)
    (rf re ry rk ru : Reg) (ob rb : ℕ) : Prop where
  hE : EngOK E
  hR : RankOK E R
  hO : OracleOK ent1 ent2
  hCB : CharpolyRevBound
  hRV : RankViaCharpolyRev
  hS : StdPre x w n s0
  hP : OParOK n w (opar s0)
  hpe : (opar s0).pe = 0
  hzf : (opar s0).zf = 0
  hob : 64 ≤ ob
  hob2 : ob + 32 ≤ NR
  hrb : 64 ≤ rb
  hrb2 : rb + rTot ≤ NR
  hdis : ob + 32 ≤ rb ∨ rb + rTot ≤ ob
  hout : ∀ q ∈ [rf, re, ry, rk, ru], 64 ≤ q.val ∧ ¬ Scr ob 32 q ∧ ¬ Scr rb rTot q
  hnd : [rf, re, ry, rk, ru].Nodup
def ModTop (rf re ry rk ru : Reg) (ob rb : ℕ) (q : Reg) : Prop :=
  Is5 q ∨ q ∈ [rf, re, ry, rk, ru] ∨ Scr ob 32 q ∨ Scr rb rTot q
def ModL (l : List Reg) (rb : ℕ) (q : Reg) : Prop := q ∈ l ∨ Scr rb rTot q
section
variable {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {x : List Bool} {w n : ℕ} {s0 : St NR}
  {rf re ry rk ru : Reg} {ob rb : ℕ}
theorem FC.low (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {s : St NR}
    (h : FS x w (ModTop rf re ry rk ru ob rb) s0 s) : LowSame s0 s := by
  intro q hq h5
  apply h.fr q
  rintro (h1 | h1 | h1 | h1)
  · exact h5 h1
  · have := (hc.hout q h1).1; omega
  · unfold Scr at h1; have := hc.hob; omega
  · unfold Scr at h1; have := hc.hrb; omega
theorem FC.std (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {s : St NR}
    (h : FS x w (ModTop rf re ry rk ru ob rb) s0 s) : StdPre x w n s :=
  stdPre_of_FS h (hc.low h) hc.hS
theorem FC.oparEq (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {s : St NR}
    (h : FS x w (ModTop rf re ry rk ru ob rb) s0 s) :
    opar s = mkP (opar s0) (s.reg RPe) (s.reg RPi) (s.reg RPy) (s.reg RZf) (s.reg RZu) :=
  opar_of_low (hc.low h)
def RCost (x : List Bool) (w n : ℕ) (s0 : St NR) : ℕ :=
  rkCost (opar s0).N (gK n) (s0.cat.length + w + entCost x.length s0.cat.length w + 2)
theorem FC.rank (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {s : St NR}
    (h : FS x w (ModTop rf re ry rk ru ob rb) s0 s) (hpe : s.reg RPe ≤ 1) (hzf : s.reg RZf ≤ 1)
    (hpy : s.reg RPy ≤ 2 ^ gB n) {k : ℕ} (hk : k < 32) :
    Terminates x w (R.rank ent1 oScr (oR ob k) rb) s
      (fun s' => s'.reg (oR ob k) =
          (M1 x s0.cat n (mkP (opar s0) (s.reg RPe) (s.reg RPi) (s.reg RPy) (s.reg RZf) (s.reg RZu))).rank ∧
        FS x w (ModL [oR ob k] rb) s s')
      (RCost x w n s0) := by
  have hS := hc.std h
  have hop := hc.oparEq h
  have hP : OParOK n w (opar s) := by rw [hop]; exact oparOK_mkP hc.hP hpe hzf hpy
  have hv : (oR ob k).val = ob + k := oR_val (by have := hc.hob2; omega)
  have hT := rank1 hc.hE hc.hR hc.hO hc.hCB hc.hRV hS hP (out := oR ob k) (tb := rb) hc.hrb hc.hrb2
    (by rw [hv]; have := hc.hob; omega)
    (by unfold Scr; rw [hv]; have hd : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
        show ¬ (rb ≤ ob + k ∧ ob + k < rb + 216); omega)
  have hN : (opar s).N = (opar s0).N := by rw [hop]; rfl
  unfold RCost
  refine hT.mono ?_ (le_of_eq (by rw [hN, h.cat]))
  rintro s' ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ⟨h3, h4, h5, h6, fun q hq => h2 q ?_ ?_⟩⟩
  · rw [h1, hop, h.cat]
  · intro e; exact hq (Or.inl (by simp [e]))
  · intro e; exact hq (Or.inr e)
theorem FC.ent (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {s : St NR}
    (h : FS x w (ModTop rf re ry rk ru ob rb) s0 s) (hpe : s.reg RPe ≤ 1) (hzf : s.reg RZf ≤ 1)
    (hpy : s.reg RPy ≤ 2 ^ gB n) (hi : s.reg (fI ob) < (opar s0).N) (hj : s.reg (fJ ob) < (opar s0).N) :
    Terminates x w (ent1 (fI ob) (fJ ob) (fOsg ob) (fOmag ob) (fOsh ob) rb) s
      (fun s' => entVal (s'.reg (fOsg ob)) (s'.reg (fOmag ob)) (s'.reg (fOsh ob)) =
          tutteZ x s0.cat n (gN2 n) (mkP (opar s0) (s.reg RPe) (s.reg RPi) (s.reg RPy) (s.reg RZf) (s.reg RZu))
            (s.reg (fI ob)) (s.reg (fJ ob)) ∧
        s'.reg (fOsh ob) = 0 ∧ FS x w (ModL [fOsg ob, fOmag ob, fOsh ob] rb) s s')
      (entCost x.length s0.cat.length w) := by
  have hS := hc.std h
  have hop := hc.oparEq h
  have hP : OParOK n w (opar s) := by rw [hop]; exact oparOK_mkP hc.hP hpe hzf hpy
  have hob2 := hc.hob2
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hrb2 : rb + 216 ≤ 512 := hc.hrb2
  have hNR : NR = 512 := rfl
  have hv : ∀ k, k < 32 → (oR ob k).val = ob + k := fun k hk => oR_val (by omega)
  have hN : (opar s).N = (opar s0).N := by rw [hop]; rfl
  have hT := ent1Call hc.hO hS hP (fI ob) (fJ ob) (fOsg ob) (fOmag ob) (fOsh ob) rb (by show rb + 24 ≤ 512; omega) hc.hrb
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      unfold Scr; simp only [oScr]
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        simp only [fI, fJ, fOsg, fOmag, fOsh] <;> rw [hv _ (by norm_num)] <;> omega)
    (by
      have e : [fI ob, fJ ob, fOsg ob, fOmag ob, fOsh ob] = [4, 5, 18, 19, 20].map (oR ob) := rfl
      rw [e]
      refine List.Nodup.map_on ?_ (by decide)
      intro a ha b hb hab
      have ha' : a < 32 := by simp at ha; omega
      have hb' : b < 32 := by simp at hb; omega
      have := congrArg Fin.val hab
      rw [hv a ha', hv b hb'] at this; omega)
    (by rw [hN]; exact hi) (by rw [hN]; exact hj)
  rw [h.cat] at hT
  refine hT.mono ?_ le_rfl
  rintro s' ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7, _⟩
  refine ⟨?_, h2, ⟨h4, h5, h6, h7, fun q hq => h3 q ?_⟩⟩
  · rw [h1, hop]
  · rintro (e | e | e | e)
    · exact hq (Or.inl (by simp [e]))
    · exact hq (Or.inl (by simp [e]))
    · exact hq (Or.inl (by simp [e]))
    · exact hq (Or.inr (scr_mono e (by norm_num)))
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem rg_eq_rg {a b : ℕ} (ha : a < NR) (hb : b < NR) : rg a = rg b ↔ a = b := by
  constructor
  · intro h; have := congrArg Fin.val h; rwa [rg_val ha, rg_val hb] at this
  · rintro rfl; rfl
theorem ite_ne_n {α : Sort*} {a b : ℕ} (h : a ≠ b) (u v : α) : (if a = b then u else v) = v := if_neg h
theorem runOps_cons (o : Op NR) (l : List (Op NR)) (s : St NR) :
    runOps x w (o :: l) s = runOps x w l (o.sem x w s) := rfl
theorem runOps_nil (s : St NR) : runOps x w [] s = s := rfl
theorem absd_zero {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ((a - b) + (b - a)) % 2 ^ w = 0 ↔ a = b := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem one_mod_pow {w : ℕ} (hw : 1 ≤ w) : 1 % 2 ^ w = 1 :=
  Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
theorem ModL_top {l : List Reg} {rb : ℕ} {M : Reg → Prop} (hl : ∀ r ∈ l, M r)
    (hs : ∀ q, Scr rb rTot q → M q) : ∀ q, ModL l rb q → M q := by
  rintro q (h | h)
  · exact hl q h
  · exact hs q h
theorem ModL_sub {l l' : List Reg} {rb : ℕ} (h : ∀ r ∈ l, r ∈ l') : ∀ q, ModL l rb q → ModL l' rb q := by
  rintro q (h1 | h1)
  · exact Or.inl (h q h1)
  · exact Or.inr h1
theorem oR_scr {ob k : ℕ} (hk : k < 32) (h : ob + 32 ≤ NR) : Scr ob 32 (oR ob k) := scr_rg hk h
theorem is5_RPe : Is5 RPe := by unfold Is5 RPe rg; simp
theorem is5_RPi : Is5 RPi := by unfold Is5 RPi rg; simp
theorem is5_RPy : Is5 RPy := by unfold Is5 RPy rg; simp
theorem is5_RZf : Is5 RZf := by unfold Is5 RZf rg; simp
theorem is5_RZu : Is5 RZu := by unfold Is5 RZu rg; simp
theorem FS.top {s0 : St NR} {rf re ry rk ru : Reg} {ob rb : ℕ}
    {l : List Reg} {s1 s : St NR} (h0 : FS x w (ModTop rf re ry rk ru ob rb) s0 s1)
    (h1 : FS x w (ModL l rb) s1 s) (hl : ∀ r ∈ l, ModTop rf re ry rk ru ob rb r) :
    FS x w (ModTop rf re ry rk ru ob rb) s0 s :=
  h0.trans (h1.mono (ModL_top hl (fun q hq => Or.inr (Or.inr (Or.inr hq)))))
def inD {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (u : ℕ) : Prop := ∃ h : u < N, (⟨u, h⟩ : Fin N) ∈ defi A
theorem inD_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) {u : ℕ} (h : u < N) :
    inD A u ↔ (zrc A ⟨u, h⟩).rank = A.rank := by
  unfold inD; rw [← mem_defi_iff]
  exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h, h2⟩⟩
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
@[simp] theorem RPe_val : RPe.val = 22 := rfl
@[simp] theorem RPi_val : RPi.val = 23 := rfl
@[simp] theorem RPy_val : RPy.val = 24 := rfl
@[simp] theorem RZf_val : RZf.val = 25 := rfl
@[simp] theorem RZu_val : RZu.val = 26 := rfl
@[simp] theorem im_RDim_val : RDim.val = 16 := rfl
@[simp] theorem RY_val : RY.val = 10 := rfl
@[simp] theorem RN2_val : RN2.val = 2 := rfl
theorem notModL {l : List Reg} {rb : ℕ} {q : Reg} (h1 : ∀ r ∈ l, q.val ≠ r.val) (h2 : ¬ Scr rb rTot q) :
    ¬ ModL l rb q := by
  rintro (h | h)
  · exact h1 q h rfl
  · exact h2 h
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
theorem w_pos_of_wide {n C w : ℕ} (h : WideOK n C w) : 1 ≤ w := by
  have h1 := wB_lt h
  have h2 : 16 ≤ wB n C := Nat.le_add_left _ _
  by_contra h0
  have : w = 0 := by omega
  subst this; simp at h1; omega
theorem B_lt_w {n C w : ℕ} (h : WideOK n C w) : 2 ^ gB n < 2 ^ w := by
  have h1 := wB_lt h
  have h2 : 2 ^ gB n ≤ wB n C :=
    le_trans (Nat.le_add_right _ C) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem FS.get {l : List Reg} {rb : ℕ} {s s' : St NR} (h : FS x w (ModL l rb) s s') {q : Reg}
    (h1 : ∀ r ∈ l, q.val ≠ r.val) (h2 : ¬ Scr rb rTot q) : s'.reg q = s.reg q :=
  h.fr q (notModL h1 h2)
theorem FS.opsL {l : List Reg} {rb : ℕ} {s : St NR} (os : List (Op NR)) (h : RegOK w s)
    (hh : HeadsOK x s) (hos : ∀ o ∈ os, RegOp (ModL l rb) o) :
    FS x w (ModL l rb) s (CatalyticMatching.Impl.runOps x w os s) :=
  FS.runOps os s (FS.refl _ h hh) hos
def uList (ob : ℕ) : List Reg :=
  [RPe, RZf, RZu, fU ob, fRa ob, fRb ob, fTa ob, fTb ob, fTmp ob, fSub ob, fFound ob, fUu ob]
def UI (x : List Bool) (w : ℕ) {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℚ) (ob rb : ℕ) (sU0 : St NR)
    (k : ℕ) (s : St NR) : Prop :=
  FS x w (ModL (uList ob) rb) sU0 s ∧
  (s.reg (fSub ob) = 0 ∨ s.reg (fSub ob) = 1) ∧
  (s.reg (fSub ob) = 1 ↔ ∀ u, u < k → inD A u → inD A' u) ∧
  (s.reg (fFound ob) = 0 ∨ s.reg (fFound ob) = 1) ∧
  (s.reg (fFound ob) = 1 → inD A' (s.reg (fUu ob)) ∧ ¬ inD A (s.reg (fUu ob))) ∧
  (s.reg (fFound ob) = 0 → ∀ u, u < k → ¬ (inD A' u ∧ ¬ inD A u))
section
variable {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR}
  {rf re ry rk ru : Reg} {ob rb : ℕ}
theorem uList_top (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) :
    ∀ r ∈ uList ob, ModTop rf re ry rk ru ob rb r := by
  have h2 := hc.hob2
  intro r hr
  simp only [uList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl is5_RPe
  · exact Or.inl is5_RZf
  · exact Or.inl is5_RZu
  all_goals exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) h2)))
theorem runOps_append (l1 l2 : List (Op NR)) (s : St NR) :
    CatalyticMatching.Impl.runOps x w (l1 ++ l2) s =
      CatalyticMatching.Impl.runOps x w l2 (CatalyticMatching.Impl.runOps x w l1 s) := by
  unfold CatalyticMatching.Impl.runOps; rw [List.foldl_append]
theorem absDiff_run (t a b tmp : Reg) (s : St NR) (h1 : t ≠ a) (h2 : t ≠ b) (h3 : tmp ≠ a)
    (h4 : tmp ≠ b) (h5 : t ≠ tmp) :
    (CatalyticMatching.Impl.runOps x w (absDiff t a b tmp) s).reg t =
        ((s.reg a - s.reg b) + (s.reg b - s.reg a)) % 2 ^ w ∧
    ∀ q, q ≠ t → q ≠ tmp → (CatalyticMatching.Impl.runOps x w (absDiff t a b tmp) s).reg q = s.reg q := by
  constructor
  · simp [absDiff, runOps_cons, runOps_nil, Op.sem, setReg_reg, h1, h2, h3, h4, h5, Ne.symm h1,
      Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
  · intro q hq1 hq2; simp [absDiff, runOps_cons, runOps_nil, Op.sem, setReg_reg, hq1, hq2]
theorem uTail_spec (ob : ℕ) (rb : ℕ) (s : St NR) (hob2 : ob + 32 ≤ NR) (hrb : 64 ≤ rb)
    (hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob) (hr : RegOK w s) (hh : HeadsOK x s) (h1w : 1 < 2 ^ w) :
    Terminates x w (uTail ob) s
      (fun s' => FS x w (ModL [fSub ob, fFound ob, fUu ob] rb) s s' ∧
        (s.reg (fTa ob) = 0 ∧ s.reg (fTb ob) ≠ 0 → s'.reg (fSub ob) = 0) ∧
        (¬ (s.reg (fTa ob) = 0 ∧ s.reg (fTb ob) ≠ 0) → s'.reg (fSub ob) = s.reg (fSub ob)) ∧
        (s.reg (fTa ob) ≠ 0 ∧ s.reg (fTb ob) = 0 → s'.reg (fFound ob) = 1 ∧ s'.reg (fUu ob) = s.reg (fU ob)) ∧
        (¬ (s.reg (fTa ob) ≠ 0 ∧ s.reg (fTb ob) = 0) →
          s'.reg (fFound ob) = s.reg (fFound ob) ∧ s'.reg (fUu ob) = s.reg (fUu ob)))
      5 := by
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have hne : ∀ a b : ℕ, a < 32 → b < 32 → a ≠ b → oR ob a ≠ oR ob b := by
    intro a b ha hb hab h; have := congrArg Fin.val h; rw [hv a ha, hv b hb] at this; omega
  unfold uTail
  refine Terminates.ite (B := 4) (fun hta => ?_) (fun hta => ?_)
  · simp only [Cond.eval, beq_iff_eq] at hta
    refine Terminates.ite (B := 3) (fun htb => ?_) (fun htb => ?_)
    · simp only [Cond.eval, beq_iff_eq] at htb
      refine Terminates.skip ⟨FS.refl _ hr hh, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
    · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at htb
      refine Terminates.op ?_ (by norm_num)
      refine ⟨FS.refl _ hr hh |>.setReg (by simp [ModL]) (by positivity), ?_, ?_, ?_, ?_⟩
      · intro _; simp [Op.sem]
      · intro h; exact absurd ⟨hta, htb⟩ h
      · intro h; exact absurd hta h.1
      · intro _; simp only [Op.sem]
        constructor <;> rw [setReg_reg_ne _ _ (hne _ _ (by norm_num) (by norm_num) (by norm_num))]
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hta
    refine Terminates.ite (B := 3) (fun htb => ?_) (fun htb => ?_)
    · simp only [Cond.eval, beq_iff_eq] at htb
      refine (Terminates.ops' _ _ _ ?_).mono (fun _ h => h) le_rfl
      refine ⟨FS.opsL _ hr hh ?_, ?_, ?_, ?_, ?_⟩
      · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp [RegOp, ModL]
      · intro h; exact absurd h.1 hta
      · intro _
        simp only [runOps_cons, runOps_nil, Op.sem]
        repeat rw [setReg_reg_ne _ _ (hne _ _ (by norm_num) (by norm_num) (by norm_num))]
      · intro _
        simp only [runOps_cons, runOps_nil, Op.sem]
        refine ⟨?_, ?_⟩
        · rw [setReg_reg_ne _ _ (hne _ _ (by norm_num) (by norm_num) (by norm_num))]
          simp [Nat.mod_eq_of_lt h1w]
        · simp only [setReg_reg_self]
          repeat rw [setReg_reg_ne _ _ (hne _ _ (by norm_num) (by norm_num) (by norm_num))]
      · intro h; exact absurd ⟨hta, htb⟩ h
    · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at htb
      refine Terminates.skip ⟨FS.refl _ hr hh, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
theorem uStep (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) (sU0 : St NR) (e y : ℕ)
    (hU0 : FS x w (ModTop rf re ry rk ru ob rb) s0 sU0) (he : sU0.reg RPi = e) (hy : sU0.reg RPy = y)
    (hyB : y ≤ 2 ^ gB n) (hr0 : sU0.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank)
    (hr1 : sU0.reg (fR1 ob) = (M1 x s0.cat n ((opar s0).pert e y)).rank) :
    ∀ k s, k < (opar s0).N →
      UI x w (M1 x s0.cat n (opar s0)) (M1 x s0.cat n ((opar s0).pert e y)) ob rb sU0 k s →
      s.reg (fU ob) = k → s.reg RDim = (opar s0).N →
      Terminates x w (uBody R ent1 ob rb) s
        (fun s' => UI x w (M1 x s0.cat n (opar s0)) (M1 x s0.cat n ((opar s0).pert e y)) ob rb sU0 (k + 1) s' ∧
          s'.reg (fU ob) = k ∧ s'.reg RDim = (opar s0).N)
        (2 * RCost x w n s0 + 30) := by
  intro k s hk hI hu hN
  obtain ⟨hF, hs01, hsub, hf01, hf1, hf0⟩ := hI
  have hob := hc.hob
  have hob2 := hc.hob2
  have hrb := hc.hrb
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have nS : ∀ j, j < 32 → ¬ Scr rb rTot (oR ob j) := by
    intro j hj; unfold Scr; rw [hv j hj]; simp only [rTot, rkScr, oScr]; omega
  have nSp : ∀ q : Reg, q.val < 64 → ¬ Scr rb rTot q := by
    intro q hq; unfold Scr; omega
  have hw1 : 1 ≤ w := w_pos_of_wide hc.hS.2.2.2.2.2.2
  have h1w : 1 % 2 ^ w = 1 := one_mod_pow hw1
  have hUt := uList_top hc
  have hFt : FS x w (ModTop rf re ry rk ru ob rb) s0 s := FS.top hU0 hF hUt
  have hsPi : s.reg RPi = e := by
    rw [hF.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nSp _ (by simp))]; exact he
  have hsPy : s.reg RPy = y := by
    rw [hF.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nSp _ (by simp))]; exact hy
  have hsR0 : s.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    rw [hF.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nS 3 (by norm_num))]; exact hr0
  have hsR1 : s.reg (fR1 ob) = (M1 x s0.cat n ((opar s0).pert e y)).rank := by
    rw [hF.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nS 9 (by norm_num))]; exact hr1
  refine Terminates.mono (B := 4 + (RCost x w n s0 + (2 + (RCost x w n s0 + (10 + 5))))) ?_
    (fun _ h => h) (by omega)
  unfold uBody
  refine (Terminates.ops' (uOps1 ob) s (fun s1 => FS x w (ModL [RPe, RZf, RZu] rb) s s1 ∧
      s1.reg RPe = 0 ∧ s1.reg RZf = 1 ∧ s1.reg RZu = k) ?_).seq (fun s1 h1 => ?_)
  · refine ⟨FS.opsL _ hF.rok hF.hd ?_, ?_⟩
    · intro o ho; simp only [uOps1, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    · simp (disch := omega) only [uOps1, runOps_cons, runOps_nil, Op.sem, setReg_reg, reg_eq_iff,
        oR_val, RPe_val, RZf_val, RZu_val, hu]
      simp
      refine ⟨by omega, ?_⟩
      split_ifs <;> omega
  obtain ⟨hF1, h1pe, h1zf, h1zu⟩ := h1
  have hF1t : FS x w (ModTop rf re ry rk ru ob rb) s0 s1 :=
    FS.top hFt hF1 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                       rcases hr with rfl | rfl | rfl
                       · exact Or.inl is5_RPe
                       · exact Or.inl is5_RZf
                       · exact Or.inl is5_RZu)
  have h1Pi : s1.reg RPi = e := by
    rw [hF1.get (by simp) (nSp _ (by simp))]; exact hsPi
  have h1Py : s1.reg RPy = y := by
    rw [hF1.get (by simp) (nSp _ (by simp))]; exact hsPy
  refine (hc.rank hF1t (by omega) (by omega) (by omega) (k := 11) (by norm_num)).seq (fun s2 h2 => ?_)
  obtain ⟨h2v, hF2⟩ := h2
  rw [h1pe, h1Pi, h1Py, h1zf, h1zu] at h2v
  have hkN : k < (mkP (opar s0) 0 e y 0 k).N := hk
  rw [M1_zrc x s0.cat n (opar s0) 0 e y k hk, M1_mkP0 x s0.cat n (opar s0) hc.hpe hc.hzf] at h2v
  have hF2t : FS x w (ModTop rf re ry rk ru ob rb) s0 s2 :=
    FS.top hF1t hF2 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rw [hr]; exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2))))
  refine (Terminates.ops' uOps2 s2 (fun s3 => FS x w (ModL [RPe] rb) s2 s3 ∧ s3.reg RPe = 1) ?_).seq
    (fun s3 h3 => ?_)
  · refine ⟨FS.opsL _ hF2.rok hF2.hd ?_, ?_⟩
    · intro o ho; simp only [uOps2, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp [RegOp, ModL]
    · simp [uOps2, runOps_cons, runOps_nil, Op.sem, h1w]
  obtain ⟨hF3, h3pe⟩ := h3
  have hF3t : FS x w (ModTop rf re ry rk ru ob rb) s0 s3 :=
    FS.top hF2t hF3 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rw [hr]; exact Or.inl is5_RPe)
  have g23 : ∀ q : Reg, q ≠ RPe → q.val ≠ (oR ob 11).val → ¬ Scr rb rTot q → s3.reg q = s1.reg q := by
    intro q h1 h2 h3
    rw [hF3.get (by intro r hr; rw [List.mem_singleton] at hr; subst hr; exact fun h => h1 (Fin.ext h)) h3,
      hF2.get (by simpa using h2) h3]
  have h3Pi : s3.reg RPi = e := by
    rw [g23 RPi (by decide) (by rw [hv 11 (by norm_num)]; simp; omega) (nSp _ (by simp))]; exact h1Pi
  have h3Py : s3.reg RPy = y := by
    rw [g23 RPy (by decide) (by rw [hv 11 (by norm_num)]; simp; omega) (nSp _ (by simp))]; exact h1Py
  have h3zf : s3.reg RZf = 1 := by
    rw [g23 RZf (by decide) (by rw [hv 11 (by norm_num)]; simp; omega) (nSp _ (by simp))]; exact h1zf
  have h3zu : s3.reg RZu = k := by
    rw [g23 RZu (by decide) (by rw [hv 11 (by norm_num)]; simp; omega) (nSp _ (by simp))]; exact h1zu
  refine (hc.rank hF3t (by omega) (by omega) (by omega) (k := 12) (by norm_num)).seq (fun s4 h4 => ?_)
  obtain ⟨h4v, hF4⟩ := h4
  rw [h3pe, h3Pi, h3Py, h3zf, h3zu] at h4v
  rw [M1_zrc x s0.cat n (opar s0) 1 e y k hk, M1_mkP_pert x s0.cat n (opar s0) hc.hzf] at h4v
  refine (Terminates.ops' (uOps3 ob) s4 (fun s5 => FS x w (ModL [fTa ob, fTb ob, fTmp ob] rb) s4 s5 ∧
      s5.reg (fTa ob) = ((s4.reg (fRa ob) - s4.reg (fR0 ob)) + (s4.reg (fR0 ob) - s4.reg (fRa ob))) % 2 ^ w ∧
      s5.reg (fTb ob) = ((s4.reg (fRb ob) - s4.reg (fR1 ob)) + (s4.reg (fR1 ob) - s4.reg (fRb ob))) % 2 ^ w) ?_).seq
    (fun s5 h5 => ?_)
  · refine ⟨FS.opsL _ hF4.rok hF4.hd ?_, ?_⟩
    · intro o ho; simp only [uOps3, absDiff, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    · have dne : ∀ i j, i < 32 → j < 32 → i ≠ j → oR ob i ≠ oR ob j := by
        intro i j hi hj hij h; have := congrArg Fin.val h; rw [hv i hi, hv j hj] at this; omega
      obtain ⟨a1, a2⟩ := absDiff_run (x := x) (w := w) (fTa ob) (fRa ob) (fR0 ob) (fTmp ob) s4
        (dne 13 11 (by norm_num) (by norm_num) (by norm_num)) (dne 13 3 (by norm_num) (by norm_num) (by norm_num))
        (dne 21 11 (by norm_num) (by norm_num) (by norm_num)) (dne 21 3 (by norm_num) (by norm_num) (by norm_num))
        (dne 13 21 (by norm_num) (by norm_num) (by norm_num))
      obtain ⟨b1, b2⟩ := absDiff_run (x := x) (w := w) (fTb ob) (fRb ob) (fR1 ob) (fTmp ob)
        (CatalyticMatching.Impl.runOps x w (absDiff (fTa ob) (fRa ob) (fR0 ob) (fTmp ob)) s4)
        (dne 14 12 (by norm_num) (by norm_num) (by norm_num)) (dne 14 9 (by norm_num) (by norm_num) (by norm_num))
        (dne 21 12 (by norm_num) (by norm_num) (by norm_num)) (dne 21 9 (by norm_num) (by norm_num) (by norm_num))
        (dne 14 21 (by norm_num) (by norm_num) (by norm_num))
      rw [uOps3, runOps_append]
      refine ⟨?_, ?_⟩
      · rw [b2 _ (dne 13 14 (by norm_num) (by norm_num) (by norm_num))
          (dne 13 21 (by norm_num) (by norm_num) (by norm_num))]; exact a1
      · rw [b1, a2 _ (dne 12 13 (by norm_num) (by norm_num) (by norm_num))
          (dne 12 21 (by norm_num) (by norm_num) (by norm_num)),
          a2 _ (dne 9 13 (by norm_num) (by norm_num) (by norm_num))
          (dne 9 21 (by norm_num) (by norm_num) (by norm_num))]
  obtain ⟨hF5, h5a, h5b⟩ := h5
  refine (uTail_spec ob rb s5 hob2 hrb hdis hF5.rok hF5.hd (Nat.one_lt_two_pow (by omega))).mono ?_ le_rfl
  rintro s6 ⟨hF6, t1, t2, t3, t4⟩
  have r4ra : s4.reg (fRa ob) = (zrc (M1 x s0.cat n (opar s0)) ⟨k, hk⟩).rank := by
    rw [hF4.get (by simp (disch := omega) [oR_val] <;> omega) (nS 11 (by norm_num)),
      hF3.get (by simp (disch := omega) [oR_val] <;> omega) (nS 11 (by norm_num))]; exact h2v
  have r4r0 : s4.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    rw [hF4.get (by simp (disch := omega) [oR_val] <;> omega) (nS 3 (by norm_num)),
      hF3.get (by simp (disch := omega) [oR_val] <;> omega) (nS 3 (by norm_num)),
      hF2.get (by simp (disch := omega) [oR_val] <;> omega) (nS 3 (by norm_num)),
      hF1.get (by simp (disch := omega) [oR_val] <;> omega) (nS 3 (by norm_num)), hsR0]
  have r4r1 : s4.reg (fR1 ob) = (M1 x s0.cat n ((opar s0).pert e y)).rank := by
    rw [hF4.get (by simp (disch := omega) [oR_val] <;> omega) (nS 9 (by norm_num)),
      hF3.get (by simp (disch := omega) [oR_val] <;> omega) (nS 9 (by norm_num)),
      hF2.get (by simp (disch := omega) [oR_val] <;> omega) (nS 9 (by norm_num)),
      hF1.get (by simp (disch := omega) [oR_val] <;> omega) (nS 9 (by norm_num)), hsR1]
  have r4rb : s4.reg (fRb ob) = (zrc (M1 x s0.cat n ((opar s0).pert e y)) ⟨k, hk⟩).rank := h4v
  have g15 : ∀ q : Reg, q.val ≠ 22 → q.val ≠ 25 → q.val ≠ 26 → q.val ≠ ob + 11 → q.val ≠ ob + 12 →
      q.val ≠ ob + 13 → q.val ≠ ob + 14 → q.val ≠ ob + 21 → ¬ Scr rb rTot q → s5.reg q = s.reg q := by
    intro q a1 a2 a3 a4 a5 a6 a7 a8 hs
    rw [hF5.get (by simp (disch := omega) [oR_val]; omega) hs,
      hF4.get (by simp (disch := omega) [oR_val]; omega) hs,
      hF3.get (by simp; omega) hs,
      hF2.get (by simp (disch := omega) [oR_val]; omega) hs,
      hF1.get (by simp; omega) hs]
  have r5sub : s5.reg (fSub ob) = s.reg (fSub ob) := by
    apply g15 <;> (try rw [hv 15 (by norm_num)]) <;> first | omega | exact nS 15 (by norm_num)
  have r5f : s5.reg (fFound ob) = s.reg (fFound ob) := by
    apply g15 <;> (try rw [hv 16 (by norm_num)]) <;> first | omega | exact nS 16 (by norm_num)
  have r5uu : s5.reg (fUu ob) = s.reg (fUu ob) := by
    apply g15 <;> (try rw [hv 17 (by norm_num)]) <;> first | omega | exact nS 17 (by norm_num)
  have r5u : s5.reg (fU ob) = k := by
    rw [← hu]; apply g15 <;> (try rw [hv 10 (by norm_num)]) <;> first | omega | exact nS 10 (by norm_num)
  have r5N : s5.reg RDim = (opar s0).N := by
    rw [← hN]; apply g15 <;> (try simp) <;> first | omega | exact nSp _ (by simp)
  have r6u : s6.reg (fU ob) = k := by
    rw [hF6.get (by simp (disch := omega) [oR_val] <;> omega) (nS 10 (by norm_num)), r5u]
  have r6N : s6.reg RDim = (opar s0).N := by
    rw [hF6.get (by simp (disch := omega) [oR_val] <;> omega) (nSp _ (by simp)), r5N]
  have hA := hF4.rok (fRa ob)
  have hA0 := hF4.rok (fR0 ob)
  have hB := hF4.rok (fRb ob)
  have hB1 := hF4.rok (fR1 ob)
  have hta : s5.reg (fTa ob) = 0 ↔ inD (M1 x s0.cat n (opar s0)) k := by
    rw [h5a, absd_zero hA hA0, r4ra, r4r0]; exact (inD_iff _ hk).symm
  have htb : s5.reg (fTb ob) = 0 ↔ inD (M1 x s0.cat n ((opar s0).pert e y)) k := by
    rw [h5b, absd_zero hB hB1, r4rb, r4r1]; exact (inD_iff (M1 x s0.cat n ((opar s0).pert e y)) (u := k) hk).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, r6u, r6N⟩
  · 
    have l1 : ∀ r ∈ [RPe, RZf, RZu], r ∈ uList ob := by simp [uList]
    exact ((((((hF.trans (hF1.mono (ModL_sub l1))).trans (hF2.mono (ModL_sub (by simp [uList])))).trans
      (hF3.mono (ModL_sub (by simp [uList])))).trans (hF4.mono (ModL_sub (by simp [uList])))).trans
      (hF5.mono (ModL_sub (by simp [uList])))).trans (hF6.mono (ModL_sub (by simp [uList]))))
  · by_cases hc1 : s5.reg (fTa ob) = 0 ∧ s5.reg (fTb ob) ≠ 0
    · left; exact t1 hc1
    · rw [t2 hc1, r5sub]; exact hs01
  · by_cases hc1 : s5.reg (fTa ob) = 0 ∧ s5.reg (fTb ob) ≠ 0
    · rw [t1 hc1]
      simp only [zero_ne_one, false_iff, not_forall]
      exact ⟨k, Nat.lt_succ_self k, hta.mp hc1.1, fun h => hc1.2 (htb.mpr h)⟩
    · rw [t2 hc1, r5sub, hsub]
      constructor
      · intro h u hu' hin
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hlt | rfl
        · exact h u hlt hin
        · by_contra hn
          exact hc1 ⟨hta.mpr hin, fun h0 => hn (htb.mp h0)⟩
      · intro h u hu' hin; exact h u (Nat.lt_succ_of_lt hu') hin
  · by_cases hc2 : s5.reg (fTa ob) ≠ 0 ∧ s5.reg (fTb ob) = 0
    · right; exact (t3 hc2).1
    · rw [(t4 hc2).1, r5f]; exact hf01
  · by_cases hc2 : s5.reg (fTa ob) ≠ 0 ∧ s5.reg (fTb ob) = 0
    · intro _
      rw [(t3 hc2).2, r5u]
      exact ⟨htb.mp hc2.2, fun h => hc2.1 (hta.mpr h)⟩
    · rw [(t4 hc2).1, (t4 hc2).2, r5f, r5uu]; exact hf1
  · by_cases hc2 : s5.reg (fTa ob) ≠ 0 ∧ s5.reg (fTb ob) = 0
    · rw [(t3 hc2).1]; simp
    · rw [(t4 hc2).1, r5f]
      intro h0 u hu' hin
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hlt | rfl
      · exact hf0 h0 u hlt hin
      · exact hc2 ⟨fun h => hin.2 (hta.mp h), htb.mpr hin.1⟩
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def ImpRec (x cat : List Bool) (n : ℕ) (P : OPar) (e y k u : ℕ) : Prop :=
  ValidPos x cat n P e ∧ 1 ≤ y ∧ y ≤ gY n ∧
    Improves (M1 x cat n P) (M1 x cat n (P.pert e y)) ∧
    ((k = 0 ∧ (M1 x cat n P).rank < (M1 x cat n (P.pert e y)).rank) ∨
     (k = 1 ∧ (M1 x cat n P).rank = (M1 x cat n (P.pert e y)).rank ∧
       ∃ h : u < P.N, ⟨u, h⟩ ∈ defi (M1 x cat n (P.pert e y)) ∧ ⟨u, h⟩ ∉ defi (M1 x cat n P)))
def OutInv (x cat : List Bool) (n : ℕ) (P : OPar) (D : ℕ → ℕ → Prop) (rf re ry rk ru : Reg)
    (s : St NR) : Prop :=
  (s.reg rf = 0 ∧ ∀ e y, D e y → ValidPos x cat n P e → 1 ≤ y → y ≤ gY n →
      ¬ Improves (M1 x cat n P) (M1 x cat n (P.pert e y))) ∨
  (s.reg rf = 1 ∧ ImpRec x cat n P (s.reg re) (s.reg ry) (s.reg rk) (s.reg ru))
theorem OutInv.mono {x cat : List Bool} {n : ℕ} {P : OPar} {D D' : ℕ → ℕ → Prop}
    {rf re ry rk ru : Reg} {s s' : St NR} (h : OutInv x cat n P D rf re ry rk ru s)
    (hD : ∀ e y, D' e y → ValidPos x cat n P e → 1 ≤ y → y ≤ gY n → D e y ∨
      ¬ Improves (M1 x cat n P) (M1 x cat n (P.pert e y)))
    (hr : ∀ q ∈ [rf, re, ry, rk, ru], s'.reg q = s.reg q) : OutInv x cat n P D' rf re ry rk ru s' := by
  have e1 := hr rf (by simp); have e2 := hr re (by simp); have e3 := hr ry (by simp)
  have e4 := hr rk (by simp); have e5 := hr ru (by simp)
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; refine ⟨by rw [e1]; exact h0, fun e y hd hv h1y hyY => ?_⟩
    rcases hD e y hd hv h1y hyY with h2 | h2
    · exact h1 e y h2 hv h1y hyY
    · exact h2
  · right; rw [e1, e2, e3, e4, e5]; exact ⟨h0, h1⟩
theorem defi_sub_iff {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℚ) :
    (∀ u, u < N → inD A u → inD A' u) ↔ defi A ⊆ defi A' := by
  constructor
  · intro h v hv
    obtain ⟨_, h2⟩ := h v.val v.isLt ⟨v.isLt, hv⟩
    exact h2
  · rintro h u hu ⟨h1, h2⟩
    exact ⟨h1, h h2⟩
theorem improves_eq_iff {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℚ) (h : A.rank = A'.rank) :
    Improves A A' ↔ defi A ⊆ defi A' ∧ ∃ u, inD A' u ∧ ¬ inD A u := by
  unfold Improves
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · omega
    · refine ⟨h2.1, ?_⟩
      obtain ⟨v, hv1, hv2⟩ := (Finset.ssubset_iff_of_subset h2.1).mp h2
      exact ⟨v.val, ⟨v.isLt, hv1⟩, fun ⟨_, h3⟩ => hv2 h3⟩
  · rintro ⟨h1, u, ⟨hu, h2⟩, h3⟩
    right
    refine ⟨h.symm, (Finset.ssubset_iff_of_subset h1).mpr ⟨⟨u, hu⟩, h2, fun h4 => h3 ⟨hu, h4⟩⟩⟩
theorem not_improves_of_lt {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℚ) (h : A'.rank < A.rank) :
    ¬ Improves A A' := by
  unfold Improves; rintro (h1 | ⟨h1, _⟩) <;> omega
theorem FC.outR {x : List Bool} {w : ℕ} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ}
    {s0 : St NR} {rf re ry rk ru : Reg} {ob rb : ℕ}
    (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) {q : Reg} (hq : q ∈ [rf, re, ry, rk, ru]) :
    64 ≤ q.val ∧ (q.val < ob ∨ ob + 32 ≤ q.val) := by
  have h := hc.hout q hq; unfold Scr at h; omega
def yList (ob : ℕ) (rf re ry rk ru : Reg) : List Reg :=
  [RPe, RPi, RPy, RZf, RZu, fK ob, fR1 ob, fSub ob, fFound ob, fU ob, fRa ob, fRb ob, fTa ob, fTb ob,
   fTmp ob, fUu ob, rf, re, ry, rk, ru]
set_option linter.unusedSimpArgs false in
theorem recD_vals {x : List Bool} {w : ℕ} (rf re ry rk ru : Reg) (ob : ℕ) (s : St NR)
    (hnd : [rf, re, ry, rk, ru].Nodup)
    (hE : ∀ q ∈ [rf, re, ry, rk, ru], q ≠ fE ob ∧ q ≠ RPy ∧ q ≠ fUu ob) (h1w : 1 % 2 ^ w = 1) :
    (runOps x w (recD rf re ry rk ru ob) s).reg rf = 1 ∧
    (runOps x w (recD rf re ry rk ru ob) s).reg re = s.reg (fE ob) ∧
    (runOps x w (recD rf re ry rk ru ob) s).reg ry = s.reg RPy ∧
    (runOps x w (recD rf re ry rk ru ob) s).reg rk = 1 ∧
    (runOps x w (recD rf re ry rk ru ob) s).reg ru = s.reg (fUu ob) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, _⟩ := hnd
  have e1 := hE rf (by simp); have e2 := hE re (by simp); have e3 := hE ry (by simp)
  have e4 := hE rk (by simp); have e5 := hE ru (by simp)
  simp only [recD, runOps_cons, runOps_nil, Op.sem, setReg_reg]
  simp [n12, n13, n14, n15, n23, n24, n25, n34, n35, n45, Ne.symm n12, Ne.symm n13, Ne.symm n14,
    Ne.symm n15, Ne.symm n23, Ne.symm n24, Ne.symm n25, Ne.symm n34, Ne.symm n35, Ne.symm n45,
    e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2, e4.1, e4.2.1, e4.2.2,
    e5.1, e5.2.1, e5.2.2, h1w, Ne.symm e1.1, Ne.symm e1.2.1, Ne.symm e1.2.2, Ne.symm e2.1,
    Ne.symm e2.2.1, Ne.symm e2.2.2, Ne.symm e3.1, Ne.symm e3.2.1, Ne.symm e3.2.2, Ne.symm e4.1,
    Ne.symm e4.2.1, Ne.symm e4.2.2, Ne.symm e5.1, Ne.symm e5.2.1, Ne.symm e5.2.2]
set_option linter.unusedSimpArgs false in
theorem recK_vals {x : List Bool} {w : ℕ} (rf re ry rk ru : Reg) (ob : ℕ) (s : St NR)
    (hnd : [rf, re, ry, rk, ru].Nodup)
    (hE : ∀ q ∈ [rf, re, ry, rk, ru], q ≠ fE ob ∧ q ≠ RPy ∧ q ≠ fUu ob) (h1w : 1 % 2 ^ w = 1) :
    (runOps x w (recK rf re ry rk ob) s).reg rf = 1 ∧
    (runOps x w (recK rf re ry rk ob) s).reg re = s.reg (fE ob) ∧
    (runOps x w (recK rf re ry rk ob) s).reg ry = s.reg RPy ∧
    (runOps x w (recK rf re ry rk ob) s).reg rk = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, _⟩ := hnd
  have e1 := hE rf (by simp); have e2 := hE re (by simp); have e3 := hE ry (by simp)
  have e4 := hE rk (by simp)
  simp only [recK, runOps_cons, runOps_nil, Op.sem, setReg_reg]
  simp [n12, n13, n14, n23, n24, n34, Ne.symm n12, Ne.symm n13, Ne.symm n14,
    Ne.symm n23, Ne.symm n24, Ne.symm n34,
    e1.1, e1.2.1, e2.1, e2.2.1, e3.1, e3.2.1, e4.1, e4.2.1, h1w, Ne.symm e1.1, Ne.symm e1.2.1,
    Ne.symm e2.1, Ne.symm e2.2.1, Ne.symm e3.1, Ne.symm e3.2.1, Ne.symm e4.1, Ne.symm e4.2.1]
def uLoopCost (N RC : ℕ) : ℕ := (N + 1) * (2 * RC + 30 + 2)
def yBodyCost (N RC : ℕ) : ℕ := RC + uLoopCost N RC + 30
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {n : ℕ} {s0 : St NR}
  {rf re ry rk ru : Reg} {ob rb : ℕ}
theorem yDefi_spec (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) (D : ℕ → ℕ → Prop)
    (e y : ℕ) (hval : ValidPos x s0.cat n (opar s0) e) (hy1 : 1 ≤ y) (hyY : y ≤ gY n)
    (s : St NR) (hFt : FS x w (ModTop rf re ry rk ru ob rb) s0 s)
    (hPi : s.reg RPi = e) (hPy : s.reg RPy = y) (hE : s.reg (fE ob) = e)
    (hr0 : s.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank)
    (hr1 : s.reg (fR1 ob) = (M1 x s0.cat n ((opar s0).pert e y)).rank)
    (heq : (M1 x s0.cat n (opar s0)).rank = (M1 x s0.cat n ((opar s0).pert e y)).rank)
    (hN : s.reg RDim = (opar s0).N)
    (hO : OutInv x s0.cat n (opar s0) D rf re ry rk ru s) :
    Terminates x w (yDefi R ent1 rf re ry rk ru ob rb) s
      (fun s' => FS x w (ModL (uList ob ++ [rf, re, ry, rk, ru]) rb) s s' ∧
        OutInv x s0.cat n (opar s0) (fun e' y' => D e' y' ∨ (e' = e ∧ y' = y)) rf re ry rk ru s')
      (uLoopCost (opar s0).N (RCost x w n s0) + 13) := by
  have hob := hc.hob
  have hob2 := hc.hob2
  have hrb := hc.hrb
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have nS : ∀ j, j < 32 → ¬ Scr rb rTot (oR ob j) := by
    intro j hj; unfold Scr; rw [hv j hj]; simp only [rTot, rkScr, oScr]; omega
  have nSp : ∀ q : Reg, q.val < 64 → ¬ Scr rb rTot q := by
    intro q hq; unfold Scr; omega
  have hout := hc.hout
  have o1 := hout rf (by simp); have o2 := hout re (by simp); have o3 := hout ry (by simp)
  have o4 := hout rk (by simp); have o5 := hout ru (by simp)
  have hw1 : 1 ≤ w := w_pos_of_wide hc.hS.2.2.2.2.2.2
  have h1w : 1 % 2 ^ w = 1 := one_mod_pow hw1
  have hyB : y ≤ 2 ^ gB n := hyY.trans (gY_le_B n)
  unfold yDefi
  refine Terminates.mono (B := 4 + (uLoopCost (opar s0).N (RCost x w n s0) + (1 + (1 + 7)))) ?_
    (fun _ h => h) (by omega)
  refine (Terminates.ops' (yOps2 ob) s (fun s1 => FS x w (ModL [fSub ob, fFound ob, fU ob] rb) s s1 ∧
      s1.reg (fSub ob) = 1 ∧ s1.reg (fFound ob) = 0 ∧ s1.reg (fU ob) = 0) ?_).seq (fun s1 h1 => ?_)
  · refine ⟨FS.opsL _ hFt.rok hFt.hd ?_, ?_⟩
    · intro o ho; simp only [yOps2, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    · simp (disch := omega) only [yOps2, runOps_cons, runOps_nil, Op.sem, setReg_reg, reg_eq_iff,
        oR_val]
      simp <;> omega
  obtain ⟨hF1, h1s, h1f, h1u⟩ := h1
  have hl1 : ∀ r ∈ [fSub ob, fFound ob, fU ob], ModTop rf re ry rk ru ob rb r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
  have hF1t := FS.top hFt hF1 hl1
  have g1 : ∀ q : Reg, q.val ≠ ob + 15 → q.val ≠ ob + 16 → q.val ≠ ob + 10 → ¬ Scr rb rTot q →
      s1.reg q = s.reg q := by
    intro q a1 a2 a3 hs
    exact hF1.get (by simp (disch := omega) [oR_val]; omega) hs
  have hU := Terminates.forUp2 (x := x) (w := w) (i := fU ob) (n := RDim) (body := uBody R ent1 ob rb)
    (UI x w (M1 x s0.cat n (opar s0)) (M1 x s0.cat n ((opar s0).pert e y)) ob rb s1)
    (opar s0).N (2 * RCost x w n s0 + 30)
    (by
      have := hFt.rok RDim; rw [hN] at this; exact this)
    (by intro h; have := congrArg Fin.val h; rw [hv 10 (by norm_num)] at this; simp at this; omega)
    (by
      intro k s' hk hI _
      obtain ⟨hF', a1, a2, a3, a4, a5⟩ := hI
      refine ⟨hF'.setReg (by simp [ModL, uList]) ?_, ?_⟩
      · have := hFt.rok RDim; rw [hN] at this; omega
      · have ne : ∀ j, j < 32 → j ≠ 10 → oR ob j ≠ fU ob := by
          intro j hj hj10 h; have := congrArg Fin.val h; rw [hv j hj, hv 10 (by norm_num)] at this
          omega
        rw [setReg_reg_ne _ _ (ne 15 (by norm_num) (by norm_num)),
          setReg_reg_ne _ _ (ne 16 (by norm_num) (by norm_num)),
          setReg_reg_ne _ _ (ne 17 (by norm_num) (by norm_num))]
        exact ⟨a1, a2, a3, a4, a5⟩)
    (uStep hc s1 e y hF1t (by rw [g1 RPi (by simp; omega) (by simp; omega) (by simp; omega) (nSp _ (by simp))]; exact hPi)
      (by rw [g1 RPy (by simp; omega) (by simp; omega) (by simp; omega) (nSp _ (by simp))]; exact hPy) hyB
      (by rw [g1 (fR0 ob) (by rw [hv 3 (by norm_num)]; omega) (by rw [hv 3 (by norm_num)]; omega)
            (by rw [hv 3 (by norm_num)]; omega) (nS 3 (by norm_num))]; exact hr0)
      (by rw [g1 (fR1 ob) (by rw [hv 9 (by norm_num)]; omega) (by rw [hv 9 (by norm_num)]; omega)
            (by rw [hv 9 (by norm_num)]; omega) (nS 9 (by norm_num))]; exact hr1))
    0 s1 (Nat.zero_le _)
    ⟨FS.refl _ hF1.rok hF1.hd, Or.inr h1s, by rw [h1s]; simp, Or.inl h1f, by rw [h1f]; simp,
      fun _ u hu => absurd hu (Nat.not_lt_zero u)⟩ h1u
    (by rw [g1 RDim (by simp; omega) (by simp; omega) (by simp; omega) (nSp _ (by simp))]; exact hN)
  refine (hU.mono (fun s' h => h) (by unfold uLoopCost; simp)).seq (fun s2 h2 => ?_)
  obtain ⟨⟨hF2, b1, b2, b3, b4, b5⟩, _, _⟩ := h2
  have hF12 : FS x w (ModL (uList ob ++ [rf, re, ry, rk, ru]) rb) s s2 :=
    (hF1.mono (ModL_sub (by simp [uList]))).trans (hF2.mono (ModL_sub (by simp [uList])))
  have gO : ∀ q ∈ [rf, re, ry, rk, ru], s2.reg q = s.reg q := by
    intro q hq
    have hq' := hout q hq
    rw [hF2.get (by
        intro r hr
        simp only [uList, List.mem_cons, List.not_mem_nil, or_false] at hr
        unfold Scr at hq'
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [RPe_val, RZf_val, RZu_val]) <;> (try rw [hv _ (by norm_num)]) <;> omega)
        hq'.2.2,
      hF1.get (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        unfold Scr at hq'
        rcases hr with rfl | rfl | rfl <;> rw [hv _ (by norm_num)] <;> omega) hq'.2.2]
  have hsub := defi_sub_iff (M1 x s0.cat n (opar s0)) (M1 x s0.cat n ((opar s0).pert e y))
  have himp := improves_eq_iff (M1 x s0.cat n (opar s0)) (M1 x s0.cat n ((opar s0).pert e y)) heq
  refine Terminates.ite (B := 8) (fun hz => ?_) (fun hz => ?_)
  · 
    simp only [Cond.eval, beq_iff_eq] at hz
    refine Terminates.skip ⟨hF12, hO.mono ?_ gO⟩
    rintro e' y' (hd | ⟨rfl, rfl⟩) _ _ _
    · exact Or.inl hd
    · right; rw [himp]; rintro ⟨hs, _⟩
      have := b2.mpr (hsub.mpr hs); omega
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hz
    have hs1 : s2.reg (fSub ob) = 1 := by omega
    refine Terminates.ite (B := 7) (fun hf => ?_) (fun hf => ?_)
    · simp only [Cond.eval, beq_iff_eq] at hf
      refine Terminates.skip ⟨hF12, hO.mono ?_ gO⟩
      rintro e' y' (hd | ⟨rfl, rfl⟩) _ _ _
      · exact Or.inl hd
      · right; rw [himp]; rintro ⟨_, u, hu1, hu2⟩
        exact b5 hf u (by obtain ⟨h, _⟩ := hu1; exact h) ⟨hu1, hu2⟩
    · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hf
      have hf1 : s2.reg (fFound ob) = 1 := by omega
      obtain ⟨hu1, hu2⟩ := b4 hf1
      refine (Terminates.ops' _ _ _ ?_).mono (fun _ h => h) (by simp [recD])
      have hl : ∀ o ∈ recD rf re ry rk ru ob, RegOp (ModL (uList ob ++ [rf, re, ry, rk, ru]) rb) o := by
        intro o ho; simp only [recD, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
      refine ⟨hF12.trans (FS.opsL _ hF2.rok hF2.hd hl), ?_⟩
      right
      have hE5 : ∀ q ∈ [rf, re, ry, rk, ru], q ≠ fE ob ∧ q ≠ RPy ∧ q ≠ fUu ob := by
        intro q hq
        have h1 := hout q hq
        refine ⟨fun h => h1.2.1 (h ▸ oR_scr (by norm_num) hob2), fun h => ?_,
          fun h => h1.2.1 (h ▸ oR_scr (by norm_num) hob2)⟩
        have := h1.1; rw [h] at this; simp at this
      obtain ⟨v1, v2, v3, v4, v5⟩ := recD_vals (x := x) (w := w) rf re ry rk ru ob s2 hc.hnd hE5 h1w
      rw [v1, v2, v3, v4, v5]
      have hE2 : s2.reg (fE ob) = e := by
        rw [hF2.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nS 7 (by norm_num)),
          g1 _ (by rw [hv 7 (by norm_num)]; omega) (by rw [hv 7 (by norm_num)]; omega)
            (by rw [hv 7 (by norm_num)]; omega) (nS 7 (by norm_num))]; exact hE
      have hPy2 : s2.reg RPy = y := by
        rw [hF2.get (by simp (disch := omega) [uList, oR_val] <;> omega) (nSp _ (by simp)),
          g1 _ (by simp; omega) (by simp; omega) (by simp; omega) (nSp _ (by simp))]; exact hPy
      rw [hE2, hPy2]
      refine ⟨rfl, hval, hy1, hyY, himp.mpr ⟨hsub.mp (b2.mp hs1), _, hu1, hu2⟩, Or.inr ⟨rfl, heq, ?_⟩⟩
      obtain ⟨h, h'⟩ := hu1
      exact ⟨h, h', fun h3 => hu2 ⟨h, h3⟩⟩
def YI (x : List Bool) (w n : ℕ) (s0 : St NR) (rf re ry rk ru : Reg) (ob rb : ℕ) (sJ : St NR) (e : ℕ)
    (Prev : ℕ → ℕ → Prop) (k : ℕ) (s : St NR) : Prop :=
  FS x w (ModL (yList ob rf re ry rk ru) rb) sJ s ∧
  OutInv x s0.cat n (opar s0) (fun e' y' => Prev e' y' ∨ (e' = e ∧ y' ≤ k)) rf re ry rk ru s
theorem yStep (hc : FC E R ent1 ent2 x w n s0 rf re ry rk ru ob rb) (sJ : St NR) (e : ℕ)
    (Prev : ℕ → ℕ → Prop) (hJt : FS x w (ModTop rf re ry rk ru ob rb) s0 sJ)
    (hval : ValidPos x s0.cat n (opar s0) e) (hE : sJ.reg (fE ob) = e)
    (hr0 : sJ.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank) (hN : sJ.reg RDim = (opar s0).N) :
    ∀ k s, k < gY n → YI x w n s0 rf re ry rk ru ob rb sJ e Prev k s → s.reg (fK ob) = k →
      s.reg RY = gY n →
      Terminates x w (yBody R ent1 rf re ry rk ru ob rb) s
        (fun s' => YI x w n s0 rf re ry rk ru ob rb sJ e Prev (k + 1) s' ∧ s'.reg (fK ob) = k ∧
          s'.reg RY = gY n)
        (yBodyCost (opar s0).N (RCost x w n s0)) := by
  intro k s hk hI hku hY
  obtain ⟨hF, hO⟩ := hI
  have hob := hc.hob
  have hob2 := hc.hob2
  have hrb := hc.hrb
  have hdis : ob + 32 ≤ rb ∨ rb + 216 ≤ ob := hc.hdis
  have hv : ∀ j, j < 32 → (oR ob j).val = ob + j := fun j hj => oR_val (by omega)
  have nS : ∀ j, j < 32 → ¬ Scr rb rTot (oR ob j) := by
    intro j hj; unfold Scr; rw [hv j hj]; simp only [rTot, rkScr, oScr]; omega
  have nSp : ∀ q : Reg, q.val < 64 → ¬ Scr rb rTot q := by
    intro q hq; unfold Scr; omega
  have hout := hc.hout
  have hw1 : 1 ≤ w := w_pos_of_wide hc.hS.2.2.2.2.2.2
  have h1w : 1 % 2 ^ w = 1 := one_mod_pow hw1
  have hYw : gY n < 2 ^ w := by
    have := B_lt_w hc.hS.2.2.2.2.2.2; have := gY_le_B n; omega
  have hYB := gY_le_B n
  have oS : ∀ q ∈ [rf, re, ry, rk, ru], ∀ j, j < 32 → q.val ≠ ob + j := by
    intro q hq j hj h; have := (hout q hq).2.1; unfold Scr at this; omega
  have oL : ∀ q ∈ [rf, re, ry, rk, ru], 64 ≤ q.val := fun q hq => (hout q hq).1
  obtain ⟨of1, of1'⟩ := hc.outR (q := rf) (by simp)
  obtain ⟨of2, of2'⟩ := hc.outR (q := re) (by simp)
  obtain ⟨of3, of3'⟩ := hc.outR (q := ry) (by simp)
  obtain ⟨of4, of4'⟩ := hc.outR (q := rk) (by simp)
  obtain ⟨of5, of5'⟩ := hc.outR (q := ru) (by simp)
  have hyl : ∀ r ∈ yList ob rf re ry rk ru, ModTop rf re ry rk ru ob rb r := by
    intro r hr
    simp only [yList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl is5_RPe
    · exact Or.inl is5_RPi
    · exact Or.inl is5_RPy
    · exact Or.inl is5_RZf
    · exact Or.inl is5_RZu
    all_goals first
      | exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2)))
      | exact Or.inr (Or.inl (by simp))
  have hFt := FS.top hJt hF hyl
  have gY0 : ∀ q : Reg, (∀ r ∈ yList ob rf re ry rk ru, q.val ≠ r.val) → ¬ Scr rb rTot q →
      s.reg q = sJ.reg q := fun q h1 h2 => hF.get h1 h2
  have hsE : s.reg (fE ob) = e := by
    rw [gY0 _ (by simp (disch := omega) [yList, oR_val] <;> omega)
      (nS 7 (by norm_num))]; exact hE
  have hsR0 : s.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    rw [gY0 _ (by simp (disch := omega) [yList, oR_val] <;> omega)
      (nS 3 (by norm_num))]; exact hr0
  have hsN : s.reg RDim = (opar s0).N := by
    rw [gY0 _ (by simp (disch := omega) [yList, oR_val] <;> omega)
      (nSp _ (by simp))]; exact hN
  refine Terminates.mono (B := 6 + (RCost x w n s0 + (uLoopCost (opar s0).N (RCost x w n s0) + 14 + 1)))
    ?_ (fun _ h => h) (by unfold yBodyCost; omega)
  unfold yBody
  refine (Terminates.ops' (yOps1 ob) s (fun s1 => FS x w (ModL [RPe, RPi, RPy, RZf] rb) s s1 ∧
      s1.reg RPe = 1 ∧ s1.reg RPi = e ∧ s1.reg RPy = k + 1 ∧ s1.reg RZf = 0) ?_).seq (fun s1 h1 => ?_)
  · refine ⟨FS.opsL _ hF.rok hF.hd ?_, ?_⟩
    · intro o ho; simp only [yOps1, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    · simp (disch := omega) only [yOps1, runOps_cons, runOps_nil, Op.sem, setReg_reg, reg_eq_iff,
        oR_val, RPe_val, RPi_val, RPy_val, RZf_val, h1w, hsE, hku]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp) <;> (try split_ifs) <;>
        (try rw [Nat.mod_eq_of_lt (by omega)]) <;> omega
  obtain ⟨hF1, h1pe, h1pi, h1py, h1zf⟩ := h1
  have hF1t : FS x w (ModTop rf re ry rk ru ob rb) s0 s1 :=
    FS.top hFt hF1 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                       rcases hr with rfl | rfl | rfl | rfl
                       · exact Or.inl is5_RPe
                       · exact Or.inl is5_RPi
                       · exact Or.inl is5_RPy
                       · exact Or.inl is5_RZf)
  refine (hc.rank hF1t (by omega) (by omega) (by omega) (k := 9) (by norm_num)).seq (fun s2 h2 => ?_)
  obtain ⟨h2v, hF2⟩ := h2
  rw [h1pe, h1pi, h1py, h1zf, M1_mkP_pert x s0.cat n (opar s0) hc.hzf] at h2v
  have hF2t : FS x w (ModTop rf re ry rk ru ob rb) s0 s2 :=
    FS.top hF1t hF2 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rw [hr]; exact Or.inr (Or.inr (Or.inl (oR_scr (by norm_num) hob2))))
  have g12 : ∀ q : Reg, q.val ≠ 22 → q.val ≠ 23 → q.val ≠ 24 → q.val ≠ 25 → q.val ≠ ob + 9 →
      ¬ Scr rb rTot q → s2.reg q = s.reg q := by
    intro q a1 a2 a3 a4 a5 hs
    rw [hF2.get (by simp (disch := omega) [oR_val]; omega) hs, hF1.get (by simp; omega) hs]
  have h2R0 : s2.reg (fR0 ob) = (M1 x s0.cat n (opar s0)).rank := by
    rw [g12 _ (by rw [hv 3 (by norm_num)]; omega) (by rw [hv 3 (by norm_num)]; omega)
      (by rw [hv 3 (by norm_num)]; omega) (by rw [hv 3 (by norm_num)]; omega)
      (by rw [hv 3 (by norm_num)]; omega) (nS 3 (by norm_num))]; exact hsR0
  have h2E : s2.reg (fE ob) = e := by
    rw [g12 _ (by rw [hv 7 (by norm_num)]; omega) (by rw [hv 7 (by norm_num)]; omega)
      (by rw [hv 7 (by norm_num)]; omega) (by rw [hv 7 (by norm_num)]; omega)
      (by rw [hv 7 (by norm_num)]; omega) (nS 7 (by norm_num))]; exact hsE
  have h2N : s2.reg RDim = (opar s0).N := by
    rw [g12 _ (by simp) (by simp) (by simp) (by simp) (by simp; omega) (nSp _ (by simp))]; exact hsN
  have h2pi : s2.reg RPi = e := by
    rw [hF2.get (by simp (disch := omega) [oR_val]; omega) (nSp _ (by simp))]; exact h1pi
  have h2py : s2.reg RPy = k + 1 := by
    rw [hF2.get (by simp (disch := omega) [oR_val]; omega) (nSp _ (by simp))]; exact h1py
  have gO : ∀ q ∈ [rf, re, ry, rk, ru], s2.reg q = s.reg q := by
    intro q hq
    have := oL q hq
    exact g12 q (by omega) (by omega) (by omega) (by omega) (oS q hq 9 (by norm_num)) (hout q hq).2.2
  have hcov : ∀ e' y', (Prev e' y' ∨ (e' = e ∧ y' ≤ k + 1)) → ValidPos x s0.cat n (opar s0) e' → 1 ≤ y' →
      y' ≤ gY n → (Prev e' y' ∨ (e' = e ∧ y' ≤ k)) ∨ (e' = e ∧ y' = k + 1) := by
    rintro e' y' (h | ⟨h1, h2⟩) _ _ _
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_ge y' (k + 1) with h3 | h3
      · exact Or.inl (Or.inr ⟨h1, by omega⟩)
      · exact Or.inr ⟨h1, by omega⟩
  have hFin : ∀ s', FS x w (ModL (uList ob ++ [rf, re, ry, rk, ru]) rb) s2 s' →
      FS x w (ModL (yList ob rf re ry rk ru) rb) sJ s' ∧ s'.reg (fK ob) = k ∧ s'.reg RY = gY n := by
    intro s' hF'
    refine ⟨((hF.trans (hF1.mono (ModL_sub (by simp [yList])))).trans
      (hF2.mono (ModL_sub (by simp [yList])))).trans (hF'.mono (ModL_sub (by simp [uList, yList]))), ?_, ?_⟩
    · rw [hF'.get (by simp (disch := omega) [uList, oR_val] <;> omega)
        (nS 8 (by norm_num))]
      rw [g12 _ (by rw [hv 8 (by norm_num)]; omega) (by rw [hv 8 (by norm_num)]; omega)
        (by rw [hv 8 (by norm_num)]; omega) (by rw [hv 8 (by norm_num)]; omega)
        (by rw [hv 8 (by norm_num)]; omega) (nS 8 (by norm_num))]; exact hku
    · rw [hF'.get (by simp (disch := omega) [uList, oR_val] <;> omega)
        (nSp _ (by simp))]
      rw [g12 _ (by simp) (by simp) (by simp) (by simp) (by simp; omega) (nSp _ (by simp))]; exact hY
  refine Terminates.ite (B := uLoopCost (opar s0).N (RCost x w n s0) + 14) (fun hlt => ?_) (fun hlt => ?_)
  · 
    simp only [Cond.eval, decide_eq_true_eq] at hlt
    rw [h2R0, h2v] at hlt
    refine (Terminates.ops' _ _ _ ?_).mono (fun _ h => h) (by simp [recK] <;> omega)
    have hl : ∀ o ∈ recK rf re ry rk ob, RegOp (ModL [rf, re, ry, rk] rb) o := by
      intro o ho; simp only [recK, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [RegOp, ModL]
    have hF3 := FS.opsL (x := x) (w := w) _ hF2.rok hF2.hd hl
    have hE5 : ∀ q ∈ [rf, re, ry, rk, ru], q ≠ fE ob ∧ q ≠ RPy ∧ q ≠ fUu ob := by
      intro q hq
      have h1 := hout q hq
      refine ⟨fun h => h1.2.1 (h ▸ oR_scr (by norm_num) hob2), fun h => ?_,
        fun h => h1.2.1 (h ▸ oR_scr (by norm_num) hob2)⟩
      have := h1.1; rw [h] at this; simp at this
    obtain ⟨v1, v2, v3, v4⟩ := recK_vals (x := x) (w := w) rf re ry rk ru ob s2 hc.hnd hE5 h1w
    obtain ⟨hA, hB, hC⟩ := hFin _ (hF3.mono (ModL_sub (by simp)))
    refine ⟨⟨hA, Or.inr ⟨v1, ?_⟩⟩, hB, hC⟩
    rw [v2, v3, v4, h2E, h2py]
    exact ⟨hval, by omega, by omega, Or.inl hlt, Or.inl ⟨rfl, hlt⟩⟩
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hlt
    rw [h2R0, h2v] at hlt
    refine Terminates.ite (B := uLoopCost (opar s0).N (RCost x w n s0) + 13) (fun hlt2 => ?_) (fun hlt2 => ?_)
    · simp only [Cond.eval, decide_eq_true_eq] at hlt2
      rw [h2R0, h2v] at hlt2
      obtain ⟨hA, hB, hC⟩ := hFin s2 (FS.refl _ hF2.rok hF2.hd)
      refine Terminates.skip ⟨⟨hA, (hO.mono ?_ gO)⟩, hB, hC⟩
      intro e' y' hd hv' h1 h2
      rcases hcov e' y' hd hv' h1 h2 with h3 | ⟨rfl, rfl⟩
      · exact Or.inl h3
      · right; exact not_improves_of_lt _ _ hlt2
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hlt2
      rw [h2R0, h2v] at hlt2
      have heq : (M1 x s0.cat n (opar s0)).rank = (M1 x s0.cat n ((opar s0).pert e (k + 1))).rank :=
        le_antisymm hlt2 hlt
      have hd := yDefi_spec hc (fun e' y' => Prev e' y' ∨ (e' = e ∧ y' ≤ k)) e (k + 1) hval (by omega)
        (by omega) s2 hF2t h2pi h2py h2E h2R0 h2v
        heq h2N (hO.mono (fun e' y' hd _ _ _ => Or.inl hd) gO)
      refine hd.mono ?_ le_rfl
      rintro s' ⟨hF', hO'⟩
      obtain ⟨hA, hB, hC⟩ := hFin s' hF'
      refine ⟨⟨hA, hO'.mono ?_ (fun _ _ => rfl)⟩, hB, hC⟩
      intro e' y' hd hv' h1 h2
      exact Or.inl (hcov e' y' hd hv' h1 h2)
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def Cov (n i j e : ℕ) : Prop :=
  ∃ i' j', j' < gN2 n ∧ e = i' * gN2 n + j' ∧ (i' < i ∨ (i' = i ∧ j' < j))
theorem pair_inj {m a b c d : ℕ} (hb : b < m) (hd : d < m) (h : a * m + b = c * m + d) :
    a = c ∧ b = d := by
  have h1 : (a * m + b) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (c * m + d) / m = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have hac : a = c := by rw [← h1, ← h2, h]
  subst hac
  exact ⟨rfl, by omega⟩
theorem validPos_eq {x cat : List Bool} {n : ℕ} {P : OPar} (hN : P.N ≤ gN2 n) {e i j : ℕ}
    (hj : j < gN2 n) (he : e = i * gN2 n + j) (hv : ValidPos x cat n P e) :
    i < j ∧ j < P.N ∧ adjM x cat n (gN2 n) P i j = true := by
  obtain ⟨i', j', h1, h2, h3, h4⟩ := hv
  rw [he] at h3
  obtain ⟨rfl, rfl⟩ := pair_inj hj (by omega) h3
  exact ⟨h1, h2, h4⟩
theorem validPos_cov {x cat : List Bool} {n : ℕ} {P : OPar} (hN : P.N ≤ gN2 n) {e : ℕ}
    (hv : ValidPos x cat n P e) : Cov n P.N 0 e := by
  obtain ⟨i', j', h1, h2, h3, _⟩ := hv
  exact ⟨i', j', by omega, h3, Or.inl (by omega)⟩
theorem entVal_zero_iff (sg mag : ℕ) (b : Bool) (h : entVal sg mag 0 = (if b then 1 else 0 : ℤ)) :
    mag = 0 ↔ b = false := by
  unfold entVal at h
  rw [pow_zero, mul_one] at h
  have habs : (mag : ℤ) = |(if b then 1 else 0 : ℤ)| := by
    rw [← h, abs_mul, show |sgn sg| = 1 by unfold sgn; split_ifs <;> simp, one_mul,
      abs_of_nonneg (Int.natCast_nonneg _)]
  cases b <;> simp at habs ⊢ <;> omega
theorem oR_val' {ob : ℕ} (hob2 : ob + 32 ≤ NR) {k : ℕ} (hk : k < 32) : (oR ob k).val = ob + k :=
  oR_val (by omega)
def jList (ob : ℕ) (rf re ry rk ru : Reg) : List Reg :=
  yList ob rf re ry rk ru ++ [fJ ob, fE ob, fOsg ob, fOmag ob, fOsh ob]
def iList (ob : ℕ) (rf re ry rk ru : Reg) : List Reg := jList ob rf re ry rk ru ++ [fI ob, fEb ob]
theorem gN2_sq_lt {n C w : ℕ} (h : WideOK n C w) : gN2 n * gN2 n < 2 ^ w := by
  have h8 := pow8_le_B n
  have := B_lt_w h
  have : gN2 n * gN2 n ≤ (2 * n + 2) ^ 8 := by
    unfold gN2
    calc 2 * n * (2 * n) ≤ (2 * n + 2) * (2 * n + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (2 * n + 2) ^ 2 := (sq _).symm
      _ ≤ (2 * n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega
theorem pair_lt_sq {g i j : ℕ} (hi : i < g) (hj : j < g) : i * g + j < g * g := by
  have h1 : i * g + j < (i + 1) * g := by rw [Nat.succ_mul]; omega
  have h2 : (i + 1) * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
  omega
theorem oR_ne_lo {ob k : ℕ} (hob : 64 ≤ ob) (hob2 : ob + 32 ≤ NR) (hk : k < 32) {q : Reg}
    (hq : q.val < 64) : oR ob k ≠ q := by
  intro h; have := congrArg Fin.val h; rw [oR_val' hob2 hk] at this; omega
theorem oR_ne {ob a b : ℕ} (hob2 : ob + 32 ≤ NR) (ha : a < 32) (hb : b < 32) (hab : a ≠ b) :
    oR ob a ≠ oR ob b := by
  intro h; have := congrArg Fin.val h; rw [oR_val' hob2 ha, oR_val' hob2 hb] at this; omega
set_option linter.unusedSimpArgs false in
theorem jOps1_vals {x : List Bool} {w : ℕ} (ob : ℕ) (hob : 64 ≤ ob) (hob2 : ob + 32 ≤ NR) (s : St NR)
    (h1w : 1 % 2 ^ w = 1) :
    (runOps x w (jOps1 ob) s).reg (fE ob) = (s.reg (fEb ob) + s.reg (fJ ob)) % 2 ^ w ∧
    (runOps x w (jOps1 ob) s).reg RPe = 1 ∧
    (runOps x w (jOps1 ob) s).reg RPi = (s.reg (fEb ob) + s.reg (fJ ob)) % 2 ^ w ∧
    (runOps x w (jOps1 ob) s).reg RPy = 1 ∧ (runOps x w (jOps1 ob) s).reg RZf = 0 := by
  have n1 : fE ob ≠ fEb ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
  have n2 : fJ ob ≠ fE ob := oR_ne hob2 (by norm_num) (by norm_num) (by norm_num)
  have p1 : fE ob ≠ RPe := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have p2 : fE ob ≠ RPi := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have p3 : fE ob ≠ RPy := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have p4 : fE ob ≠ RZf := oR_ne_lo hob hob2 (by norm_num) (by simp)
  have c1 : RPe ≠ RPi := by decide
  have c2 : RPe ≠ RPy := by decide
  have c3 : RPe ≠ RZf := by decide
  have c4 : RPi ≠ RPy := by decide
  have c5 : RPi ≠ RZf := by decide
  have c6 : RPy ≠ RZf := by decide
  simp [jOps1, runOps_cons, runOps_nil, Op.sem, setReg_reg, n1, n2, p1, p2, p3, p4, c1, c2, c3, c4, c5, c6,
    Ne.symm n1, Ne.symm n2, Ne.symm p1, Ne.symm p2, Ne.symm p3, Ne.symm p4, Ne.symm c1, Ne.symm c2,
    Ne.symm c3, Ne.symm c4, Ne.symm c5, Ne.symm c6, h1w]
theorem tutteZ_probe (x cat : List Bool) (n : ℕ) (P : OPar) (i j zu : ℕ) (hij : i < j) :
    tutteZ x cat n (gN2 n) (mkP P 1 (i * gN2 n + j) 1 0 zu) i j =
      if adjM x cat n (gN2 n) P i j then 1 else 0 := by
  unfold tutteZ aV
  rw [adjM_mkP]
  by_cases ha : adjM x cat n (gN2 n) P i j = true <;> simp [ha, mkP, hij]
def jBodyCost (N Y RC EC : ℕ) : ℕ := EC + (Y + 1) * (yBodyCost N RC + 2) + 12
def iBodyCost (N Y RC EC : ℕ) : ℕ := (N + 1) * (jBodyCost N Y RC EC + 2) + 2
def findCost (N Y RC EC : ℕ) : ℕ := RC + (N + 1) * (iBodyCost N Y RC EC + 2) + 11
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem pw_step {B : ℕ} (hB : 64 ≤ B) (k : ℕ) : 64 * B ^ k ≤ B ^ (k + 1) := by
  rw [pow_succ, mul_comm (B ^ k)]; exact Nat.mul_le_mul_right _ hB
theorem mul_le_pw {a b B i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) : a * b ≤ B ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb
theorem findCost_le {N Y RC EC B : ℕ} (hB : 64 ≤ B) (hN : N + 1 ≤ B) (hY : Y + 1 ≤ B)
    (hRC : RC ≤ B ^ 14) (hEC : EC ≤ B ^ 14) : findCost N Y RC EC ≤ B ^ 26 := by
  have p14 : 64 * B ^ 14 ≤ B ^ 15 := pw_step hB 14
  have p15 : 64 * B ^ 15 ≤ B ^ 16 := pw_step hB 15
  have p16 : 64 * B ^ 16 ≤ B ^ 17 := pw_step hB 16
  have p17 : 64 * B ^ 17 ≤ B ^ 18 := pw_step hB 17
  have p18 : 64 * B ^ 18 ≤ B ^ 19 := pw_step hB 18
  have p19 : 64 * B ^ 19 ≤ B ^ 20 := pw_step hB 19
  have p20 : 64 * B ^ 20 ≤ B ^ 21 := pw_step hB 20
  have p21 : 64 * B ^ 21 ≤ B ^ 22 := pw_step hB 21
  have p22 : 64 * B ^ 22 ≤ B ^ 23 := pw_step hB 22
  have p23 : 64 * B ^ 23 ≤ B ^ 24 := pw_step hB 23
  have p24 : 64 * B ^ 24 ≤ B ^ 25 := pw_step hB 24
  have p25 : 64 * B ^ 25 ≤ B ^ 26 := pw_step hB 25
  have h1 : 1 ≤ B ^ 14 := Nat.one_le_pow _ _ (by omega)
  have hB1 : B ≤ B ^ 1 := by rw [pow_one]
  have hu : uLoopCost N RC ≤ B ^ 16 := by
    unfold uLoopCost
    have : 2 * RC + 30 + 2 ≤ B ^ 15 := by omega
    have h' : (N + 1) * (2 * RC + 30 + 2) ≤ B ^ 16 := mul_le_pw (hN.trans hB1) this
    exact h'
  have hy : yBodyCost N RC ≤ B ^ 17 := by unfold yBodyCost; omega
  have hj : jBodyCost N Y RC EC ≤ B ^ 20 := by
    unfold jBodyCost
    have h2 : yBodyCost N RC + 2 ≤ B ^ 18 := by omega
    have : (Y + 1) * (yBodyCost N RC + 2) ≤ B ^ 19 := mul_le_pw (hY.trans hB1) h2
    omega
  have hi : iBodyCost N Y RC EC ≤ B ^ 23 := by
    unfold iBodyCost
    have h2 : jBodyCost N Y RC EC + 2 ≤ B ^ 21 := by omega
    have : (N + 1) * (jBodyCost N Y RC EC + 2) ≤ B ^ 22 := mul_le_pw (hN.trans hB1) h2
    omega
  unfold findCost
  have h2 : iBodyCost N Y RC EC + 2 ≤ B ^ 24 := by omega
  have : (N + 1) * (iBodyCost N Y RC EC + 2) ≤ B ^ 25 := mul_le_pw (hN.trans hB1) h2
  omega
theorem rkCost_le {N K m B : ℕ} (hB : 10000000 ≤ B) (hN16 : (N + 2) ^ 16 ≤ B ^ 2) (hN : N + 2 ≤ B)
    (hK : K + 2 ≤ B) (hm : m ≤ B ^ 3) : rkCost N K m ≤ B ^ 14 := by
  unfold rkCost engCost
  have hB1 : B ≤ B ^ 1 := by rw [pow_one]
  have c1 : 1000 ≤ B ^ 1 := by omega
  have c2 : 1000000 ≤ B ^ 1 := by omega
  have c3 : 200 ≤ B ^ 1 := by omega
  have a1 := mul_le_pw (mul_le_pw c1 (hN.trans hB1)) (hK.trans hB1)
  have a2 := mul_le_pw (mul_le_pw c2 hN16) (Nat.pow_le_pow_left hK 3)
  have a3 := mul_le_pw (mul_le_pw c3 (hN.trans hB1)) hm
  exact (mul_le_pw a1 (mul_le_pw a2 a3)).trans (le_of_eq rfl)
theorem gLg_ge (n : ℕ) : 3 ≤ gLg n := by
  unfold gLg
  have : 2 ≤ Nat.log 2 (4 * n * n + 4 * n + 4) := by
    have h := Nat.log_mono_right (b := 2) (show 4 ≤ 4 * n * n + 4 * n + 4 by omega)
    have h4 : Nat.log 2 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
    omega
  omega
theorem findCost_pc {n L C w N : ℕ} (hN : N ≤ 2 * n) :
    findCost N (gY n) (rkCost N (gK n) (C + w + entCost L C w + 2)) (entCost L C w) ≤ pc n L C w 26 := by
  unfold pc
  set B := 2 ^ gB n + L + C + gK n + w + 16 with hBdef
  have h8 := pow8_le_B n
  have hgb : 24 ≤ gB n := by have := gLg_ge n; unfold gB; omega
  have h24 : 2 ^ 24 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) hgb
  have hpB : 2 ^ gB n ≤ B := by rw [hBdef]; omega
  have hB : 10000000 ≤ B := by omega
  have hn8 : 2 * n + 2 ≤ (2 * n + 2) ^ 8 := Nat.le_self_pow (by norm_num) _
  have hN2 : N + 2 ≤ B := by omega
  have hN16 : (N + 2) ^ 16 ≤ B ^ 2 := by
    have : (N + 2) ^ 8 ≤ B := le_trans (Nat.pow_le_pow_left (by omega) 8) (h8.trans hpB)
    calc (N + 2) ^ 16 = ((N + 2) ^ 8) ^ 2 := by ring
      _ ≤ B ^ 2 := Nat.pow_le_pow_left this 2
  have hK : gK n + 2 ≤ B := by rw [hBdef]; omega
  have hE : entCost L C w ≤ B ^ 2 := by
    unfold entCost
    have : L + C + w + 10 ≤ B := by rw [hBdef]; omega
    calc 1000 * (L + C + w + 10) ≤ B * B := Nat.mul_le_mul (by omega) this
      _ = B ^ 2 := by ring
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hB23 : 2 * B ^ 2 ≤ B ^ 3 := by
    have : 64 * B ^ 2 ≤ B ^ 3 := pw_step (show 64 ≤ B by omega) 2
    omega
  have hm : C + w + entCost L C w + 2 ≤ B ^ 3 := by
    have : C + w + 2 ≤ B := by rw [hBdef]; omega
    omega
  have hRC := rkCost_le hB hN16 hN2 hK hm
  have hE14 : entCost L C w ≤ B ^ 14 := by
    have : B ^ 2 ≤ B ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hY : gY n + 1 ≤ B := by unfold gY gN2; omega
  exact findCost_le (by omega) (by omega) hY hRC hE14
end CatalyticMatching.Impl
end


