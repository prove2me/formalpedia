-- Prove2me | Definitions.hex_2b.hex_09.Def_RoundOptVSS_LCAssembly
-- name    : RoundOptVSS_LCAssembly
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T12:28:20.108132+00:00
-- url     : https://prove2.me/theorems/2b098c52-3c07-5139-9439-1762b90dd021
-- title:
--   Protocol 9 on the RoundOptVSS algebraic RAM, the computed result and the input relocation
-- statement:
--   Support code for the local-computation clause of Theorem 8.7 (Liu-Zhang and Masserova, STOC 2027 submission 1405): the end of the machine run of Protocol 9, the proof that the computed data agree with the output of the compiled protocol, and the first steps of moving the input out of the way. It builds on `RoundOptVSS_LCProtocol9`; everything is in the namespace `RoundOptVSS.Supplement.DevLC`.
-- source:
--   Liu-Zhang, Masserova, Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity, manuscript (STOC 2027 submission 1405), Theorem 8.7 (support code for local computation), p. 30, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1405.pdf

import Definitions.hex_d4.hex_14.Def_RoundOptVSS_LCProtocol9

section
/-! The closure, the recovery pass, the main loop and the final call. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

section Loops

variable {HI FHI W B : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh} {cOut cS : Program}

theorem mem_take_finRange {n t : ℕ} {x : Fin n} (h : x ∈ (List.finRange n).take t) :
    (x : ℕ) < t := by
  obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.1 h
  have : (x : ℕ) = i := by rw [← e]; simp
  omega

theorem sv {a : A 𝔼} {d i : ℕ} {z : ℤ} (h : i ≠ d) : (a.setv d z).v i = a.v i :=
  Function.update_of_ne h _ _

theorem Inv.setv {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) {d : ℕ} (hd : 3 ≤ d)
    (hd' : d < 100) (z : ℤ) : Inv HI FHI D O s (a.setv d z) :=
  I.keep (I.c.setv hd _) rfl rfl (fun _ h => sv (by omega)) (fun _ _ => rfl) (fun _ _ => rfl)

section Oracles

variable (S : Sz D W)
  (hM : ∀ (b : Fin D.n) (K : KeyT 𝔼 D.n D.ℓ),
    RunsWithin 𝔽 cOut (D.outInV ((b : ℕ) + 1) K) (layOpt layVec (O.outM b K)) B)
  (hS : ∀ (b : Fin D.n) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (mode : Bool),
    RunsWithin 𝔽 cS (D.searchInV ((b : ℕ) + 1) Z K (if mode then 1 else 0))
      (layOpt (layFin (layOpt layVec)) (O.srchM b Z K mode)) B)

include S hS in
theorem closeStep_run {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a)
    {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) :
    RunA 𝔽 (closeStep cS) a (2 * W * callK W B) (fun a' => Cst a' ∧
      Inv HI FHI D O s a' ∧ Flags HI 6 a' (O.zstep s.2 Z) ∧ LF a a') := by
  have hW := S.w
  have hbig := callK_big (B := B) S
  have hc := I.c
  unfold closeStep
  have hK : W * (2 * callK W B) = 2 * W * callK W B := by ring
  have hWC : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have h2 : 2 * W * callK W B = 2 * (W * callK W B) := by ring
  have hL : D.n * (callK W B + 100 * W + 3) ≤ W * callK W B + W * (100 * W + 3) := by
    have := Nat.mul_le_mul_right (callK W B + 100 * W + 3) S.n
    have e : W * (callK W B + 100 * W + 3) = W * callK W B + W * (100 * W + 3) := by ring
    omega
  have hL2 : W * (100 * W + 3) + 100 ≤ W * callK W B :=
    le_trans (by nlinarith) (Nat.mul_le_mul_left W (show 101 * W + 10 ≤ callK W B by omega))
  refine seqA' (k1 := 1) (k2 := 2 * W * callK W B - 1) (mov_run hc 42 107) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 42 (a.v 107) with ha1
  have I1 : Inv HI FHI D O s a1 := I.setv (by omega) (by omega) _
  have TZ1 : Flags HI 6 a1 Z := TZ
  have e42 : a1.v 42 = (D.n : ℤ) := by
    have : a1.v 42 = a.v 107 := by simp [ha1]
    rw [this]; exact I.f.e.g.n
  have lf1 : LF a a1 := fun i hi => sv (by omega)
  set J : ℕ → A 𝔼 → Prop := fun t q => Inv HI FHI D O s q ∧ Flags HI 6 q Z ∧
    q.v 45 = (t : ℤ) ∧ q.v 42 = vOf D.n (firstF O s.2 Z t) ∧ LF a q with hJ
  refine seqA' (k1 := D.n * (callK W B + 100 * W + 3) + 3) (k2 := 8)
    (Q1 := fun q => J D.n q) ?_ ?_ (by omega)
  · refine forUp_run (k := callK W B + 100 * W) D.n J (by omega) ?_ ?_ ?_ ?_ le_rfl
    · refine ⟨I1.setv (by omega) (by omega) _, TZ1, by simp, ?_,
        fun i hi => (sv (by omega)).trans (lf1 i hi)⟩
      rw [sv (by omega), e42]
      rfl
    · rintro t _ q ⟨Iq, _, h45, _, _⟩
      exact ⟨Iq.c, h45, Iq.f.e.g.n⟩
    · rintro t ht q ⟨Iq, TZq, h45, h42, lf⟩
      refine (searchOne_run (𝔽 := 𝔽) S hS ⟨t, ht⟩ Iq TZq h45 (firstF O s.2 Z t)
        (fun x hx => mem_take_finRange (List.mem_of_find?_eq_some hx)) h42).mono le_rfl ?_
      rintro q1 ⟨c1, I1', TZ1', sf, e⟩
      refine ⟨c1, sf.v45.trans h45, I1'.setv (by omega) (by omega) _, TZ1', by simp, ?_,
        fun i hi => (sv (by omega)).trans ((lf.trans sf.lf) i hi)⟩
      rw [sv (by omega), e, firstF_succ s.2 Z t ht]
    · intro q h
      exact h
  rintro q ⟨Iq, TZq, _, h42, lf⟩
  have n107 : q.v 107 = (D.n : ℤ) := Iq.f.e.g.n
  have efull : firstF O s.2 Z D.n = (List.finRange D.n).find? (O.found s.2 Z) := by
    unfold firstF
    rw [List.take_of_length_le (by simp)]
  rw [efull] at h42
  unfold Orc.zstep
  refine (ifA (k := 4) (fun h => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  · rw [h42, n107] at h
    rcases hf : (List.finRange D.n).find? (O.found s.2 Z) with _ | x
    · rw [hf] at h
      simp [vOf] at h
    rw [hf] at h42
    have hx := x.isLt
    refine (aset_run (𝔽 := 𝔽) Iq.c (base := 129) (j := 42) (src := 1) (k := x) (by omega)
      (by omega) Iq.f.b.z h42).mono le_rfl ?_
    rintro q1 rfl
    set q1 : A 𝔼 := { q.setv 57 (hA (HI + 6 * D.n + x)) with
      h := Function.update q.h (HI + 6 * D.n + x) (q.v 1) } with hq1
    have v1 : ∀ i, i ≠ 57 → q1.v i = q.v i := fun i h => Function.update_of_ne h _ _
    have c1 : Cst q1 := ⟨(v1 0 (by omega)).trans Iq.c.z, (v1 1 (by omega)).trans Iq.c.o,
      (v1 2 (by omega)).trans Iq.c.f⟩
    have h1 : q1.h = Function.update q.h (HI + 6 * D.n + x) 1 := by
      show Function.update q.h _ (q.v 1) = _
      rw [Iq.c.o]
    refine ⟨c1, Iq.keep c1 rfl rfl (fun i h => v1 i (by omega))
      (fun y hy => by rw [h1, Function.update_of_ne (by omega)]) (fun _ _ => rfl),
      fun j => ?_, fun i hi => (v1 i (by omega)).trans (lf i hi)⟩
    show q1.h _ = if j ∈ insert x Z then 1 else 0
    rw [h1]
    by_cases hj : j = x
    · subst hj
      rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
    · have : (j : ℕ) ≠ x := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne (by omega), TZq j]
      simp [Finset.mem_insert, hj]
  · rw [h42, n107] at h
    rcases hf : (List.finRange D.n).find? (O.found s.2 Z) with _ | x
    · exact skipA ⟨Iq.c, Iq.c, Iq, TZq, lf⟩
    · rw [hf] at h
      have := x.isLt
      simp [vOf] at h

include S hS in
theorem closeZ_run {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) :
    RunA 𝔽 (closeZ cS) a (3 * W ^ 2 * callK W B) (fun a' =>
      Inv HI FHI D O s a' ∧ Flags HI 6 a' (O.close s.2 s.1) ∧
      ∀ i, i = 47 ∨ 100 ≤ i → a'.v i = a.v i) := by
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold closeZ
  have hWC : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have hWWC : 20 * (W * callK W B) ≤ W * (W * callK W B) := Nat.mul_le_mul_right _ hW
  have e3 : 3 * W ^ 2 * callK W B = 3 * (W * (W * callK W B)) := by ring
  have e2 : 2 * W * callK W B = 2 * (W * callK W B) := by ring
  have hn1 : (D.n + 1) * (2 * W * callK W B + 3)
      ≤ 2 * (W * (W * callK W B)) + 2 * (W * callK W B) + 3 * W + 3 := by
    have := Nat.mul_le_mul_right (2 * W * callK W B + 3) (Nat.succ_le_succ S.n)
    have e : (W + 1) * (2 * W * callK W B + 3)
        = 2 * (W * (W * callK W B)) + 2 * (W * callK W B) + 3 * W + 3 := by ring
    exact this.trans e.le
  refine seqA' (k1 := W * 11 + 3) (k2 := 3 * W ^ 2 * callK W B - (W * 11 + 3))
    (copyU_run (𝔽 := 𝔽) S I.f I.t.u) ?_ (by omega)
  rintro a1 ⟨c1, v1, h1, TZ1, fh1, s1, fs1⟩
  have I1 : Inv HI FHI D O s a1 := I.keep c1 s1 fs1 (fun i h => v1 i (by omega))
    (fun x hx => h1 x (by omega)) (fun _ _ => by rw [fh1])
  set J : ℕ → A 𝔼 → Prop := fun t q => Inv HI FHI D O s q ∧
    Flags HI 6 q ((O.zstep s.2)^[t] s.1) ∧ q.v 46 = (t : ℤ) ∧
    (∀ i, i = 47 ∨ 100 ≤ i → q.v i = a.v i) with hJ
  refine forUp_run (k := 2 * W * callK W B) (D.n + 1) J (by omega) ?_ ?_ ?_ ?_
    (K := 3 * W ^ 2 * callK W B - (W * 11 + 3)) (by omega)
  · refine ⟨I1.setv (by omega) (by omega) _, TZ1, by simp, fun i hi => ?_⟩
    rw [sv (by omega)]; exact v1 i (by omega)
  · rintro t _ q ⟨Iq, _, h46, _⟩
    exact ⟨Iq.c, h46, Iq.f.e.g.np1⟩
  · rintro t _ q ⟨Iq, TZq, h46, lf⟩
    refine (closeStep_run (𝔽 := 𝔽) S hS Iq TZq).mono le_rfl ?_
    rintro q1 ⟨c1', I1', TZ1', lf1⟩
    refine ⟨c1', (lf1 46 (Or.inl rfl)).trans h46, I1'.setv (by omega) (by omega) _, ?_, by simp,
      fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply']; exact TZ1'
    · rw [sv (by omega), lf1 i (by omega)]; exact lf i hi
  · rintro q ⟨Iq, TZq, _, lf⟩
    exact ⟨Iq, TZq, lf⟩

include S hM hS in
theorem recOne_run (b : Fin D.n) {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a)
    {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) (h45 : a.v 45 = (b : ℕ))
    (h61 : a.v 61 = hA (FHI + b * D.m)) :
    RunA 𝔽 (recOne cOut cS) a (3 * callK W B) (fun a' => Cst a' ∧
      Inv HI FHI D O (O.rstep Z s b) a' ∧ Flags HI 6 a' Z ∧ LF a a' ∧
      a'.v 45 = a.v 45 ∧ a'.v 61 = a.v 61) := by
  have hb := b.isLt
  have hc := I.c
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold recOne
  refine seqA' (k1 := 4) (k2 := 3 * callK W B - 4)
    (aget_run (𝔽 := 𝔽) hc (d := 55) (base := 128) (j := 45) (by omega) (by omega) I.f.b.u h45)
    ?_ (by omega)
  rintro a1 ha1
  have f1 : BodyF a a1 := by
    subst ha1
    exact ((BodyF.rfl' a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have e55 : a1.v 55 = a.h (HI + 5 * D.n + b) := by subst ha1; simp
  have c1 := f1.cst hc
  have I1 : Inv HI FHI D O s a1 := I.keep c1 f1.s f1.fs (fun i h => f1.v i (by omega))
    (fun _ _ => by rw [f1.h]) (fun _ _ => by rw [f1.fh])
  have TZ1 : Flags HI 6 a1 Z := fun j => by rw [f1.h]; exact TZ j
  have v1 : ∀ i, (31 ≤ i ∧ i < 55) ∨ 60 ≤ i → a1.v i = a.v i := fun i h => f1.v i (by omega)
  unfold Orc.rstep
  refine (ifA (k := 3 * callK W B - 6) (fun h => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  swap
  · rw [c1.z, e55] at h
    have hm : b ∉ s.1 := by
      intro hm
      rw [I.t.u b, if_pos hm] at h
      omega
    rw [if_neg hm]
    exact skipA ⟨c1, c1, I1, TZ1, fun i hi => v1 i (by omega), v1 45 (by omega),
      v1 61 (by omega)⟩
  rw [c1.z, e55] at h
  have hm : b ∈ s.1 := by
    by_contra hm
    rw [I.t.u b, if_neg hm] at h
    omega
  rw [if_pos hm]
  have h45_1 : a1.v 45 = (b : ℕ) := (v1 45 (by omega)).trans h45
  set a2 := a1.setv 40 (((b : ℕ) + 1 : ℕ) : ℤ) with ha2
  refine stepA (k := 3 * callK W B - 7) (a' := a2) rfl
    (by rw [e_vadd, h45_1, c1.o]; push_cast; rfl) ?_ |>.mono (by omega) fun _ h => h
  have I2 : Inv HI FHI D O s a2 := I1.setv (by omega) (by omega) _
  have TZ2 : Flags HI 6 a2 Z := TZ1
  refine seqA' (k1 := W * (20 + 14) + 4 * W + 20) (k2 := 3 * callK W B - 7 - (38 * W + 20))
    (keyLoop_run (𝔽 := 𝔽) (p := (b : ℕ) + 1) (kb := 20) (body := bodySearch) S I2.c I2.f.b
      I2.f.e.g.n (by simp [ha2]) (by omega) (O.sKeys b s.2)
      (fun j a3 c k h50 rr => bodySearch_run I2.f I2.t j c k h50 rr)) ?_ (by omega)
  rintro a3 ⟨c3, k3, TK3⟩
  have I3 := I2.kt c3 k3
  have TZ3 : Flags HI 6 a3 Z := flags_kt (a := a2) TZ2 k3
  refine seqA' (k1 := W * 19 + 3) (k2 := 3 * callK W B - 7 - (38 * W + 20) - (19 * W + 3))
    (zbLoop_run (𝔽 := 𝔽) S I3.f TZ3) ?_ (by omega)
  rintro a4 ⟨c4, k4, ZT4, h4⟩
  have I4 := I3.kt c4 k4
  have TZ4 : Flags HI 6 a4 Z := flags_kt TZ3 k4
  have TK4 : KeyTab HI a4 (O.sKeys b s.2) :=
    TK3.keepB I3.f.b (k4.v 120 (by omega)) (k4.v 121 (by omega))
      (fun x p q => h4 x (by omega)) k4.fh
  set a5 := a4.setv 43 0 with ha5
  refine stepA (k := 3 * callK W B - 7 - (38 * W + 20) - (19 * W + 3) - 1) (a' := a5) rfl
    (e_vconst a4 43 0) ?_ |>.mono (by omega) fun _ h => h
  have I5 : Inv HI FHI D O s a5 := I4.setv (by omega) (by omega) _
  have TZ5 : Flags HI 6 a5 Z := TZ4
  have v5 : ∀ i, i ≠ 43 → a5.v i = a4.v i := fun i h => sv h
  have ZT5 : ZTab HI a5 (Z \ O.bad) := by
    unfold ZTab at *
    rw [v5 122 (by omega)]; exact ZT4
  have TK5 : KeyTab HI a5 (O.sKeys b s.2) :=
    TK4.keepB I4.f.b (v5 120 (by omega)) (v5 121 (by omega)) (fun _ _ _ => rfl) rfl
  have chain : ∀ i, i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a5.v i = a.v i := by
    intro i hi
    rw [v5 i (by omega), k4.v i (by omega), k3.v i (by omega), show a2.v i = a1.v i from
      sv (by omega)]
    exact v1 i (by omega)
  have h40_5 : a5.v 40 = (((b : ℕ) + 1 : ℕ) : ℤ) := by
    rw [v5 40 (by omega), k4.v 40 (by omega), k3.v 40 (by omega)]; simp [ha2]
  have hsr : RunsWithin 𝔽 cS (D.searchInV ((b : ℕ) + 1) (Z \ O.bad) (O.sKeys b s.2) 0)
      (layOpt (layFin (layOpt layVec)) (O.srchM b (Z \ O.bad) (O.sKeys b s.2) false)) B := by
    simpa using hS b (Z \ O.bad) (O.sKeys b s.2) false
  refine seqA' (k1 := callK W B) (k2 := callK W B + 200 * W)
    (callParse_run (𝔽 := 𝔽) S I5.f I5.z I5.t (i := (b : ℕ) + 1) (by omega) h40_5 TK5 ZT5 TZ5
      (b := 0) (by simp [ha5]) hsr) ?_ (by omega)
  rintro a6 ⟨c6, z6, F6, T6, e41, v6, TZ6, kr⟩
  have I6 : Inv HI FHI D O s a6 := ⟨c6, z6, F6, T6⟩
  have chain6 : ∀ i, i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a6.v i = a.v i :=
    fun i hi => (v6 i (by omega)).trans (chain i hi)
  have h40_6 : a6.v 40 = (((b : ℕ) + 1 : ℕ) : ℤ) := (v6 40 (by omega)).trans h40_5
  refine (ifA (k := callK W B + 200 * W - 2) (fun h => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  swap
  · rw [c6.z, e41] at h
    have hn : O.srchM b (Z \ O.bad) (O.sKeys b s.2) false = none := by
      cases hh' : O.srchM b (Z \ O.bad) (O.sKeys b s.2) false with
      | none => rfl
      | some x => rw [hh'] at h; simp [otag] at h
    rw [hn]
    exact skipA ⟨c6, c6, I6, TZ6, fun i hi => chain6 i (by omega),
      (chain6 45 (by omega)).trans rfl, chain6 61 (by omega)⟩
  rw [c6.z, e41] at h
  obtain ⟨kt, hkt⟩ : ∃ kt, O.srchM b (Z \ O.bad) (O.sKeys b s.2) false = some kt := by
    cases hh' : O.srchM b (Z \ O.bad) (O.sKeys b s.2) false with
    | none => rw [hh'] at h; simp [otag] at h
    | some x => exact ⟨x, rfl⟩
  rw [hkt]
  have TK6 := kr kt hkt
  refine seqA' (k1 := W * (24 + 14) + 4 * W + 20) (k2 := callK W B)
    (keyLoop_run (𝔽 := 𝔽) (p := (b : ℕ) + 1) (kb := 24) (body := bodyRec) S I6.c I6.f.b
      I6.f.e.g.n h40_6 (by omega) (O.rKeys b Z s.2 kt)
      (fun j a7 c k h50 rr => bodyRec_run I6.f I6.t TZ6 TK6 j c k h50 rr)) ?_ (by omega)
  rintro a7 ⟨c7, k7, TK7⟩
  have I7 := I6.kt c7 k7
  have TZ7 : Flags HI 6 a7 Z := flags_kt TZ6 k7
  have chain7 : ∀ i, i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a7.v i = a.v i :=
    fun i hi => (k7.v i (by omega)).trans (chain6 i hi)
  refine (callOut_run (𝔽 := 𝔽) S I7.f I7.z I7.t b ((k7.v 40 (by omega)).trans h40_6)
    ((chain7 45 (by omega)).trans h45) ((chain7 61 (by omega)).trans h61) TK7
    (hM b _)).mono le_rfl ?_
  rintro a8 ⟨c8, z8, F8, T8, u8⟩
  have chain8 : ∀ i, i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a8.v i = a.v i :=
    fun i hi => (u8.mf.v i (by omega)).trans (chain7 i hi)
  have TZ8 : Flags HI 6 a8 Z := fun j => by
    have := j.isLt
    rw [u8.z _ (by omega) (by omega)]; exact TZ7 j
  exact ⟨c8, ⟨c8, z8, F8, T8⟩, TZ8, fun i hi => chain8 i (by omega), chain8 45 (by omega),
    chain8 61 (by omega)⟩

include S hM hS in
theorem recover_run {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a)
    {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) :
    RunA 𝔽 (recover cOut cS) a (4 * W * callK W B) (fun a' =>
      Inv HI FHI D O (O.rall Z s) a' ∧ LF a a') := by
  have hc := I.c
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold recover
  have hWC : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have e4 : 4 * W * callK W B = 4 * (W * callK W B) := by ring
  have hn : D.n * (3 * callK W B + 1 + 3) ≤ 3 * (W * callK W B) + 4 * W := by
    have := Nat.mul_le_mul_right (3 * callK W B + 1 + 3) S.n
    have e : W * (3 * callK W B + 1 + 3) = 3 * (W * callK W B) + 4 * W := by ring
    omega
  refine seqA' (k1 := 1) (k2 := 4 * W * callK W B - 1) (mov_run hc 61 132) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 61 (a.v 132) with ha1
  have I1 : Inv HI FHI D O s a1 := I.setv (by omega) (by omega) _
  have TZ1 : Flags HI 6 a1 Z := TZ
  set sR : ℕ → Orc.PSt D := fun t => ((List.finRange D.n).take t).foldl (O.rstep Z) s with hsR
  set J : ℕ → A 𝔼 → Prop := fun t q => Inv HI FHI D O (sR t) q ∧ Flags HI 6 q Z ∧
    q.v 45 = (t : ℤ) ∧ q.v 61 = hA (FHI + t * D.m) ∧ LF a q with hJ
  refine forUp_run (k := 3 * callK W B + 1) D.n J (by omega) ?_ ?_ ?_ ?_
    (K := 4 * W * callK W B - 1) (by omega)
  · refine ⟨I1.setv (by omega) (by omega) _, TZ1, by simp, ?_,
      fun i hi => (sv (by omega)).trans (sv (by omega))⟩
    rw [sv (by omega)]
    have : a1.v 61 = a.v 132 := by simp [ha1]
    rw [this, I.f.b.c, Nat.zero_mul, Nat.add_zero]
  · rintro t _ q ⟨Iq, _, h45, _, _⟩
    exact ⟨Iq.c, h45, Iq.f.e.g.n⟩
  · rintro t ht q ⟨Iq, TZq, h45, h61, lf⟩
    refine seqA' (k1 := 3 * callK W B) (k2 := 1)
      (recOne_run (𝔽 := 𝔽) S hM hS ⟨t, ht⟩ Iq TZq h45 h61) ?_ le_rfl
    rintro q1 ⟨c1, I1', TZ1', lf1, e45, e61⟩
    have h61' : q1.v 61 = hA (FHI + t * D.m) := e61.trans h61
    refine lastA (a' := q1.setv 61 (hA (FHI + (t + 1) * D.m))) rfl ?_ ?_
    · rw [e_vadd, h61', I1'.f.b.m4, ← hA_add]
      congr 2
      rw [show FHI + t * D.m + D.m = FHI + (t + 1) * D.m by ring]
    set q2 := q1.setv 61 (hA (FHI + (t + 1) * D.m)) with hq2
    have I2 : Inv HI FHI D O (O.rstep Z (sR t) ⟨t, ht⟩) q2 := I1'.setv (by omega) (by omega) _
    have e45' : q2.v 45 = (t : ℤ) := (sv (by omega)).trans (e45.trans h45)
    refine ⟨I2.c, e45', ?_, TZ1', by simp, ?_, fun i hi => ?_⟩
    · have : sR (t + 1) = O.rstep Z (sR t) ⟨t, ht⟩ := by
        simp only [hsR]
        rw [take_finRange_succ D.n t ht, List.foldl_append]
        rfl
      rw [this]
      exact I2.setv (by omega) (by omega) _
    · rw [sv (by omega)]; simp [hq2]
    · rw [sv (by omega), show q2.v i = q1.v i from sv (by omega)]
      exact (lf.trans lf1) i hi
  · rintro q ⟨Iq, _, _, _, lf⟩
    have : sR D.n = O.rall Z s := by
      simp only [hsR, Orc.rall]
      rw [List.take_of_length_le (by simp)]
    exact ⟨this ▸ Iq, lf⟩

include S hM hS in
theorem mainLoop_run {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) :
    RunA 𝔽 (mainLoop cOut cS) a (4 * W ^ 3 * callK W B) (fun a' =>
      Inv HI FHI D O (O.T^[D.n + 1] s) a' ∧ ∀ i, 100 ≤ i → a'.v i = a.v i) := by
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold mainLoop
  have x1 : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have x2 : 20 * (W * callK W B) ≤ W * (W * callK W B) := Nat.mul_le_mul_right _ hW
  have x3 : 20 * (W * (W * callK W B)) ≤ W * (W * (W * callK W B)) :=
    Nat.mul_le_mul_right _ hW
  have e4 : 4 * W ^ 3 * callK W B = 4 * (W * (W * (W * callK W B))) := by ring
  have e3 : 3 * W ^ 2 * callK W B = 3 * (W * (W * callK W B)) := by ring
  have e1 : 4 * W * callK W B = 4 * (W * callK W B) := by ring
  have hn : (D.n + 1) * (3 * W ^ 2 * callK W B + 4 * W * callK W B + 3)
      ≤ 3 * (W * (W * (W * callK W B))) + 7 * (W * (W * callK W B))
        + 4 * (W * callK W B) + 3 * W + 3 := by
    have := Nat.mul_le_mul_right (3 * W ^ 2 * callK W B + 4 * W * callK W B + 3)
      (Nat.succ_le_succ S.n)
    have e : (W + 1) * (3 * W ^ 2 * callK W B + 4 * W * callK W B + 3)
        = 3 * (W * (W * (W * callK W B))) + 7 * (W * (W * callK W B))
          + 4 * (W * callK W B) + 3 * W + 3 := by ring
    exact this.trans e.le
  set J : ℕ → A 𝔼 → Prop := fun t q => Inv HI FHI D O (O.T^[t] s) q ∧ q.v 47 = (t : ℤ) ∧
    (∀ i, 100 ≤ i → q.v i = a.v i) with hJ
  refine forUp_run (k := 3 * W ^ 2 * callK W B + 4 * W * callK W B) (D.n + 1) J (by omega)
    ?_ ?_ ?_ ?_ (K := 4 * W ^ 3 * callK W B) (by omega)
  · exact ⟨I.setv (by omega) (by omega) _, by simp, fun i hi => sv (by omega)⟩
  · rintro t _ q ⟨Iq, h47, _⟩
    exact ⟨Iq.c, h47, Iq.f.e.g.np1⟩
  · rintro t _ q ⟨Iq, h47, lf⟩
    refine seqA' (k1 := 3 * W ^ 2 * callK W B) (k2 := 4 * W * callK W B)
      (closeZ_run (𝔽 := 𝔽) S hS Iq) ?_ le_rfl
    rintro q1 ⟨I1, TZ1, lf1⟩
    refine (recover_run (𝔽 := 𝔽) S hM hS I1 TZ1).mono le_rfl ?_
    rintro q2 ⟨I2, lf2⟩
    have h47' : q2.v 47 = (t : ℤ) := by
      rw [lf2 47 (by omega), lf1 47 (by omega)]; exact h47
    refine ⟨I2.c, h47', ?_, by simp, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply']
      exact I2.setv (by omega) (by omega) _
    · rw [sv (by omega), lf2 i (by omega), lf1 i (by omega)]; exact lf i hi
  · rintro q ⟨Iq, _, lf⟩
    exact ⟨Iq, lf⟩

include S hS in
theorem finalPhase_run {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) (hhW : hh ≤ W)
    (h0 : ∀ K : KeyT 𝔼 D.n D.ℓ,
      RunsWithin 𝔽 cOut (D.outInV 0 K) (layOpt layVec (O.out0 K)) B) :
    RunA 𝔽 (finalPhase cOut cS) a (4 * W ^ 2 * callK W B) (fun a' => Cst a' ∧
      (∀ i, 100 ≤ i → a'.v i = a.v i) ∧ a'.v 41 = otag (O.out0 (O.starK s)) ∧
      ∀ r, O.out0 (O.starK s) = some r → a'.v 81 = (hh : ℤ) ∧
        ∀ i : Fin hh, a'.fh (FHI + 3 * (D.n * D.m) + i) = r i) := by
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold finalPhase
  have x1 : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have x2 : 20 * (W * callK W B) ≤ W * (W * callK W B) := Nat.mul_le_mul_right _ hW
  have e4 : 4 * W ^ 2 * callK W B = 4 * (W * (W * callK W B)) := by ring
  have e3 : 3 * W ^ 2 * callK W B = 3 * (W * (W * callK W B)) := by ring
  refine seqA' (k1 := 3 * W ^ 2 * callK W B) (k2 := callK W B + 100 * W)
    (closeZ_run (𝔽 := 𝔽) S hS I) ?_ (by omega)
  rintro a1 ⟨I1, TZ1, lf1⟩
  set a2 := a1.setv 40 0 with ha2
  refine stepA (k := callK W B + 100 * W - 1) (a' := a2) rfl (e_vconst a1 40 0) ?_
    |>.mono (by omega) fun _ h => h
  have I2 : Inv HI FHI D O s a2 := I1.setv (by omega) (by omega) _
  have TZ2 : Flags HI 6 a2 (O.close s.2 s.1) := TZ1
  refine seqA' (k1 := W * (20 + 14) + 4 * W + 20) (k2 := callK W B)
    (keyLoop_run (𝔽 := 𝔽) (p := 0) (kb := 20) (body := bodyFinal) S I2.c I2.f.b
      I2.f.e.g.n (by simp [ha2]) (by omega) (O.starK s)
      (fun j a3 c k h50 rr => bodyFinal_run I2.f I2.t TZ2 j c k h50 rr)) ?_ (by omega)
  rintro a3 ⟨c3, k3, TK3⟩
  have I3 := I2.kt c3 k3
  refine (callFinal_run (𝔽 := 𝔽) S I3.f I3.z hhW (by rw [k3.v 40 (by omega)]; simp [ha2]) TK3
    (h0 _)).mono le_rfl ?_
  rintro a4 ⟨c4, _, v4, e41, hr⟩
  refine ⟨c4, fun i hi => ?_, e41, hr⟩
  rw [v4 i hi, k3.v i (by omega), show a2.v i = a1.v i from sv (by omega)]
  exact lf1 i (by omega)

/-- The cost of the whole protocol. -/
abbrev protoK (W B : ℕ) : ℕ := 5 * W ^ 3 * callK W B

include S hM hS in
theorem protoBlk_run {a : A 𝔼} (I : Inv HI FHI D O (∅, fun _ => none) a) (hhW : hh ≤ W)
    (h0 : ∀ K : KeyT 𝔼 D.n D.ℓ,
      RunsWithin 𝔽 cOut (D.outInV 0 K) (layOpt layVec (O.out0 K)) B) :
    RunA 𝔽 (protoBlk cOut cS) a (protoK W B) (fun a' => Cst a' ∧
      (∀ i, 100 ≤ i → a'.v i = a.v i) ∧ a'.v 41 = otag O.result ∧
      ∀ r, O.result = some r → a'.v 81 = (hh : ℤ) ∧
        ∀ i : Fin hh, a'.fh (FHI + 3 * (D.n * D.m) + i) = r i) := by
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold protoBlk protoK
  have x1 : 20 * callK W B ≤ W * callK W B := Nat.mul_le_mul_right _ hW
  have x2 : 20 * (W * callK W B) ≤ W * (W * callK W B) := Nat.mul_le_mul_right _ hW
  have x3 : 20 * (W * (W * callK W B)) ≤ W * (W * (W * callK W B)) :=
    Nat.mul_le_mul_right _ hW
  have e5 : 5 * W ^ 3 * callK W B = 5 * (W * (W * (W * callK W B))) := by ring
  have e4 : 4 * W ^ 3 * callK W B = 4 * (W * (W * (W * callK W B))) := by ring
  have e2 : 4 * W ^ 2 * callK W B = 4 * (W * (W * callK W B)) := by ring
  have e1 : 2 * W * callK W B = 2 * (W * callK W B) := by ring
  refine seqA' (k1 := 2 * W * callK W B + 10)
    (k2 := 4 * W ^ 3 * callK W B + 4 * W ^ 2 * callK W B)
    (initLoop_run (𝔽 := 𝔽) S hM I) ?_ (by omega)
  rintro a1 ⟨I1, lf1⟩
  refine seqA' (k1 := 4 * W ^ 3 * callK W B) (k2 := 4 * W ^ 2 * callK W B)
    (mainLoop_run (𝔽 := 𝔽) S hM hS I1) ?_ le_rfl
  rintro a2 ⟨I2, lf2⟩
  refine (finalPhase_run (𝔽 := 𝔽) S hS I2 hhW h0).mono le_rfl ?_
  rintro a3 ⟨c3, v3, e41, hr⟩
  refine ⟨c3, fun i hi => ?_, e41, hr⟩
  rw [v3 i hi, lf2 i hi]
  exact lf1 i (by omega)

end Oracles

end Loops

end RoundOptVSS.Supplement.DevLC
end

section
/-! Parsing the input and building the tables of Protocol 9. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Cursors with bounds -/

/-- The cursor points at `u`, and `u` lies below `HI`, `FHI`. -/
def PtB (HI FHI : ℕ) (a : A 𝔼) (u : MVal 𝔼) : Prop := GPb HI FHI a 3 u

theorem PtB.pt {HI FHI : ℕ} {a : A 𝔼} {u : MVal 𝔼} (h : PtB HI FHI a u) : Pt a u := by
  obtain ⟨x, y, p, q, v, _⟩ := h.ex
  exact ⟨x, y, p, q, v⟩

theorem GPb.move {HI FHI : ℕ} {a a' : A 𝔼} {g g' : ℕ} {u : MVal 𝔼} (G : GPb HI FHI a g u)
    (p : a'.v g' = a.v g) (q : a'.v (g' + 1) = a.v (g + 1)) (hh : a'.h = a.h)
    (hf : a'.fh = a.fh) : GPb HI FHI a' g' u := by
  obtain ⟨x, y, r, s, v, b1, b2⟩ := G.ex
  exact ⟨x, y, p.trans r, q.trans s, valAt_congr v hh hf, b1, b2⟩

theorem loadB {HI FHI : ℕ} {a : A 𝔼} (hc : Cst a) {g : ℕ} (hg : 8 ≤ g) {u : MVal 𝔼}
    (h : GPb HI FHI a g u) :
    RunA 𝔽 (load g) a 2 (fun a' => Cst a' ∧ Keep 8 a a' ∧ PtB HI FHI a' u) := by
  unfold load
  refine seqA' (k1 := 1) (k2 := 1) (mov_run hc 3 g) ?_ le_rfl
  rintro a1 rfl
  have c1 : Cst (a.setv 3 (a.v g)) := hc.setv (by omega) _
  refine (mov_run c1 4 (g + 1)).mono le_rfl ?_
  rintro a2 rfl
  refine ⟨c1.setv (by omega) _, ⟨fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    h.move ?_ ?_ rfl rfl⟩
  · rw [sv (by omega), sv (by omega)]
  · rw [sv (by omega)]; simp
  · simp [Function.update_apply, show g + 1 ≠ 3 by omega]

structure SaveF (g : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ g → i ≠ g + 1 → a'.v i = a.v i
  s : a'.s = a.s
  h : a'.h = a.h
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh

theorem saveB {HI FHI : ℕ} {a : A 𝔼} (hc : Cst a) {g : ℕ} (hg : 8 ≤ g) {u : MVal 𝔼}
    (h : PtB HI FHI a u) :
    RunA 𝔽 (save g) a 2 (fun a' => Cst a' ∧ PtB HI FHI a' u ∧ GPb HI FHI a' g u ∧
      SaveF g a a') := by
  unfold save
  refine seqA' (k1 := 1) (k2 := 1) (mov_run hc g 3) ?_ le_rfl
  rintro a1 rfl
  have c1 : Cst (a.setv g (a.v 3)) := hc.setv (by omega) _
  refine (mov_run c1 (g + 1) 4).mono le_rfl ?_
  rintro a2 rfl
  set a2 := (a.setv g (a.v 3)).setv (g + 1) ((a.setv g (a.v 3)).v 4) with ha2
  have v : ∀ i, i ≠ g → i ≠ g + 1 → a2.v i = a.v i := by
    intro i p q; rw [sv q, sv p]
  refine ⟨c1.setv (by omega) _, h.move (v 3 (by omega) (by omega))
    (v 4 (by omega) (by omega)) rfl rfl, h.move ?_ ?_ rfl rfl, ⟨v, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [sv (by omega)]; simp
  · simp [ha2, Function.update_apply, show (4 : ℕ) ≠ g by omega]

theorem carB {HI FHI : ℕ} {a : A 𝔼} (hc : Cst a) {u w : MVal 𝔼}
    (h : PtB HI FHI a (.cons u w)) :
    RunA 𝔽 car a 1 (fun a' => Cst a' ∧ Keep 8 a a' ∧ PtB HI FHI a' u) := by
  obtain ⟨x, y, p, q, v, b1, b2⟩ := h.ex
  obtain ⟨_, vu, _⟩ := valAt_cons.1 v
  refine lastA (a' := a.setv 3 (hA (x + 1))) rfl
    (by rw [e_vadd, p, hc.f, hA_succ]) ?_
  have k : ∀ i, i ≠ 3 → (a.setv 3 (hA (x + 1))).v i = a.v i := fun i h => sv h
  refine ⟨hc.setv (by omega) _, ⟨fun i hi => k i (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨x + 1, y, by simp, (k 4 (by omega)).trans q, vu, ?_, ?_⟩⟩
  · simp only [MVal.ints, List.length_cons, List.length_append] at b1; omega
  · simp only [MVal.flds, List.length_append] at b2; omega

theorem cdrB {HI FHI : ℕ} {a : A 𝔼} (hc : Cst a) {u w : MVal 𝔼}
    (h : PtB HI FHI a (.cons u w)) :
    RunA 𝔽 cdr a (16 * lz u + 4) (fun a' => Cst a' ∧ Keep 8 a a' ∧ PtB HI FHI a' w) := by
  obtain ⟨x, y, p, q, v, b1, b2⟩ := h.ex
  obtain ⟨_, vu, vw⟩ := valAt_cons.1 v
  unfold cdr
  refine seqA' (k1 := 1) (k2 := 16 * lz u + 3)
    (Q1 := fun a1 => a1 = a.setv 3 (hA (x + 1)))
    (lastA rfl (by rw [e_vadd, p, hc.f, hA_succ]) rfl) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 3 (hA (x + 1)) with ha1
  have c1 : Cst a1 := hc.setv (by omega) _
  have k1 : Keep 8 a a1 := ⟨fun i hi => sv (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩
  have p1 : a1.v 3 = hA (x + 1) := by simp [ha1]
  have q1 : a1.v 4 = hA y := (sv (by omega : (4 : ℕ) ≠ 3)).trans q
  refine (skip_run c1 p1 q1 (u := u) (by rw [k1.h]; exact vu.1)).mono le_rfl ?_
  rintro a2 ⟨c2, k2, e3, e4⟩
  refine ⟨c2, k1.trans k2, ⟨x + 1 + u.ints.length, y + u.flds.length, e3, e4,
    valAt_congr vw (k2.h.trans k1.h) (k2.fh.trans k1.fh), ?_, ?_⟩⟩
  · simp only [MVal.ints, List.length_cons, List.length_append] at b1; omega
  · simp only [MVal.flds, List.length_append] at b2; omega

end RoundOptVSS.Supplement.DevLC
end

section
/-! The tables `CD`, `RH`, `KR`. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

structure PkF (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 14 → i ≠ 15 → a'.v i = a.v i
  s : a'.s = a.s
  h : a'.h = a.h
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh

theorem peekT {HI FHI : ℕ} {a : A 𝔼} (hc : Cst a) {u : MVal 𝔼} (h : PtB HI FHI a u) :
    RunA 𝔽 peek2 a 2 (fun a' => Cst a' ∧ PkF a a' ∧ PtB HI FHI a' u ∧ a'.v 14 = 2 ∧
      a'.v 15 = tagOf u) := by
  unfold peek2
  refine stepA (k := 1) (a' := a.setv 14 2) rfl (e_vconst a 14 2) ?_
  have c1 : Cst (a.setv 14 2) := hc.setv (by omega) _
  have P1 : Pt (a.setv 14 2) u := h.pt.keep_vars (sv (by omega)) (sv (by omega)) rfl rfl
  refine (peek_run c1 P1).mono le_rfl ?_
  rintro a2 ⟨c2, k2, _, e15, e14, vv⟩
  have v : ∀ i, i ≠ 14 → i ≠ 15 → a2.v i = a.v i := fun i p q => (vv i q).trans (sv p)
  refine ⟨c2, ⟨v, k2.s, k2.h, k2.j, k2.fs, k2.fh⟩,
    h.move (v 3 (by omega) (by omega)) (v 4 (by omega) (by omega)) k2.h k2.fh, ?_, e15⟩
  rw [e14]; simp

/-! ## A vector of the right length -/

/-- A list of field elements as a vector of length `m`. -/
def vecL (m : ℕ) (o : Option (List 𝔼)) : Option (Fin m → 𝔼) :=
  o.bind fun l => if l.length = m then some (fun r => l.getD r 0) else none

def checkVec (bf bp : ℕ) : Blk :=
  mov 36 4 ;; count ;;
    Blk.ifLt 22 108 Blk.skip (Blk.ifLt 108 22 Blk.skip (aset bf 45 1 ;; aset bp 45 36))

structure CvF (x y : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ i = 37 ∨ i = 38 ∨ 39 ≤ i → i ≠ 57 → a'.v i = a.v i
  h : ∀ z, z ≠ x → z ≠ y → a'.h z = a.h z
  s : a'.s = a.s
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh

theorem checkVec_run {HI FHI W : ℕ} {a : A 𝔼} (hc : Cst a) {l : List 𝔼}
    (P : PtB HI FHI a (flV l)) (hl : lz (flV l) ≤ W) {bf bp xf xp j m : ℕ}
    (hw : 20 ≤ W) (hbf : a.v bf = hA xf) (hbp : a.v bp = hA xp) (hbf' : 100 ≤ bf)
    (hbp' : 100 ≤ bp) (h45 : a.v 45 = (j : ℕ)) (h108 : a.v 108 = (m : ℤ))
    (hf0 : a.h (xf + j) = 0) (hne : xf + j ≠ xp + j) :
    RunA 𝔽 (checkVec bf bp) a (W * (16 * W + 10) + 20) (fun a' => Cst a' ∧
      CvF (xf + j) (xp + j) a a' ∧ PVec FHI a' (xf + j) (xp + j) (vecL m (some l))) := by
  obtain ⟨x, y, p3, p4, va, b1, b2⟩ := P.ex
  have hfl : (flV l).flds = l := flV_flds l
  rw [hfl] at b2
  have hlW : l.length ≤ W := by
    have h1 := length_le_lz (l.map MVal.fld)
    rw [List.length_map] at h1
    exact h1.trans hl
  unfold checkVec
  refine seqA' (k1 := 1) (k2 := W * (16 * W + 10) + 19) (mov_run hc 36 4) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 36 (a.v 4) with ha1
  have c1 : Cst a1 := hc.setv (by omega) _
  have P1 : Pt a1 (MVal.ofList (l.map MVal.fld)) :=
    P.pt.keep_vars (sv (by omega)) (sv (by omega)) rfl rfl
  have hcount : (l.map (MVal.fld (𝔼 := 𝔼))).length
      * (16 * lz (MVal.ofList (l.map (MVal.fld (𝔼 := 𝔼)))) + 10) + 5
      ≤ W * (16 * W + 10) + 5 := by
    rw [List.length_map]
    have h2 : lz (MVal.ofList (l.map (MVal.fld (𝔼 := 𝔼)))) ≤ W := hl
    have := Nat.mul_le_mul hlW (show 16 * lz (MVal.ofList (l.map (MVal.fld (𝔼 := 𝔼)))) + 10
      ≤ 16 * W + 10 by omega)
    omega
  refine seqA' (k1 := W * (16 * W + 10) + 5) (k2 := 14)
    ((count_run c1 P1).mono hcount fun _ h => h) ?_ (by omega)
  rintro a2 ⟨c2, k2, _, e22⟩
  rw [List.length_map] at e22
  have v2 : ∀ i, 23 ≤ i → i ≠ 36 → a2.v i = a.v i := fun i h q =>
    (k2.v i (Or.inr h)).trans (sv q)
  have e108 : a2.v 108 = (m : ℤ) := (v2 108 (by omega) (by omega)).trans h108
  have e36 : a2.v 36 = hA y := by
    rw [k2.v 36 (Or.inr (by omega))]
    simp [ha1, p4]
  have e45 : a2.v 45 = (j : ℕ) := (v2 45 (by omega) (by omega)).trans h45
  have h2h : a2.h = a.h := k2.h
  have v2' : ∀ i, i < 3 ∨ i = 37 ∨ i = 38 ∨ 39 ≤ i → a2.v i = a.v i := by
    intro i hi
    rcases hi with h | h | h | h
    · exact (k2.v i (Or.inl h)).trans (sv (by omega))
    · exact v2 i (by omega) (by omega)
    · exact v2 i (by omega) (by omega)
    · exact v2 i (by omega) (by omega)
  have bad : l.length ≠ m → Cst a2 ∧ CvF (xf + j) (xp + j) a a2 ∧
      PVec FHI a2 (xf + j) (xp + j) (vecL m (some l)) := by
    intro hne'
    refine ⟨c2, ⟨fun i hi _ => v2' i hi, fun _ _ _ => by rw [h2h], k2.s, k2.j, k2.fs, k2.fh⟩,
      Or.inl ⟨by simp [vecL, hne'], by rw [h2h]; exact hf0⟩⟩
  refine (ifA (k := 12) (fun h => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  · rw [e22, e108] at h
    have hb := bad (by omega)
    exact skipA hb
  rw [e22, e108] at h
  refine (ifA (k := 10) (fun h' => ?_) (fun h' => ?_)).mono (by omega) fun _ h => h
  · rw [e108, e22] at h'
    have hb := bad (by omega)
    exact skipA ⟨hb.1, hb⟩
  rw [e108, e22] at h'
  have hlm : l.length = m := by omega
  refine seqA' (k1 := 4) (k2 := 4)
    (aset_run (𝔽 := 𝔽) c2 (base := bf) (j := 45) (src := 1) (x := xf) (k := j) (by omega)
      (by omega) ((v2 bf (by omega) (by omega)).trans hbf) e45) ?_ (by omega)
  rintro a3 rfl
  set a3 : A 𝔼 := { a2.setv 57 (hA (xf + j)) with
    h := Function.update a2.h (xf + j) (a2.v 1) } with ha3
  have v3 : ∀ i, i ≠ 57 → a3.v i = a2.v i := fun i h => Function.update_of_ne h _ _
  have c3 : Cst a3 := ⟨(v3 0 (by omega)).trans c2.z, (v3 1 (by omega)).trans c2.o,
    (v3 2 (by omega)).trans c2.f⟩
  refine (aset_run (𝔽 := 𝔽) c3 (base := bp) (j := 45) (src := 36) (x := xp) (k := j) (by omega)
    (by omega) ((v3 bp (by omega)).trans ((v2 bp (by omega) (by omega)).trans hbp))
    ((v3 45 (by omega)).trans e45)).mono le_rfl ?_
  rintro a4 rfl
  set a4 : A 𝔼 := { a3.setv 57 (hA (xp + j)) with
    h := Function.update a3.h (xp + j) (a3.v 36) } with ha4
  have v4 : ∀ i, i ≠ 57 → a4.v i = a2.v i := fun i h => by
    rw [show a4.v i = a3.v i from Function.update_of_ne h _ _, v3 i h]
  have c4 : Cst a4 := ⟨(v4 0 (by omega)).trans c2.z, (v4 1 (by omega)).trans c2.o,
    (v4 2 (by omega)).trans c2.f⟩
  have h4 : a4.h = Function.update (Function.update a.h (xf + j) 1) (xp + j) (hA y) := by
    show Function.update (Function.update a2.h _ (a2.v 1)) _ (a3.v 36) = _
    rw [c2.o, v3 36 (by omega), e36, h2h]
  refine ⟨c4, c4, c4, ⟨fun i hi p => (v4 i p).trans (v2' i hi), fun z p q => ?_, k2.s, k2.j,
    k2.fs, k2.fh⟩, Or.inr ⟨fun r => l.getD r 0, y, by simp [vecL, hlm], ?_, ?_,
    by omega, fun r => ?_⟩⟩
  · rw [h4, Function.update_of_ne q, Function.update_of_ne p]
  · rw [h4, Function.update_of_ne hne, Function.update_self]
  · rw [h4, Function.update_self]
  · have hr : (r : ℕ) < l.length := by have := r.isLt; omega
    have h5 : a4.fh = a.fh := k2.fh
    show a4.fh (y + r) = l.getD r 0
    rw [h5, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    have h6 := va.2
    rw [hfl] at h6
    exact h6 r hr

end RoundOptVSS.Supplement.DevLC
end

section
/-! The loops that fill `CD`, `RH` and `KR`. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem GPb.above {HI FHI : ℕ} {a a' : A 𝔼} {g : ℕ} {u : MVal 𝔼} (G : GPb HI FHI a g u)
    (p : a'.v g = a.v g) (q : a'.v (g + 1) = a.v (g + 1)) (hh : ∀ x < HI, a'.h x = a.h x)
    (hf : a'.fh = a.fh) : GPb HI FHI a' g u := by
  obtain ⟨x, y, r, s, ⟨v1, v2⟩, b1, b2⟩ := G.ex
  refine ⟨x, y, p.trans r, q.trans s, ⟨fun t ht => ?_, by rw [hf]; exact v2⟩, b1, b2⟩
  rw [hh _ (by omega)]; exact v1 t ht

def tabStep (nav : Blk) (bf bp : ℕ) : Blk :=
  load 37 ;; peek2 ;;
    Blk.ifLt 14 15
      (car ;; peek2 ;; Blk.ifLt 14 15 (nav ;; checkVec bf bp) Blk.skip ;; load 37 ;; cdr ;;
        save 37)
      Blk.skip

def tabLoop (g : ℕ) (nav : Blk) (bf bp : ℕ) : Blk :=
  load g ;; save 37 ;; forUp 45 107 (tabStep nav bf bp)

/-- What filling one table changes. -/
structure TbF (xf xp n : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ (39 ≤ i ∧ i ≠ 45 ∧ i ≠ 57) → a'.v i = a.v i
  h : ∀ z, ¬ (xf ≤ z ∧ z < xf + n) → ¬ (xp ≤ z ∧ z < xp + n) → a'.h z = a.h z
  s : a'.s = a.s
  j : a'.j = a.j
  fs : a'.fs = a.fs
  fh : a'.fh = a.fh

section Tab

variable {HI FHI W m n : ℕ} {β : Type} {val : β → MVal 𝔼} {fl : β → List 𝔼}

theorem tabLoop_run {a : A 𝔼} (hc : Cst a) (L : List (Option β)) {g bf bp xf xp kn : ℕ}
    {nav : Blk} (hw : 20 ≤ W) (hn : n ≤ W) (hg : 100 ≤ g)
    (G : GPb HI FHI a g (MVal.ofList (L.map fun o => optV (o.map val))))
    (hL : lz (MVal.ofList (L.map fun o => optV (o.map val))) ≤ W)
    (hfl : ∀ b, some b ∈ L → lz (flV (fl b)) ≤ W)
    (hnav : ∀ b, some b ∈ L → ∀ q : A 𝔼, Cst q → PtB HI FHI q (.cons (.int 1) (val b)) →
      RunA 𝔽 nav q kn (fun q' => Cst q' ∧ Keep 8 q q' ∧ PtB HI FHI q' (flV (fl b))))
    (hbf : a.v bf = hA xf) (hbp : a.v bp = hA xp) (hbf' : 100 ≤ bf) (hbp' : 100 ≤ bp)
    (n107 : a.v 107 = (n : ℤ)) (m108 : a.v 108 = (m : ℤ)) (hHI : HI ≤ xf) (hsep : xf + n ≤ xp)
    (h0 : ∀ k < n, a.h (xf + k) = 0) :
    RunA 𝔽 (tabLoop g nav bf bp) a (W * (W * (16 * W + 10) + 16 * W + kn + 60) + 10)
      (fun a' => Cst a' ∧ TbF xf xp n a a' ∧
        ∀ k < n, PVec FHI a' (xf + k) (xp + k) (vecL m ((L.getD k none).map fl))) := by
  unfold tabLoop
  set f : Option β → MVal 𝔼 := fun o => optV (o.map val) with hf
  set K := W * (16 * W + 10) + 16 * W + kn + 57 with hK
  have eK : W * (W * (16 * W + 10) + 16 * W + kn + 60)
      = W * (K + 3) := by rw [hK]
  refine seqA' (k1 := 2) (k2 := W * (K + 3) + 8) (loadB hc (by omega) G) ?_ (by omega)
  rintro a1 ⟨c1, k1, P1⟩
  refine seqA' (k1 := 2) (k2 := W * (K + 3) + 6) (saveB c1 (by omega) P1) ?_ (by omega)
  rintro a2 ⟨c2, _, G2, s2⟩
  have v2 : ∀ i, i < 3 ∨ 39 ≤ i → a2.v i = a.v i := fun i hi => by
    rw [s2.v i (by omega) (by omega), k1.v i (by omega)]
  have h2 : a2.h = a.h := s2.h.trans k1.h
  have fh2 : a2.fh = a.fh := s2.fh.trans k1.fh
  have s_2 : a2.s = a.s := s2.s.trans k1.s
  have j_2 : a2.j = a.j := s2.j.trans k1.j
  have fs_2 : a2.fs = a.fs := s2.fs.trans k1.fs
  set J : ℕ → A 𝔼 → Prop := fun t q => Cst q ∧
    GPb HI FHI q 37 (MVal.ofList ((L.map f).drop t)) ∧ q.v 45 = (t : ℤ) ∧ TbF xf xp n a q ∧
    (∀ k < n, k < t → PVec FHI q (xf + k) (xp + k) (vecL m ((L.getD k none).map fl))) ∧
    (∀ k < n, t ≤ k → q.h (xf + k) = 0) with hJ
  refine forUp_run (k := K) n J (by omega) ?_ ?_ ?_ ?_ (K := W * (K + 3) + 6)
    (by have := Nat.mul_le_mul_right (K + 3) hn; omega)
  · refine ⟨c2.setv (by omega) _, ?_, by simp, ⟨fun i hi => ?_, fun z _ _ => by rw [← h2], s_2,
      j_2, fs_2, fh2⟩, fun k _ hk => by omega, fun k hk _ => ?_⟩
    · rw [List.drop_zero]
      exact G2.move (sv (by omega)) (sv (by omega)) rfl rfl
    · rw [sv (by omega)]; exact v2 i (by omega)
    · show a2.h _ = 0
      rw [h2]; exact h0 k hk
  · rintro t _ q ⟨cq, _, h45, tf, _, _⟩
    exact ⟨cq, h45, (tf.v 107 (by omega)).trans n107⟩
  rotate_left
  · rintro q ⟨cq, _, _, tf, hdone, _⟩
    exact ⟨cq, tf, fun k hk => hdone k hk hk⟩
  intro t ht q ⟨cq, G37, h45, tf, hdone, hzero⟩
  -- one step
  have finish : ∀ q' : A 𝔼, Cst q' → GPb HI FHI q' 37 (MVal.ofList ((L.map f).drop (t + 1))) →
      q'.v 45 = (t : ℤ) → (∀ i, i < 3 ∨ (39 ≤ i ∧ i ≠ 45 ∧ i ≠ 57) → q'.v i = q.v i) →
      (∀ z, z ≠ xf + t → z ≠ xp + t → q'.h z = q.h z) → q'.s = q.s → q'.j = q.j →
      q'.fs = q.fs → q'.fh = q.fh →
      PVec FHI q' (xf + t) (xp + t) (vecL m ((L.getD t none).map fl)) →
      Cst q' ∧ q'.v 45 = (t : ℤ) ∧ J (t + 1) (q'.setv 45 ((t : ℤ) + 1)) := by
    intro q' c' G' h45' vv hh es ej efs efh pv
    have keepP : ∀ k < n, k < t →
        PVec FHI q' (xf + k) (xp + k) (vecL m ((L.getD k none).map fl)) := by
      intro k hk hkt
      have e1 : q'.h (xf + k) = q.h (xf + k) := hh _ (by omega) (by omega)
      have e2 : q'.h (xp + k) = q.h (xp + k) := hh _ (by omega) (by omega)
      rcases hdone k hk hkt with ⟨e, z⟩ | ⟨x, y, e, z, p, b, r⟩
      · exact Or.inl ⟨e, e1.trans z⟩
      · exact Or.inr ⟨x, y, e, e1.trans z, e2.trans p, b, fun i => by rw [efh]; exact r i⟩
    refine ⟨c', h45', c'.setv (by omega) _, G'.move (sv (by omega)) (sv (by omega)) rfl rfl,
      by simp, ⟨fun i hi => ?_, fun z p r => ?_, es.trans tf.s, ej.trans tf.j,
        efs.trans tf.fs, efh.trans tf.fh⟩, fun k hk hkt => ?_, fun k hk hkt => ?_⟩
    · rw [sv (by omega), vv i hi]; exact tf.v i hi
    · show q'.h z = a.h z
      rw [hh z (by omega) (by omega)]; exact tf.h z p r
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hkt with h | h
      · exact keepP k hk h
      · subst h; exact pv
    · show q'.h _ = 0
      rw [hh _ (by omega) (by omega)]; exact hzero k hk (by omega)
  unfold tabStep
  refine seqA' (k1 := 2) (k2 := K - 2) (loadB cq (by omega) G37) ?_ (by omega)
  rintro q1 ⟨d1, kq1, P1'⟩
  refine seqA' (k1 := 2) (k2 := K - 4) (peekT d1 P1') ?_ (by omega)
  rintro q2 ⟨d2, pk2, P2, e14, e15⟩
  have vq2 : ∀ i, i < 3 ∨ (37 ≤ i) → q2.v i = q.v i := fun i hi => by
    rw [pk2.v i (by omega) (by omega), kq1.v i (by omega)]
  have h_2 : q2.h = q.h := pk2.h.trans kq1.h
  have fh_2 : q2.fh = q.fh := pk2.fh.trans kq1.fh
  have s2' : q2.s = q.s := pk2.s.trans kq1.s
  have j2' : q2.j = q.j := pk2.j.trans kq1.j
  have fs2' : q2.fs = q.fs := pk2.fs.trans kq1.fs
  have cell0 : q.h (xf + t) = 0 := hzero t ht le_rfl
  by_cases hlen : t < L.length
  swap
  · have edrop : (L.map f).drop t = [] := List.drop_eq_nil_of_le (by simp; omega)
    have edrop' : (L.map f).drop (t + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [edrop] at e15 G37
    refine (ifA (k := K - 6) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [e14, e15] at h
      simp [MVal.ofList, tagOf] at h
    refine skipA ⟨d2, finish q2 d2 ?_ ((vq2 45 (by omega)).trans h45)
      (fun i hi => vq2 i (by omega)) (fun z _ _ => by rw [h_2]) s2' j2' fs2' fh_2 ?_⟩
    · rw [edrop']
      exact G37.move (vq2 37 (by omega)) (vq2 38 (by omega)) h_2 fh_2
    · have : L.getD t none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this]
      exact Or.inl ⟨rfl, by rw [h_2]; exact cell0⟩
  have hlen' : t < (L.map f).length := by simpa using hlen
  have edrop : (L.map f).drop t = f L[t] :: (L.map f).drop (t + 1) := by
    rw [List.drop_eq_getElem_cons hlen']
    simp
  have getD : L.getD t none = L[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
  have hmem : lz (f L[t]) ≤ W :=
    (lz_mem _ _ (List.mem_map_of_mem (List.getElem_mem hlen))).trans hL
  rw [edrop] at e15 G37 P1' P2
  simp only [MVal.ofList] at e15 G37 P2
  refine (ifA (k := K - 6) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [e14, e15] at h
    simp [tagOf] at h
  refine seqA' (k1 := 1) (k2 := K - 7) (carB d2 P2) ?_ (by omega)
  rintro q3 ⟨d3, k3, P3⟩
  refine seqA' (k1 := 2) (k2 := K - 9) (peekT d3 P3) ?_ (by omega)
  rintro q4 ⟨d4, pk4, P4, f14, f15⟩
  have vq4 : ∀ i, i < 3 ∨ (37 ≤ i) → q4.v i = q.v i := fun i hi => by
    rw [pk4.v i (by omega) (by omega), k3.v i (by omega), vq2 i hi]
  have h_4 : q4.h = q.h := (pk4.h.trans k3.h).trans h_2
  have fh_4 : q4.fh = q.fh := (pk4.fh.trans k3.fh).trans fh_2
  have s4' : q4.s = q.s := (pk4.s.trans k3.s).trans s2'
  have j4' : q4.j = q.j := (pk4.j.trans k3.j).trans j2'
  have fs4' : q4.fs = q.fs := (pk4.fs.trans k3.fs).trans fs2'
  -- advancing the list
  have advance : ∀ r : A 𝔼, Cst r → (∀ i, i < 3 ∨ i = 37 ∨ i = 38 ∨ 39 ≤ i → i ≠ 57 →
        r.v i = q.v i) → (∀ z, z ≠ xf + t → z ≠ xp + t → r.h z = q.h z) → r.s = q.s →
      r.j = q.j → r.fs = q.fs → r.fh = q.fh →
      PVec FHI r (xf + t) (xp + t) (vecL m ((L.getD t none).map fl)) →
      RunA 𝔽 (load 37 ;; cdr ;; save 37) r (16 * W + 10) (fun q' => Cst q' ∧
        q'.v 45 = (t : ℤ) ∧ J (t + 1) (q'.setv 45 ((t : ℤ) + 1))) := by
    intro r cr rv rh rs rj rfs rfh pv
    have G37r : GPb HI FHI r 37 (MVal.cons (f L[t]) (MVal.ofList ((L.map f).drop (t + 1)))) :=
      G37.above (rv 37 (by omega) (by omega)) (rv 38 (by omega) (by omega))
        (fun z hz => rh z (by omega) (by omega)) rfh
    refine seqA' (k1 := 2) (k2 := 16 * W + 8) (loadB cr (by omega) G37r) ?_ (by omega)
    rintro r1 ⟨e1, kr1, R1⟩
    refine seqA' (k1 := 16 * lz (f L[t]) + 4) (k2 := 2) (cdrB e1 R1) ?_ (by omega)
    rintro r2 ⟨e2, kr2, R2⟩
    refine (saveB e2 (by omega) R2).mono le_rfl ?_
    rintro r3 ⟨e3, _, G3, s3⟩
    have v3 : ∀ i, i < 3 ∨ 39 ≤ i → r3.v i = r.v i := fun i hi => by
      rw [s3.v i (by omega) (by omega), kr2.v i (by omega), kr1.v i (by omega)]
    have h3 : r3.h = r.h := (s3.h.trans kr2.h).trans kr1.h
    have fh3 : r3.fh = r.fh := (s3.fh.trans kr2.fh).trans kr1.fh
    refine finish r3 e3 G3 ?_ (fun i hi => ?_) (fun z p w => by rw [h3]; exact rh z p w)
      ((s3.s.trans kr2.s).trans (kr1.s.trans rs)) ((s3.j.trans kr2.j).trans (kr1.j.trans rj))
      ((s3.fs.trans kr2.fs).trans (kr1.fs.trans rfs)) (fh3.trans rfh) ?_
    · rw [v3 45 (by omega), rv 45 (by omega) (by omega)]; exact h45
    · rw [v3 i (by omega), rv i (by omega) (by omega)]
    · rcases pv with ⟨e, z⟩ | ⟨x, y, e, z, p, b, w⟩
      · exact Or.inl ⟨e, by rw [h3]; exact z⟩
      · exact Or.inr ⟨x, y, e, by rw [h3]; exact z, by rw [h3]; exact p, b,
          fun i => by rw [fh3]; exact w i⟩
  refine seqA' (k1 := W * (16 * W + 10) + kn + 22) (k2 := 16 * W + 10)
    (Q1 := fun r => Cst r ∧ (∀ i, i < 3 ∨ i = 37 ∨ i = 38 ∨ 39 ≤ i → i ≠ 57 →
        r.v i = q.v i) ∧ (∀ z, z ≠ xf + t → z ≠ xp + t → r.h z = q.h z) ∧ r.s = q.s ∧
      r.j = q.j ∧ r.fs = q.fs ∧ r.fh = q.fh ∧
      PVec FHI r (xf + t) (xp + t) (vecL m ((L.getD t none).map fl))) ?_
    (fun r ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => advance r a1 a2 a3 a4 a5 a6 a7 a8) (by omega)
  rcases hb : L[t] with _ | b
  · have tag : tagOf (f L[t]) = 0 := by rw [hb]; rfl
    refine (ifA (k := W * (16 * W + 10) + kn + 20) (fun h => ?_) (fun _ => ?_)).mono (by omega)
      fun _ h => h
    · rw [f14, f15, tag] at h; omega
    refine skipA ⟨d4, d4, fun i hi _ => vq4 i (by omega), fun z _ _ => by rw [h_4], s4', j4',
      fs4', fh_4, ?_⟩
    rw [getD, hb]
    exact Or.inl ⟨rfl, by rw [h_4]; exact cell0⟩
  have hbm : some b ∈ L := hb ▸ List.getElem_mem hlen
  have fb : f L[t] = .cons (.int 1) (val b) := by rw [hb]; rfl
  have tag : tagOf (f L[t]) = 3 := by rw [fb]; rfl
  refine (ifA (k := W * (16 * W + 10) + kn + 20) (fun _ => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  swap
  · rw [f14, f15, tag] at h; omega
  rw [fb] at P4
  refine seqA' (k1 := kn) (k2 := W * (16 * W + 10) + 20) (hnav b hbm q4 d4 P4) ?_ (by omega)
  rintro q5 ⟨d5, k5, P5⟩
  have vq5 : ∀ i, i < 3 ∨ (37 ≤ i) → q5.v i = q.v i := fun i hi => by
    rw [k5.v i (by omega), vq4 i hi]
  have h_5 : q5.h = q.h := k5.h.trans h_4
  refine (checkVec_run (𝔽 := 𝔽) (W := W) (m := m) (j := t) (xf := xf) (xp := xp) d5 P5
    (hfl b hbm) hw ((vq5 bf (by omega)).trans ((tf.v bf (by omega)).trans hbf))
    ((vq5 bp (by omega)).trans ((tf.v bp (by omega)).trans hbp)) hbf' hbp'
    ((vq5 45 (by omega)).trans h45) ((vq5 108 (by omega)).trans ((tf.v 108 (by omega)).trans m108))
    (by rw [h_5]; exact cell0) (by omega)).mono le_rfl ?_
  rintro q6 ⟨d6, cv, pv⟩
  refine ⟨d6, fun i hi p => ?_, fun z p r => ?_, cv.s.trans (k5.s.trans s4'),
    cv.j.trans (k5.j.trans j4'), cv.fs.trans (k5.fs.trans fs4'), cv.fh.trans (k5.fh.trans fh_4),
    ?_⟩
  · rw [cv.v i hi p]; exact vq5 i (by omega)
  · rw [cv.h z p r, h_5]
  · rw [getD, hb]; exact pv

end Tab

/-! ## `KR` -/

def krRow : Blk :=
  floadB 1 56 ;; floadB 2 58 ;; floadB 3 104 ;; fmulB 2 3 2 ;; fsubB 1 1 2 ;; fstoreB 60 1 ;;
    vadd 56 56 2 ;; vadd 58 58 2 ;; vadd 60 60 2

structure KrF (d k : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 56 → i ≠ 58 → i ≠ 60 → a'.v i = a.v i
  h : a'.h = a.h
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j
  fh : ∀ y, ¬ (d ≤ y ∧ y < d + k) → a'.fh y = a.fh y

theorem krRow_run (ylam : ℕ) (lam : 𝔼) : ∀ (k : ℕ) (a : A 𝔼) (x y dst : ℕ), Cst a →
    a.v 56 = hA x → a.v 58 = hA y → a.v 60 = hA dst → a.v 62 = hA (dst + k) →
    a.v 104 = hA ylam → a.fh ylam = lam → x + k ≤ dst → y + k ≤ dst → ylam < dst →
    RunA 𝔽 (Blk.whileLt 60 62 krRow) a (k * 11 + 2) (fun a' => Cst a' ∧ KrF dst k a a' ∧
      ∀ i < k, a'.fh (dst + i) = a.fh (x + i) - lam * a.fh (y + i)) := by
  intro k
  induction k with
  | zero =>
    intro a x y dst hc _ _ h60 h62 _ _ _ _ _
    refine whileA_exit ?_ hc ⟨hc, ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
      fun i hi => by omega⟩ (by omega)
    rw [h60, h62]; simp
  | succ k ih =>
    intro a x y dst hc h56 h58 h60 h62 h104 hlam hx hy hl
    have hlt : a.v 60 < a.v 62 := by rw [h60, h62, hA_lt]; omega
    set val := a.fh x - lam * a.fh y with hval
    have hstep : RunA 𝔽 krRow a 9 (fun q => Cst q ∧ q.v 56 = hA (x + 1) ∧
        q.v 58 = hA (y + 1) ∧ q.v 60 = hA (dst + 1) ∧ KrF dst 1 a q ∧ q.fh dst = val) := by
      unfold krRow
      refine stepA (k := 8) (a' := a.setfv 1 (a.fh x)) rfl (e_fhload a 1 56 h56) ?_
      set a1 := a.setfv 1 (a.fh x) with ha1
      refine stepA (k := 7) (a' := a1.setfv 2 (a.fh y)) rfl
        (e_fhload a1 2 58 (k := y) h58) ?_
      set a2 := a1.setfv 2 (a.fh y) with ha2
      refine stepA (k := 6) (a' := a2.setfv 3 lam) rfl
        (by rw [e_fhload a2 3 104 (k := ylam) h104]; show (a2.setfv 3 (a.fh ylam)).enc = _
            rw [hlam]) ?_
      set a3 := a2.setfv 3 lam with ha3
      refine stepA (k := 5) (a' := a3.setfv 2 (lam * a.fh y)) rfl
        (by rw [e_fmul]; simp [ha3, ha2, Function.update_apply]) ?_
      set a4 := a3.setfv 2 (lam * a.fh y) with ha4
      refine stepA (k := 4) (a' := a4.setfv 1 val) rfl
        (by rw [e_fsub]; simp [ha4, ha3, ha2, ha1, Function.update_apply, hval]) ?_
      set a5 := a4.setfv 1 val with ha5
      set a6 : A 𝔼 := { a5 with fh := Function.update a5.fh dst val } with ha6
      refine stepA (k := 3) (a' := a6) rfl
        ((e_fhstore a5 60 1 (k := dst) h60).trans (by simp [ha6, ha5])) ?_
      set a7 := a6.setv 56 (hA (x + 1)) with ha7
      refine stepA (k := 2) (a' := a7) rfl
        (by rw [e_vadd]; simp [ha7, ha6, ha5, ha4, ha3, ha2, ha1, h56, hc.f, hA_succ]) ?_
      set a8 := a7.setv 58 (hA (y + 1)) with ha8
      refine stepA (k := 1) (a' := a8) rfl
        (by rw [e_vadd]
            simp [ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, h58, hc.f,
              hA_succ]) ?_
      set a9 := a8.setv 60 (hA (dst + 1)) with ha9
      refine lastA (a' := a9) rfl
        (by rw [e_vadd]
            simp [ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, h60, hc.f,
              hA_succ]) ?_
      have hv : ∀ i, i ≠ 56 → i ≠ 58 → i ≠ 60 → a9.v i = a.v i := by
        intro i p q r
        simp [ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, p, q, r]
      refine ⟨⟨(hv 0 (by omega) (by omega) (by omega)).trans hc.z,
        (hv 1 (by omega) (by omega) (by omega)).trans hc.o,
        (hv 2 (by omega) (by omega) (by omega)).trans hc.f⟩, ?_, ?_, ?_,
        ⟨hv, rfl, rfl, rfl, rfl, fun w hw => ?_⟩, ?_⟩
      · simp [ha9, ha8, ha7, Function.update_apply]
      · simp [ha9, ha8, Function.update_apply]
      · simp [ha9]
      · show Function.update a.fh dst val w = a.fh w
        rw [Function.update_of_ne (by omega)]
      · show Function.update a.fh dst val dst = val
        rw [Function.update_self]
    refine whileA_step (k1 := 9) (k2 := k * 11 + 2) hlt ?_ (by omega)
    refine hstep.mono le_rfl ?_
    rintro q ⟨cq, q56, q58, q60, qf, qval⟩
    refine ⟨cq, (ih q (x + 1) (y + 1) (dst + 1) cq q56 q58 q60 ?_ ?_ ?_ (by omega) (by omega)
      (by omega)).mono le_rfl ?_⟩
    · rw [qf.v 62 (by omega) (by omega) (by omega), h62]; congr 1; omega
    · exact (qf.v 104 (by omega) (by omega) (by omega)).trans h104
    · rw [qf.fh ylam (by omega)]; exact hlam
    rintro q' ⟨cq', qf', hvals⟩
    refine ⟨cq', ⟨fun i p r s => (qf'.v i p r s).trans (qf.v i p r s), qf'.h.trans qf.h,
      qf'.s.trans qf.s, qf'.fs.trans qf.fs, qf'.j.trans qf.j, fun w hw => ?_⟩, fun i hi => ?_⟩
    · rw [qf'.fh w (by omega), qf.fh w (by omega)]
    · cases i with
      | zero =>
        rw [Nat.add_zero, qf'.fh dst (by omega), qval]
        rfl
      | succ i =>
        rw [show dst + (i + 1) = dst + 1 + i by omega, hvals i (by omega), qf.fh _ (by omega),
          qf.fh _ (by omega), show x + 1 + i = x + (i + 1) by omega,
          show y + 1 + i = y + (i + 1) by omega]

end RoundOptVSS.Supplement.DevLC
end

section
/-! Setup: from the relocated input to the state Protocol 9 starts in. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

def parseBlk : Blk :=
  vconst 3 (hA 8) ;; vconst 4 (hA 8) ;; save 30 ;; skip ;; mov 138 3 ;; mov 139 4 ;;
  load 30 ;; car ;; save 32 ;; car ;; save 100 ;; load 32 ;; cdr ;; save 32 ;; car ;; save 102 ;;
  load 32 ;; cdr ;; save 32 ;; car ;; mov 104 4 ;; load 32 ;; cdr ;; car ;; vadd 3 3 2 ;;
  vload 105 3 ;;
  load 30 ;; cdr ;; save 32 ;; car ;; vadd 3 3 2 ;; vload 106 3 ;; load 32 ;; cdr ;; car ;;
  cdr ;; cdr ;; save 32 ;; car ;; save 110 ;; load 32 ;; cdr ;; save 32 ;; car ;; save 112 ;;
  load 32 ;; cdr ;; car ;; save 114

def setupHI (D : Data 𝔼) : ℕ := 8 + D.inpV.ints.length
def setupFHI (D : Data 𝔼) : ℕ := 8 + D.inpV.flds.length

/-- The state after the input was moved to the heap. -/
structure Init (D : Data 𝔼) (a : A 𝔼) : Prop where
  c : Cst a
  val : ValAt a 8 8 D.inpV
  zero : ∀ x, setupHI D ≤ x → a.h x = 0
  z : Zs a

structure Same4 (a a' : A 𝔼) : Prop where
  h : a'.h = a.h
  fh : a'.fh = a.fh
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

theorem Same4.trans {a b c : A 𝔼} (x : Same4 a b) (y : Same4 b c) : Same4 a c :=
  ⟨y.h.trans x.h, y.fh.trans x.fh, y.s.trans x.s, y.fs.trans x.fs, y.j.trans x.j⟩

theorem Keep.same4 {L : ℕ} {a a' : A 𝔼} (k : Keep L a a') : Same4 a a' :=
  ⟨k.h, k.fh, k.s, k.fs, k.j⟩

theorem SaveF.same4 {g : ℕ} {a a' : A 𝔼} (k : SaveF g a a') : Same4 a a' :=
  ⟨k.h, k.fh, k.s, k.fs, k.j⟩

structure Parsed (D : Data 𝔼) (a : A 𝔼) : Prop where
  par : GPb (setupHI D) (setupFHI D) a 100 D.parP
  mks : GPb (setupHI D) (setupFHI D) a 102 (MVal.ofList D.mpar)
  lam : ∃ y < setupFHI D, a.v 104 = hA y ∧ a.fh y = D.lam
  ell : a.v 105 = (D.ℓ : ℤ)
  i : a.v 106 = (D.i : ℤ)
  inst : GPb (setupHI D) (setupFHI D) a 110 (MVal.ofList D.inst)
  dep : GPb (setupHI D) (setupFHI D) a 112 (MVal.ofList D.depL)
  rec_ : GPb (setupHI D) (setupFHI D) a 114 (MVal.ofList D.recL)
  hi : a.v 138 = hA (setupHI D)
  fhi : a.v 139 = hA (setupFHI D)

theorem parse_run {D : Data 𝔼} {a : A 𝔼} (I : Init D a) {W : ℕ} (hW : lz D.inpV ≤ W) :
    RunA 𝔽 parseBlk a (400 * W + 200) (fun a' => Cst a' ∧ Parsed D a' ∧ Same4 a a') := by
  set HI := setupHI D with hHI
  set FHI := setupFHI D with hFHI
  have hc := I.c
  -- the pieces of the input
  set stL := MVal.ofList [MVal.ofList D.inst, MVal.ofList D.depL, MVal.ofList D.recL] with hstL
  set parV := D.parV with hparV
  set stV := D.stV with hstV
  have einp : D.inpV = .cons parV (.cons (.int D.i) (.cons stV .nil)) := rfl
  have epar : parV = .cons D.parP (.cons (MVal.ofList D.mpar) (.cons (.fld D.lam)
      (.cons (.int D.ℓ) .nil))) := rfl
  have est : stV = .cons D.inV (.cons D.Rv (.cons (MVal.ofList D.inst)
      (.cons (MVal.ofList D.depL) (.cons (MVal.ofList D.recL) .nil)))) := rfl
  have bnd : lz parV + lz stV ≤ W := by
    rw [einp] at hW
    simp only [lz_cons] at hW
    omega
  have bpar : lz D.parP + lz (MVal.ofList D.mpar) + 4 ≤ lz parV := by
    rw [epar]
    simp only [lz_cons]
    have : lz (MVal.fld D.lam : MVal 𝔼) = 1 := rfl
    have : lz (MVal.int D.ℓ : MVal 𝔼) = 2 := rfl
    have : lz (MVal.nil : MVal 𝔼) = 1 := rfl
    omega
  have bst : lz D.inV + lz D.Rv + lz (MVal.ofList D.inst) + lz (MVal.ofList D.depL) ≤ lz stV := by
    rw [est]
    simp only [lz_cons]
    omega
  have hi2 : lz (MVal.int D.i : MVal 𝔼) = 2 := rfl
  have hl1 : lz (MVal.fld D.lam : MVal 𝔼) = 1 := rfl
  unfold parseBlk
  -- root pointer
  refine stepA (k := 400 * W + 199) (a' := a.setv 3 (hA 8)) rfl (e_vconst a 3 _) ?_
    |>.mono (by omega) fun _ h => h
  set a1 := a.setv 3 (hA 8) with ha1
  refine stepA (k := 400 * W + 198) (a' := a1.setv 4 (hA 8)) rfl (e_vconst a1 4 _) ?_
    |>.mono (by omega) fun _ h => h
  set a2 := a1.setv 4 (hA 8) with ha2
  have c2 : Cst a2 := (hc.setv (by omega) _).setv (by omega) _
  have p3 : a2.v 3 = hA 8 := by simp [ha2, ha1, Function.update_apply]
  have p4 : a2.v 4 = hA 8 := by simp [ha2]
  have P2 : PtB HI FHI a2 D.inpV :=
    ⟨8, 8, p3, p4, I.val, by rw [hHI]; rfl, by rw [hFHI]; rfl⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 195) (saveB c2 (by omega) P2) ?_ (by omega)
  rintro a3 ⟨c3, _, G30, s3⟩
  have p3' : a3.v 3 = hA 8 := (s3.v 3 (by omega) (by omega)).trans p3
  have p4' : a3.v 4 = hA 8 := (s3.v 4 (by omega) (by omega)).trans p4
  refine seqA' (k1 := 16 * lz D.inpV + 3) (k2 := 400 * W + 192 - 16 * W)
    (skip_run c3 p3' p4' (u := D.inpV) (by rw [s3.h]; exact I.val.1)) ?_ (by omega)
  rintro a4 ⟨c4, k4, e3, e4⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 191 - 16 * W) (mov_run c4 138 3) ?_ (by omega)
  rintro a5 rfl
  set a5 := a4.setv 138 (a4.v 3) with ha5
  have c5 : Cst a5 := c4.setv (by omega) _
  refine seqA' (k1 := 1) (k2 := 400 * W + 190 - 16 * W) (mov_run c5 139 4) ?_ (by omega)
  rintro a6 rfl
  set a6 := a5.setv 139 (a5.v 4) with ha6
  have c6 : Cst a6 := c5.setv (by omega) _
  have S6 : Same4 a a6 := Same4.trans (b := a2) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (Same4.trans (b := a3) s3.same4 (Same4.trans (b := a4) k4.same4 ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have e138 : a6.v 138 = hA HI := by
    have : a6.v 138 = a4.v 3 := by simp [ha6, ha5, Function.update_apply]
    rw [this, e3]; rfl
  have e139 : a6.v 139 = hA FHI := by
    have : a6.v 139 = a4.v 4 := by simp [ha6, ha5, Function.update_apply]
    rw [this, e4]; rfl
  have G30' : GPb HI FHI a6 30 D.inpV := by
    refine G30.move ?_ ?_ (k4.h) (k4.fh)
    · rw [sv (by omega), sv (by omega), k4.v 30 (by omega)]
    · rw [sv (by omega), sv (by omega), k4.v 31 (by omega)]
  -- parameters
  rw [einp] at G30'
  refine seqA' (k1 := 2) (k2 := 400 * W + 188 - 16 * W) (loadB c6 (by omega) G30') ?_ (by omega)
  rintro b1 ⟨d1, kb1, Q1⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 187 - 16 * W) (carB d1 Q1) ?_ (by omega)
  rintro b2 ⟨d2, kb2, Q2⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 185 - 16 * W) (saveB d2 (by omega) Q2) ?_ (by omega)
  rintro b3 ⟨d3, Q3, G32, sb3⟩
  rw [epar] at Q3 G32
  refine seqA' (k1 := 1) (k2 := 400 * W + 184 - 16 * W) (carB d3 Q3) ?_ (by omega)
  rintro b4 ⟨d4, kb4, Q4⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 182 - 16 * W) (saveB d4 (by omega) Q4) ?_ (by omega)
  rintro b5 ⟨d5, _, G100, sb5⟩
  have G32' : GPb HI FHI b5 32 (.cons D.parP (.cons (MVal.ofList D.mpar) (.cons (.fld D.lam)
      (.cons (.int D.ℓ) .nil)))) := by
    refine G32.move ?_ ?_ (sb5.h.trans kb4.h) (sb5.fh.trans kb4.fh)
    · rw [sb5.v 32 (by omega) (by omega), kb4.v 32 (by omega)]
    · rw [sb5.v 33 (by omega) (by omega), kb4.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 180 - 16 * W) (loadB d5 (by omega) G32') ?_ (by omega)
  rintro b6 ⟨d6, kb6, Q6⟩
  refine seqA' (k1 := 16 * lz D.parP + 4) (k2 := 400 * W + 176 - 32 * W) (cdrB d6 Q6) ?_
    (by omega)
  rintro b7 ⟨d7, kb7, Q7⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 174 - 32 * W) (saveB d7 (by omega) Q7) ?_ (by omega)
  rintro b8 ⟨d8, Q8, G32b, sb8⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 173 - 32 * W) (carB d8 Q8) ?_ (by omega)
  rintro b9 ⟨d9, kb9, Q9⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 171 - 32 * W) (saveB d9 (by omega) Q9) ?_ (by omega)
  rintro b10 ⟨d10, _, G102, sb10⟩
  have G32c : GPb HI FHI b10 32 (.cons (MVal.ofList D.mpar) (.cons (.fld D.lam)
      (.cons (.int D.ℓ) .nil))) := by
    refine G32b.move ?_ ?_ (sb10.h.trans kb9.h) (sb10.fh.trans kb9.fh)
    · rw [sb10.v 32 (by omega) (by omega), kb9.v 32 (by omega)]
    · rw [sb10.v 33 (by omega) (by omega), kb9.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 169 - 32 * W) (loadB d10 (by omega) G32c) ?_ (by omega)
  rintro b11 ⟨d11, kb11, Q11⟩
  refine seqA' (k1 := 16 * lz (MVal.ofList D.mpar) + 4) (k2 := 400 * W + 165 - 48 * W)
    (cdrB d11 Q11) ?_ (by omega)
  rintro b12 ⟨d12, kb12, Q12⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 163 - 48 * W) (saveB d12 (by omega) Q12) ?_ (by omega)
  rintro b13 ⟨d13, Q13, G32d, sb13⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 162 - 48 * W) (carB d13 Q13) ?_ (by omega)
  rintro b14 ⟨d14, kb14, Q14⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 161 - 48 * W) (mov_run d14 104 4) ?_ (by omega)
  rintro b15 rfl
  set b15 := b14.setv 104 (b14.v 4) with hb15
  have d15 : Cst b15 := d14.setv (by omega) _
  have hlam : ∃ y < FHI, b15.v 104 = hA y ∧ b15.fh y = D.lam := by
    obtain ⟨x, y, _, q, va, _, b2⟩ := Q14.ex
    refine ⟨y, ?_, by simp [hb15, q], (valAt_fld.1 va).2⟩
    simp only [MVal.flds, List.length_singleton] at b2
    omega
  have G32e : GPb HI FHI b15 32 (.cons (.fld D.lam) (.cons (.int D.ℓ) .nil)) := by
    refine G32d.move ?_ ?_ kb14.h kb14.fh
    · rw [sv (by omega), kb14.v 32 (by omega)]
    · rw [sv (by omega), kb14.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 159 - 48 * W) (loadB d15 (by omega) G32e) ?_ (by omega)
  rintro b16 ⟨d16, kb16, Q16⟩
  refine seqA' (k1 := 20) (k2 := 400 * W + 139 - 48 * W)
    ((cdrB d16 Q16).mono (by rw [hl1]) fun _ h => h) ?_ (by omega)
  rintro b17 ⟨d17, kb17, Q17⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 138 - 48 * W) (carB d17 Q17) ?_ (by omega)
  rintro b18 ⟨d18, kb18, Q18⟩
  obtain ⟨xl, yl, q3, _, val, _, _⟩ := Q18.ex
  refine stepA (k := 400 * W + 137 - 48 * W) (a' := b18.setv 3 (hA (xl + 1))) rfl
    (by rw [e_vadd, q3, d18.f, hA_succ]) ?_ |>.mono (by omega) fun _ h => h
  set b19 := b18.setv 3 (hA (xl + 1)) with hb19
  refine stepA (k := 400 * W + 136 - 48 * W) (a' := b19.setv 105 (D.ℓ : ℤ)) rfl
    (by refine (e_hload b19 105 3 (k := xl + 1) (by simp [hb19])).trans ?_
        show (b19.setv 105 (b18.h (xl + 1))).enc = _
        rw [(valAt_int.1 val).2]) ?_ |>.mono (by omega) fun _ h => h
  set b20 := b19.setv 105 (D.ℓ : ℤ) with hb20
  have d20 : Cst b20 := (d18.setv (by omega) _).setv (by omega) _
  -- what survives from here on
  have S20 : Same4 b1 b20 :=
    kb2.same4.trans (sb3.same4.trans (kb4.same4.trans (sb5.same4.trans (kb6.same4.trans
      (kb7.same4.trans (sb8.same4.trans (kb9.same4.trans (sb10.same4.trans (kb11.same4.trans
      (kb12.same4.trans (sb13.same4.trans (kb14.same4.trans (Same4.trans (b := b15)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (kb16.same4.trans (kb17.same4.trans (kb18.same4.trans
      ⟨rfl, rfl, rfl, rfl, rfl⟩))))))))))))))))
  have v20 : ∀ i, (i = 30 ∨ i = 31 ∨ i = 138 ∨ i = 139) → b20.v i = b1.v i := by
    intro i hi
    rw [sv (by omega), sv (by omega), kb18.v i (by omega), kb17.v i (by omega),
      kb16.v i (by omega), sv (by omega), kb14.v i (by omega), sb13.v i (by omega) (by omega),
      kb12.v i (by omega), kb11.v i (by omega), sb10.v i (by omega) (by omega),
      kb9.v i (by omega), sb8.v i (by omega) (by omega), kb7.v i (by omega),
      kb6.v i (by omega), sb5.v i (by omega) (by omega), kb4.v i (by omega),
      sb3.v i (by omega) (by omega), kb2.v i (by omega)]
  have G100' : GPb HI FHI b20 100 D.parP := by
    refine G100.move ?_ ?_ ?_ ?_
    · rw [sv (by omega), sv (by omega), kb18.v 100 (by omega), kb17.v 100 (by omega),
        kb16.v 100 (by omega), sv (by omega), kb14.v 100 (by omega),
        sb13.v 100 (by omega) (by omega), kb12.v 100 (by omega), kb11.v 100 (by omega),
        sb10.v 100 (by omega) (by omega), kb9.v 100 (by omega), sb8.v 100 (by omega) (by omega),
        kb7.v 100 (by omega), kb6.v 100 (by omega)]
    · rw [sv (by omega), sv (by omega), kb18.v 101 (by omega), kb17.v 101 (by omega),
        kb16.v 101 (by omega), sv (by omega), kb14.v 101 (by omega),
        sb13.v 101 (by omega) (by omega), kb12.v 101 (by omega), kb11.v 101 (by omega),
        sb10.v 101 (by omega) (by omega), kb9.v 101 (by omega), sb8.v 101 (by omega) (by omega),
        kb7.v 101 (by omega), kb6.v 101 (by omega)]
    · exact kb18.h.trans (kb17.h.trans (kb16.h.trans (kb14.h.trans (sb13.h.trans (kb12.h.trans
        (kb11.h.trans (sb10.h.trans (kb9.h.trans (sb8.h.trans (kb7.h.trans kb6.h))))))))))
    · exact kb18.fh.trans (kb17.fh.trans (kb16.fh.trans (kb14.fh.trans (sb13.fh.trans
        (kb12.fh.trans (kb11.fh.trans (sb10.fh.trans (kb9.fh.trans (sb8.fh.trans (kb7.fh.trans
        kb6.fh))))))))))
  have G102' : GPb HI FHI b20 102 (MVal.ofList D.mpar) := by
    refine G102.move ?_ ?_ ?_ ?_
    · rw [sv (by omega), sv (by omega), kb18.v 102 (by omega), kb17.v 102 (by omega),
        kb16.v 102 (by omega), sv (by omega), kb14.v 102 (by omega),
        sb13.v 102 (by omega) (by omega), kb12.v 102 (by omega), kb11.v 102 (by omega)]
    · rw [sv (by omega), sv (by omega), kb18.v 103 (by omega), kb17.v 103 (by omega),
        kb16.v 103 (by omega), sv (by omega), kb14.v 103 (by omega),
        sb13.v 103 (by omega) (by omega), kb12.v 103 (by omega), kb11.v 103 (by omega)]
    · exact kb18.h.trans (kb17.h.trans (kb16.h.trans (kb14.h.trans (sb13.h.trans (kb12.h.trans
        kb11.h)))))
    · exact kb18.fh.trans (kb17.fh.trans (kb16.fh.trans (kb14.fh.trans (sb13.fh.trans
        (kb12.fh.trans kb11.fh)))))
  have hlam' : ∃ y < FHI, b20.v 104 = hA y ∧ b20.fh y = D.lam := by
    obtain ⟨y, hy, p, e⟩ := hlam
    refine ⟨y, hy, ?_, ?_⟩
    · rw [sv (by omega), sv (by omega), kb18.v 104 (by omega), kb17.v 104 (by omega),
        kb16.v 104 (by omega)]; exact p
    · have : b20.fh = b15.fh := kb18.fh.trans (kb17.fh.trans kb16.fh)
      rw [this]; exact e
  have e105 : b20.v 105 = (D.ℓ : ℤ) := by simp [hb20]
  have G30'' : GPb HI FHI b20 30 (.cons parV (.cons (.int D.i) (.cons stV .nil))) := by
    refine G30'.move ?_ ?_ (S20.h.trans kb1.h) (S20.fh.trans kb1.fh)
    · rw [v20 30 (by omega), kb1.v 30 (by omega)]
    · rw [v20 31 (by omega), kb1.v 31 (by omega)]
  -- the party index and the state
  refine seqA' (k1 := 2) (k2 := 400 * W + 134 - 48 * W) (loadB d20 (by omega) G30'') ?_ (by omega)
  rintro c1 ⟨f1, kc1, R1⟩
  refine seqA' (k1 := 16 * lz parV + 4) (k2 := 400 * W + 130 - 64 * W) (cdrB f1 R1) ?_ (by omega)
  rintro c2 ⟨f2, kc2, R2⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 128 - 64 * W) (saveB f2 (by omega) R2) ?_ (by omega)
  rintro c3 ⟨f3, R3, H32, sc3⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 127 - 64 * W) (carB f3 R3) ?_ (by omega)
  rintro c4 ⟨f4, kc4, R4⟩
  obtain ⟨xi, yi, r3, _, vali, _, _⟩ := R4.ex
  refine stepA (k := 400 * W + 126 - 64 * W) (a' := c4.setv 3 (hA (xi + 1))) rfl
    (by rw [e_vadd, r3, f4.f, hA_succ]) ?_ |>.mono (by omega) fun _ h => h
  set c5 := c4.setv 3 (hA (xi + 1)) with hc5
  refine stepA (k := 400 * W + 125 - 64 * W) (a' := c5.setv 106 (D.i : ℤ)) rfl
    (by refine (e_hload c5 106 3 (k := xi + 1) (by simp [hc5])).trans ?_
        show (c5.setv 106 (c4.h (xi + 1))).enc = _
        rw [(valAt_int.1 vali).2]) ?_ |>.mono (by omega) fun _ h => h
  set c6 := c5.setv 106 (D.i : ℤ) with hc6
  have f6 : Cst c6 := (f4.setv (by omega) _).setv (by omega) _
  have H32' : GPb HI FHI c6 32 (.cons (.int D.i) (.cons stV .nil)) := by
    refine H32.move ?_ ?_ kc4.h kc4.fh
    · rw [sv (by omega), sv (by omega), kc4.v 32 (by omega)]
    · rw [sv (by omega), sv (by omega), kc4.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 123 - 64 * W) (loadB f6 (by omega) H32') ?_ (by omega)
  rintro c7 ⟨f7, kc7, R7⟩
  refine seqA' (k1 := 36) (k2 := 400 * W + 87 - 64 * W)
    ((cdrB f7 R7).mono (by rw [hi2]) fun _ h => h) ?_ (by omega)
  rintro c8 ⟨f8, kc8, R8⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 86 - 64 * W) (carB f8 R8) ?_ (by omega)
  rintro c9 ⟨f9, kc9, R9⟩
  rw [est] at R9
  refine seqA' (k1 := 16 * lz D.inV + 4) (k2 := 400 * W + 82 - 80 * W) (cdrB f9 R9) ?_ (by omega)
  rintro c10 ⟨f10, kc10, R10⟩
  refine seqA' (k1 := 16 * lz D.Rv + 4) (k2 := 400 * W + 78 - 96 * W) (cdrB f10 R10) ?_ (by omega)
  rintro c11 ⟨f11, kc11, R11⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 76 - 96 * W) (saveB f11 (by omega) R11) ?_ (by omega)
  rintro c12 ⟨f12, R12, J32, sc12⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 75 - 96 * W) (carB f12 R12) ?_ (by omega)
  rintro c13 ⟨f13, kc13, R13⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 73 - 96 * W) (saveB f13 (by omega) R13) ?_ (by omega)
  rintro c14 ⟨f14, _, G110, sc14⟩
  have J32' : GPb HI FHI c14 32 (.cons (MVal.ofList D.inst) (.cons (MVal.ofList D.depL)
      (.cons (MVal.ofList D.recL) .nil))) := by
    refine J32.move ?_ ?_ (sc14.h.trans kc13.h) (sc14.fh.trans kc13.fh)
    · rw [sc14.v 32 (by omega) (by omega), kc13.v 32 (by omega)]
    · rw [sc14.v 33 (by omega) (by omega), kc13.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 71 - 96 * W) (loadB f14 (by omega) J32') ?_ (by omega)
  rintro c15 ⟨f15, kc15, R15⟩
  refine seqA' (k1 := 16 * lz (MVal.ofList D.inst) + 4) (k2 := 400 * W + 67 - 112 * W)
    (cdrB f15 R15) ?_ (by omega)
  rintro c16 ⟨f16, kc16, R16⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 65 - 112 * W) (saveB f16 (by omega) R16) ?_ (by omega)
  rintro c17 ⟨f17, R17, K32, sc17⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 64 - 112 * W) (carB f17 R17) ?_ (by omega)
  rintro c18 ⟨f18, kc18, R18⟩
  refine seqA' (k1 := 2) (k2 := 400 * W + 62 - 112 * W) (saveB f18 (by omega) R18) ?_ (by omega)
  rintro c19 ⟨f19, _, G112, sc19⟩
  have K32' : GPb HI FHI c19 32 (.cons (MVal.ofList D.depL) (.cons (MVal.ofList D.recL) .nil)) := by
    refine K32.move ?_ ?_ (sc19.h.trans kc18.h) (sc19.fh.trans kc18.fh)
    · rw [sc19.v 32 (by omega) (by omega), kc18.v 32 (by omega)]
    · rw [sc19.v 33 (by omega) (by omega), kc18.v 33 (by omega)]
  refine seqA' (k1 := 2) (k2 := 400 * W + 60 - 112 * W) (loadB f19 (by omega) K32') ?_ (by omega)
  rintro c20 ⟨f20, kc20, R20⟩
  refine seqA' (k1 := 16 * lz (MVal.ofList D.depL) + 4) (k2 := 400 * W + 56 - 128 * W)
    (cdrB f20 R20) ?_ (by omega)
  rintro c21 ⟨f21, kc21, R21⟩
  refine seqA' (k1 := 1) (k2 := 400 * W + 55 - 128 * W) (carB f21 R21) ?_ (by omega)
  rintro c22 ⟨f22, kc22, R22⟩
  refine (saveB f22 (by omega) R22).mono (by omega) ?_
  rintro c23 ⟨f23, _, G114, sc23⟩
  -- collect
  have Sc : Same4 b20 c23 :=
    kc1.same4.trans (kc2.same4.trans (sc3.same4.trans (kc4.same4.trans (Same4.trans (b := c6)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (kc7.same4.trans (kc8.same4.trans (kc9.same4.trans
      (kc10.same4.trans (kc11.same4.trans (sc12.same4.trans (kc13.same4.trans (sc14.same4.trans
      (kc15.same4.trans (kc16.same4.trans (sc17.same4.trans (kc18.same4.trans (sc19.same4.trans
      (kc20.same4.trans (kc21.same4.trans (kc22.same4.trans sc23.same4))))))))))))))))))))
  have low : ∀ i, (100 ≤ i ∧ i < 106) ∨ i = 138 ∨ i = 139 → c23.v i = b20.v i := by
    intro i hi
    rw [sc23.v i (by omega) (by omega), kc22.v i (by omega), kc21.v i (by omega),
      kc20.v i (by omega), sc19.v i (by omega) (by omega), kc18.v i (by omega),
      sc17.v i (by omega) (by omega), kc16.v i (by omega), kc15.v i (by omega),
      sc14.v i (by omega) (by omega), kc13.v i (by omega), sc12.v i (by omega) (by omega),
      kc11.v i (by omega), kc10.v i (by omega), kc9.v i (by omega), kc8.v i (by omega),
      kc7.v i (by omega), sv (by omega), sv (by omega), kc4.v i (by omega),
      sc3.v i (by omega) (by omega), kc2.v i (by omega), kc1.v i (by omega)]
  have e106 : c23.v 106 = (D.i : ℤ) := by
    rw [sc23.v 106 (by omega) (by omega), kc22.v 106 (by omega), kc21.v 106 (by omega),
      kc20.v 106 (by omega), sc19.v 106 (by omega) (by omega), kc18.v 106 (by omega),
      sc17.v 106 (by omega) (by omega), kc16.v 106 (by omega), kc15.v 106 (by omega),
      sc14.v 106 (by omega) (by omega), kc13.v 106 (by omega), sc12.v 106 (by omega) (by omega),
      kc11.v 106 (by omega), kc10.v 106 (by omega), kc9.v 106 (by omega), kc8.v 106 (by omega),
      kc7.v 106 (by omega)]
    simp [hc6]
  have G110' : GPb HI FHI c23 110 (MVal.ofList D.inst) := by
    refine G110.move ?_ ?_ ?_ ?_
    · rw [sc23.v 110 (by omega) (by omega), kc22.v 110 (by omega), kc21.v 110 (by omega),
        kc20.v 110 (by omega), sc19.v 110 (by omega) (by omega), kc18.v 110 (by omega),
        sc17.v 110 (by omega) (by omega), kc16.v 110 (by omega), kc15.v 110 (by omega)]
    · rw [sc23.v 111 (by omega) (by omega), kc22.v 111 (by omega), kc21.v 111 (by omega),
        kc20.v 111 (by omega), sc19.v 111 (by omega) (by omega), kc18.v 111 (by omega),
        sc17.v 111 (by omega) (by omega), kc16.v 111 (by omega), kc15.v 111 (by omega)]
    · exact sc23.h.trans (kc22.h.trans (kc21.h.trans (kc20.h.trans (sc19.h.trans (kc18.h.trans
        (sc17.h.trans (kc16.h.trans kc15.h)))))))
    · exact sc23.fh.trans (kc22.fh.trans (kc21.fh.trans (kc20.fh.trans (sc19.fh.trans
        (kc18.fh.trans (sc17.fh.trans (kc16.fh.trans kc15.fh)))))))
  have G112' : GPb HI FHI c23 112 (MVal.ofList D.depL) := by
    refine G112.move ?_ ?_ ?_ ?_
    · rw [sc23.v 112 (by omega) (by omega), kc22.v 112 (by omega), kc21.v 112 (by omega),
        kc20.v 112 (by omega)]
    · rw [sc23.v 113 (by omega) (by omega), kc22.v 113 (by omega), kc21.v 113 (by omega),
        kc20.v 113 (by omega)]
    · exact sc23.h.trans (kc22.h.trans (kc21.h.trans kc20.h))
    · exact sc23.fh.trans (kc22.fh.trans (kc21.fh.trans kc20.fh))
  have S1 : Same4 a6 c23 := kb1.same4.trans (S20.trans Sc)
  refine ⟨f23, ⟨?_, ?_, ?_, ?_, e106, G110', G112', G114, ?_, ?_⟩, S6.trans S1⟩
  · exact G100'.move (low 100 (by omega)) (low 101 (by omega)) Sc.h Sc.fh
  · exact G102'.move (low 102 (by omega)) (low 103 (by omega)) Sc.h Sc.fh
  · obtain ⟨y, hy, p, e⟩ := hlam'
    exact ⟨y, hy, (low 104 (by omega)).trans p, by rw [Sc.fh]; exact e⟩
  · exact (low 105 (by omega)).trans e105
  · rw [low 138 (by omega), v20 138 (by omega), kb1.v 138 (by omega)]; exact e138
  · rw [low 139 (by omega), v20 139 (by omega), kb1.v 139 (by omega)]; exact e139

end RoundOptVSS.Supplement.DevLC
end

section
/-! The bases, the tables, and the whole machine from the relocated input. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

def orcC (D : Data 𝔼) (j : Fin D.n) : Option (Fin D.m → 𝔼) := vecL D.m (D.dep.getD j none)

def orcR (D : Data 𝔼) (j : Fin D.n) : Option (Fin D.m → 𝔼) :=
  vecL D.m ((D.recs.getD j none).map Rc.mask)

def basesBlk : Blk :=
  vconst 108 0 ;; forUp 33 109 (vadd 108 108 105) ;; vadd 136 108 108 ;; vadd 136 136 136 ;;
  vadd 137 105 105 ;; vadd 137 137 137 ;; vconst 34 0 ;; forUp 33 107 (vadd 34 34 136) ;;
  mov 132 139 ;; vadd 133 132 34 ;; vadd 134 133 34 ;; vadd 135 134 34 ;;
  vadd 35 107 107 ;; vadd 35 35 35 ;; mov 123 138 ;; vadd 124 123 35 ;; vadd 125 124 35 ;;
  vadd 126 125 35 ;; vadd 127 126 35 ;; vadd 128 127 35 ;; vadd 129 128 35 ;; vadd 130 129 35 ;;
  vadd 120 130 35 ;; vadd 121 120 35 ;; vadd 122 121 35 ;; vadd 131 122 35

def recNav : Blk := cdr ;; cdr ;; cdr ;; cdr ;; car

def krStep : Blk :=
  (aget 55 123 45 ;;
    Blk.ifLt 0 55
      (aget 55 125 45 ;;
        Blk.ifLt 0 55
          (aset 127 45 1 ;; aget 56 124 45 ;; aget 58 126 45 ;; mov 60 61 ;; vadd 62 60 136 ;;
            Blk.whileLt 60 62 krRow)
          Blk.skip)
      Blk.skip) ;;
    vadd 61 61 136

def tablesBlk : Blk :=
  tabLoop 112 cdr 123 124 ;; tabLoop 114 recNav 125 126 ;; mov 61 133 ;; forUp 45 107 krStep

theorem setv_ne {a : A 𝔼} {d i : ℕ} {z : ℤ} (h : i ≠ d) : (a.setv d z).v i = a.v i := sv h

/-- The state after the bases were computed. -/
structure Based (D : Data 𝔼) (a a' : A 𝔼) : Prop where
  c : Cst a'
  b : Bs (setupHI D) (setupFHI D) D a'
  m : a'.v 108 = (D.m : ℤ)
  v : ∀ i, i < 3 ∨ (100 ≤ i ∧ i < 108) ∨ (109 ≤ i ∧ i < 120) → a'.v i = a.v i
  same : Same4 a a'

theorem bases_run {D : Data 𝔼} {W : ℕ} (S : Sz D W) {a : A 𝔼} (hc : Cst a)
    (e105 : a.v 105 = (D.ℓ : ℤ)) (e107 : a.v 107 = (D.n : ℤ))
    (e109 : a.v 109 = ((D.n + 1 : ℕ) : ℤ)) (e138 : a.v 138 = hA (setupHI D))
    (e139 : a.v 139 = hA (setupFHI D)) :
    RunA 𝔽 basesBlk a (20 * W + 60) (Based D a) := by
  have hn := S.n
  have hw := S.w
  unfold basesBlk
  refine stepA (k := 20 * W + 59) (a' := a.setv 108 0) rfl (e_vconst a 108 0) ?_
    |>.mono (by omega) fun _ h => h
  set a1 := a.setv 108 0 with ha1
  have c1 : Cst a1 := hc.setv (by omega) _
  -- `m`
  refine seqA' (k1 := (D.n + 1) * 4 + 3) (k2 := 20 * W + 56 - (D.n + 1) * 4)
    (Q1 := fun q => Cst q ∧ q.v 108 = (D.m : ℤ) ∧ (∀ i, i ≠ 33 → i ≠ 108 → q.v i = a.v i) ∧
      Same4 a q) ?_ ?_ (by omega)
  · refine forUp_run (k := 1) (D.n + 1) (fun t q => Cst q ∧ q.v 33 = (t : ℤ) ∧
      q.v 108 = ((t * D.ℓ : ℕ) : ℤ) ∧ (∀ i, i ≠ 33 → i ≠ 108 → q.v i = a.v i) ∧ Same4 a q)
      (by omega) ?_ ?_ ?_ ?_ (by omega)
    · refine ⟨c1.setv (by omega) _, by simp, ?_, fun i p q => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · rw [setv_ne (by omega)]; simp [ha1]
      · rw [setv_ne p, setv_ne q]
    · rintro t _ q ⟨cq, h33, _, hv, _⟩
      exact ⟨cq, h33, (hv 109 (by omega) (by omega)).trans e109⟩
    · rintro t _ q ⟨cq, h33, h108, hv, sm⟩
      refine lastA (a' := q.setv 108 (((t + 1) * D.ℓ : ℕ) : ℤ)) rfl
        (by rw [e_vadd, h108, (hv 105 (by omega) (by omega)).trans e105]
            congr 2
            push_cast; ring) ?_
      have c' : Cst (q.setv 108 (((t + 1) * D.ℓ : ℕ) : ℤ)) := cq.setv (by omega) _
      refine ⟨c', (setv_ne (by omega)).trans h33, c'.setv (by omega) _, by simp, ?_,
        fun i p r => ?_, ⟨sm.h, sm.fh, sm.s, sm.fs, sm.j⟩⟩
      · rw [setv_ne (by omega)]; simp
      · rw [setv_ne p, setv_ne r]; exact hv i p r
    · rintro q ⟨cq, _, h108, hv, sm⟩
      exact ⟨cq, h108, hv, sm⟩
  rintro q ⟨cq, h108, hv, sm⟩
  refine stepA (k := 20 * W + 55 - (D.n + 1) * 4) (a' := q.setv 136 (2 * (D.m : ℤ))) rfl
    (by rw [e_vadd, h108]; congr 2; ring) ?_ |>.mono (by omega) fun _ h => h
  set q1 := q.setv 136 (2 * (D.m : ℤ)) with hq1
  refine stepA (k := 20 * W + 54 - (D.n + 1) * 4) (a' := q1.setv 136 (4 * (D.m : ℤ))) rfl
    (by have : q1.v 136 = 2 * (D.m : ℤ) := by simp [hq1]
        rw [e_vadd, this]; congr 2; ring) ?_ |>.mono (by omega) fun _ h => h
  set q2 := q1.setv 136 (4 * (D.m : ℤ)) with hq2
  have q2_105 : q2.v 105 = (D.ℓ : ℤ) := by
    rw [setv_ne (by omega), setv_ne (by omega)]; exact (hv 105 (by omega) (by omega)).trans e105
  refine stepA (k := 20 * W + 53 - (D.n + 1) * 4) (a' := q2.setv 137 (2 * (D.ℓ : ℤ))) rfl
    (by rw [e_vadd, q2_105]; congr 2; ring) ?_ |>.mono (by omega) fun _ h => h
  set q3 := q2.setv 137 (2 * (D.ℓ : ℤ)) with hq3
  refine stepA (k := 20 * W + 52 - (D.n + 1) * 4) (a' := q3.setv 137 (4 * (D.ℓ : ℤ))) rfl
    (by have : q3.v 137 = 2 * (D.ℓ : ℤ) := by simp [hq3]
        rw [e_vadd, this]; congr 2; ring) ?_ |>.mono (by omega) fun _ h => h
  set q4 := q3.setv 137 (4 * (D.ℓ : ℤ)) with hq4
  refine stepA (k := 20 * W + 51 - (D.n + 1) * 4) (a' := q4.setv 34 0) rfl (e_vconst q4 34 0) ?_
    |>.mono (by omega) fun _ h => h
  set q5 := q4.setv 34 0 with hq5
  have c5 : Cst q5 :=
    ((((cq.setv (by omega) _).setv (by omega) _).setv (by omega) _).setv (by omega) _).setv
      (by omega) _
  have v5 : ∀ i, i ≠ 34 → i ≠ 136 → i ≠ 137 → q5.v i = q.v i := by
    intro i p r s
    rw [setv_ne p, setv_ne s, setv_ne s, setv_ne r, setv_ne r]
  have m4 : q5.v 136 = 4 * (D.m : ℤ) := by
    rw [setv_ne (by omega), setv_ne (by omega), setv_ne (by omega)]; simp [hq2]
  have l4 : q5.v 137 = 4 * (D.ℓ : ℤ) := by rw [setv_ne (by omega)]; simp [hq4]
  -- `4 n m`
  refine seqA' (k1 := D.n * 4 + 3) (k2 := 20 * W + 48 - (D.n + 1) * 4 - D.n * 4)
    (Q1 := fun r => Cst r ∧ r.v 34 = 4 * ((D.n * D.m : ℕ) : ℤ) ∧
      (∀ i, i ≠ 33 → i ≠ 34 → r.v i = q5.v i) ∧ Same4 q5 r) ?_ ?_ (by omega)
  · refine forUp_run (k := 1) D.n (fun t r => Cst r ∧ r.v 33 = (t : ℤ) ∧
      r.v 34 = 4 * ((t * D.m : ℕ) : ℤ) ∧ (∀ i, i ≠ 33 → i ≠ 34 → r.v i = q5.v i) ∧
      Same4 q5 r) (by omega) ?_ ?_ ?_ ?_ (by omega)
    · refine ⟨c5.setv (by omega) _, by simp, ?_, fun i p r => setv_ne p,
        ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [setv_ne (by omega)]; simp [hq5]
    · rintro t _ r ⟨cr, h33, _, hv', _⟩
      refine ⟨cr, h33, ?_⟩
      rw [hv' 107 (by omega) (by omega), v5 107 (by omega) (by omega) (by omega),
        hv 107 (by omega) (by omega)]
      exact e107
    · rintro t _ r ⟨cr, h33, h34, hv', sm'⟩
      refine lastA (a' := r.setv 34 (4 * (((t + 1) * D.m : ℕ) : ℤ))) rfl
        (by rw [e_vadd, h34, (hv' 136 (by omega) (by omega)).trans m4]
            congr 2
            push_cast; ring) ?_
      have c' : Cst (r.setv 34 (4 * (((t + 1) * D.m : ℕ) : ℤ))) := cr.setv (by omega) _
      refine ⟨c', (setv_ne (by omega)).trans h33, c'.setv (by omega) _, by simp, ?_,
        fun i p s => ?_, ⟨sm'.h, sm'.fh, sm'.s, sm'.fs, sm'.j⟩⟩
      · rw [setv_ne (by omega)]; simp
      · rw [setv_ne p, setv_ne s]; exact hv' i p s
    · rintro r ⟨cr, _, h34, hv', sm'⟩
      exact ⟨cr, h34, hv', sm'⟩
  rintro r ⟨cr, h34, hv', sm'⟩
  have r_of : ∀ i, i ≠ 33 → i ≠ 34 → i ≠ 108 → i ≠ 136 → i ≠ 137 → r.v i = a.v i := by
    intro i p1 p2 p3 p4 p5
    rw [hv' i p1 p2, v5 i p2 p4 p5, hv i p1 p3]
  have step : ∀ (x : A 𝔼) (d s t : ℕ) (val : ℤ), x.v s + x.v t = val →
      eff (.iadd (4 * d) (4 * s) (4 * t)) x.enc = (x.setv d val).enc := by
    intro x d s t val h
    rw [e_vadd, h]
  have stepm : ∀ (x : A 𝔼) (d s : ℕ) (val : ℤ), x.v s = val → x.v 0 = 0 →
      eff (.iadd (4 * d) (4 * s) (4 * 0)) x.enc = (x.setv d val).enc := by
    intro x d s val h h0
    rw [e_vadd, h, h0, add_zero]
  set HI := setupHI D with hHI
  set FHI := setupFHI D with hFHI
  set N := D.n * D.m with hN
  have budget : 26 ≤ 20 * W + 48 - (D.n + 1) * 4 - D.n * 4 := by omega
  refine RunA.mono (k := 18) ?_ (by omega) fun _ h => h
  unfold mov
  set s1 := r.setv 132 (hA FHI) with hs1
  refine stepA (k := 17) (a' := s1) rfl
    (stepm r 132 139 _ ((r_of 139 (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans e139) cr.z) ?_
  set s2 := s1.setv 133 (hA (FHI + N)) with hs2
  refine stepA (k := 16) (a' := s2) rfl
    (step s1 133 132 34 _ (by
      have p : s1.v 132 = hA FHI := by simp [hs1]
      have q' : s1.v 34 = 4 * (N : ℤ) := (setv_ne (by omega)).trans h34
      rw [p, q', ← hA_add])) ?_
  set s3 := s2.setv 134 (hA (FHI + 2 * N)) with hs3
  refine stepA (k := 15) (a' := s3) rfl
    (step s2 134 133 34 _ (by
      have p : s2.v 133 = hA (FHI + N) := by simp [hs2]
      have q' : s2.v 34 = 4 * (N : ℤ) := by
        rw [setv_ne (by omega), setv_ne (by omega)]; exact h34
      rw [p, q', ← hA_add]
      congr 1; omega)) ?_
  set s4 := s3.setv 135 (hA (FHI + 3 * N)) with hs4
  refine stepA (k := 14) (a' := s4) rfl
    (step s3 135 134 34 _ (by
      have p : s3.v 134 = hA (FHI + 2 * N) := by simp [hs3]
      have q' : s3.v 34 = 4 * (N : ℤ) := by
        rw [setv_ne (by omega), setv_ne (by omega), setv_ne (by omega)]; exact h34
      rw [p, q', ← hA_add]
      congr 1; omega)) ?_
  have s4_107 : s4.v 107 = (D.n : ℤ) := by
    rw [setv_ne (by omega), setv_ne (by omega), setv_ne (by omega), setv_ne (by omega)]
    exact (r_of 107 (by omega) (by omega) (by omega) (by omega) (by omega)).trans e107
  set s5 := s4.setv 35 (2 * (D.n : ℤ)) with hs5
  refine stepA (k := 13) (a' := s5) rfl (step s4 35 107 107 _ (by rw [s4_107]; ring)) ?_
  set s6 := s5.setv 35 (4 * (D.n : ℤ)) with hs6
  refine stepA (k := 12) (a' := s6) rfl
    (step s5 35 35 35 _ (by
      have p : s5.v 35 = 2 * (D.n : ℤ) := by simp [hs5]
      rw [p]; ring)) ?_
  have s6_138 : s6.v 138 = hA HI := by
    rw [setv_ne (by omega), setv_ne (by omega), setv_ne (by omega), setv_ne (by omega),
      setv_ne (by omega), setv_ne (by omega)]
    exact (r_of 138 (by omega) (by omega) (by omega) (by omega) (by omega)).trans e138
  have s6_0 : s6.v 0 = 0 := by
    rw [setv_ne (by omega), setv_ne (by omega), setv_ne (by omega), setv_ne (by omega),
      setv_ne (by omega), setv_ne (by omega)]
    exact cr.z
  have s6_35 : s6.v 35 = 4 * (D.n : ℤ) := by simp [hs6]
  set s7 := s6.setv 123 (hA (HI + 0 * D.n)) with hs7
  refine stepA (k := 11) (a' := s7) rfl
    (stepm s6 123 138 _ (by rw [s6_138]; congr 1; omega) s6_0) ?_
  -- the chain of integer bases
  have chain : ∀ (x : A 𝔼) (s d : ℕ) (k : ℕ), x.v s = hA (HI + k * D.n) →
      x.v 35 = 4 * (D.n : ℤ) →
      eff (.iadd (4 * d) (4 * s) (4 * 35)) x.enc = (x.setv d (hA (HI + (k + 1) * D.n))).enc := by
    intro x s d k p q'
    refine step x d s 35 _ ?_
    rw [p, q', ← hA_add]
    congr 1; rw [Nat.succ_mul]; omega
  have k35 : ∀ (x : A 𝔼) (d : ℕ) (z : ℤ), d ≠ 35 → x.v 35 = 4 * (D.n : ℤ) →
      (x.setv d z).v 35 = 4 * (D.n : ℤ) := fun x d z h p => (setv_ne (Ne.symm h)).trans p
  have self : ∀ (x : A 𝔼) (d : ℕ) (z : ℤ), (x.setv d z).v d = z := fun x d z => by simp
  have h7 : s7.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) s6_35
  set s8 := s7.setv 124 (hA (HI + 1 * D.n)) with hs8
  refine stepA (k := 10) (a' := s8) rfl (chain s7 123 124 0 (self _ _ _) h7) ?_
  have h8 : s8.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h7
  set s9 := s8.setv 125 (hA (HI + 2 * D.n)) with hs9
  refine stepA (k := 9) (a' := s9) rfl (chain s8 124 125 1 (self _ _ _) h8) ?_
  have h9 : s9.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h8
  set s10 := s9.setv 126 (hA (HI + 3 * D.n)) with hs10
  refine stepA (k := 8) (a' := s10) rfl (chain s9 125 126 2 (self _ _ _) h9) ?_
  have h10 : s10.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h9
  set s11 := s10.setv 127 (hA (HI + 4 * D.n)) with hs11
  refine stepA (k := 7) (a' := s11) rfl (chain s10 126 127 3 (self _ _ _) h10) ?_
  have h11 : s11.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h10
  set s12 := s11.setv 128 (hA (HI + 5 * D.n)) with hs12
  refine stepA (k := 6) (a' := s12) rfl (chain s11 127 128 4 (self _ _ _) h11) ?_
  have h12 : s12.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h11
  set s13 := s12.setv 129 (hA (HI + 6 * D.n)) with hs13
  refine stepA (k := 5) (a' := s13) rfl (chain s12 128 129 5 (self _ _ _) h12) ?_
  have h13 : s13.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h12
  set s14 := s13.setv 130 (hA (HI + 7 * D.n)) with hs14
  refine stepA (k := 4) (a' := s14) rfl (chain s13 129 130 6 (self _ _ _) h13) ?_
  have h14 : s14.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h13
  set s15 := s14.setv 120 (hA (HI + 8 * D.n)) with hs15
  refine stepA (k := 3) (a' := s15) rfl (chain s14 130 120 7 (self _ _ _) h14) ?_
  have h15 : s15.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h14
  set s16 := s15.setv 121 (hA (HI + 9 * D.n)) with hs16
  refine stepA (k := 2) (a' := s16) rfl (chain s15 120 121 8 (self _ _ _) h15) ?_
  have h16 : s16.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h15
  set s17 := s16.setv 122 (hA (HI + 10 * D.n)) with hs17
  refine stepA (k := 1) (a' := s17) rfl (chain s16 121 122 9 (self _ _ _) h16) ?_
  have h17 : s17.v 35 = 4 * (D.n : ℤ) := k35 _ _ _ (by omega) h16
  set s18 := s17.setv 131 (hA (HI + 11 * D.n)) with hs18
  refine lastA (a' := s18) rfl (chain s17 122 131 10 (self _ _ _) h17) ?_
  -- collect
  have vr : ∀ i, i ≠ 35 → (i < 120 ∨ 136 ≤ i) → s18.v i = r.v i := by
    intro i p hi
    simp only [hs18, hs17, hs16, hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5,
      hs4, hs3, hs2, hs1, A.setv, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have get : ∀ (i : ℕ) (z : ℤ), s18.v i = z → s18.v i = z := fun _ _ h => h
  have c18 : Cst s18 := ⟨(vr 0 (by omega) (by omega)).trans cr.z,
    (vr 1 (by omega) (by omega)).trans cr.o, (vr 2 (by omega) (by omega)).trans cr.f⟩
  have r136 : r.v 136 = 4 * (D.m : ℤ) := (hv' 136 (by omega) (by omega)).trans m4
  have r137 : r.v 137 = 4 * (D.ℓ : ℤ) := (hv' 137 (by omega) (by omega)).trans l4
  have bs : Bs HI FHI D s18 := by
    constructor <;>
      first
      | (rw [vr _ (by omega) (by omega)]; first | exact r136 | exact r137)
      | (simp only [hs18, hs17, hs16, hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6,
          hs5, hs4, hs3, hs2, hs1, A.setv, Function.update_apply, hN]
         simp)
  have r108 : r.v 108 = (D.m : ℤ) := by
    rw [hv' 108 (by omega) (by omega), v5 108 (by omega) (by omega) (by omega)]; exact h108
  refine ⟨c18, bs, (vr 108 (by omega) (by omega)).trans r108, fun i hi => ?_, ?_⟩
  · rw [vr i (by omega) (by omega)]
    exact r_of i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact sm.trans (Same4.trans (b := q5) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (sm'.trans ⟨rfl, rfl, rfl, rfl, rfl⟩))

end RoundOptVSS.Supplement.DevLC
end


