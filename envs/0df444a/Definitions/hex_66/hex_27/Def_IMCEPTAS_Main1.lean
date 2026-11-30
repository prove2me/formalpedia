-- Prove2me | Definitions.hex_66.hex_27.Def_IMCEPTAS_Main1
-- name    : IMCEPTAS_Main1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:22.146249+00:00
-- url     : https://prove2.me/theorems/66279e9f-8d17-5ab0-a5d9-fc52d3b75286
-- title:
--   EPTAS for interval Max-Cut: the front of the main procedure
-- statement:
--   The first half of the main procedure of the program of Theorem 1.1.
--
--   It composes the procedure specifications: read $n, p, q$ and the endpoints, compute $b$ and $M$, then ranks, degrees, vertex lengths, the good shift, rounding, cells, anchors, groups, $W(C)$ and finally all dynamic-programming tables. The proved statement is that this front part ends within an explicit budget in a state holding the whole structure of Section 4 and all tables of Section 5 for $P = (\rho_J, b, \theta)$ and $\gamma = (p/q)/16$.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

def stdE : List Expr := [v 0, v 1, v 2, v 3, v 4]

def mainFront : Stmt :=
  .set 0 (M (k 0)) ;; .set 3 (M (k 1)) ;; .set 4 (M (k 2)) ;;
  .call iB [v 3, v 4] 2 ;;
  .call iM [v 0] 5 ;;
  .set 1 (k 8 *' v 5) ;;
  .call iRank stdE 9 ;;
  .call iDeg stdE 6 ;;
  .call iVert stdE 9 ;;
  .call iShift (stdE ++ [v 6]) 7 ;;
  .call iRound (stdE ++ [v 7]) 9 ;;
  .call iCells stdE 9 ;;
  .call iAnchor (stdE ++ [v 7]) 9 ;;
  .call iGroups stdE 9 ;;
  .call iW stdE 9 ;;
  .call iDP stdE 9

def mainCut : Stmt :=
  mainFront ;;
  .call iArgmax stdE 8 ;;
  .call iRecon (stdE ++ [v 8]) 9 ;;
  .call iOutCut stdE 9 ;;
  .set 0 (v 9)

def mainBis : Stmt :=
  mainFront ;;
  .call iArgBis stdE 8 ;;
  .call iRecon (stdE ++ [v 8]) 9 ;;
  .call iBisOut (stdE ++ [v 8]) 9 ;;
  .set 0 (v 9)

theorem ArrF.frame {m m' : ℕ → ℤ} {base : ℕ} {f : Fin n → ℤ} {W : List (ℕ × ℕ)}
    (h : ArrF m base f) (hF : Frame m m' W)
    (hd : ∀ w ∈ W, base + n ≤ w.1 ∨ w.1 + w.2 ≤ base) : ArrF m' base f := by
  intro v
  rw [hF]
  · exact h v
  · intro w hw
    rcases hd w hw with h1 | h1 <;> [left; right] <;> omega

theorem ArrP.frame {m m' : ℕ → ℤ} {base : ℕ} {p : Fin n → Prop} {f : Fin n → ℤ}
    {W : List (ℕ × ℕ)}
    (h : ArrP m base p f) (hF : Frame m m' W)
    (hd : ∀ w ∈ W, base + n ≤ w.1 ∨ w.1 + w.2 ≤ base) : ArrP m' base p f := by
  intro v hv
  rw [hF]
  · exact h v hv
  · intro w hw
    rcases hd w hw with h1 | h1 <;> [left; right] <;> omega

theorem ArrC.frame {m m' : ℕ → ℤ} {base K : ℕ} {f : ℕ → ℤ} {W : List (ℕ × ℕ)}
    (h : ArrC m base K f) (hF : Frame m m' W)
    (hd : ∀ w ∈ W, base + K ≤ w.1 ∨ w.1 + w.2 ≤ base) : ArrC m' base K f := by
  intro C h1 h2
  rw [hF]
  · exact h C h1 h2
  · intro w hw
    rcases hd w hw with h3 | h3 <;> [left; right] <;> omega

theorem Frame.trans {m m' m'' : ℕ → ℤ} {W W' : List (ℕ × ℕ)} (h : Frame m m' W)
    (h' : Frame m' m'' W') : Frame m m'' (W ++ W') := by
  intro a ha
  rw [h' a (fun w hw => ha w (List.mem_append_right _ hw)),
    h a (fun w hw => ha w (List.mem_append_left _ hw))]

theorem Ends.callC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {p : ℕ} {args : List Expr} {x : ℕ} {body s : Stmt} (T₁ T₂ : ℕ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ + T₂ ≤ T)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁
      fun σ' => Ends lim P d s ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩ T₂ Q) :
    Ends lim P d (.seq (.call p args x) s) σ T Q :=
  Ends.mono (Ends.seq' (Ends.call' hargs hp hd h)) (by omega) (fun _ h => h)

theorem Ends.callLast {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ}
    {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ} {body : Stmt} (T₁ : ℕ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ + 2 ≤ T)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁
      fun σ' => Q ((⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩ : State).setv 0 (σ'.loc 0))) :
    Ends lim P d (.seq (.call p args x) (.set 0 (v x))) σ T Q := by
  refine Ends.callC T₁ 2 hargs hp hd hT (Ends.mono h le_rfl ?_)
  intro σ' hq
  refine Ends.setL (by simp) (by simp) ?_
  simpa using hq

def StdLoc (σ : State) (n K b p q : ℕ) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q

theorem StdLoc.upd {σ : State} {n K b p q : ℕ} (h : StdLoc σ n K b p q) (x : ℕ) (hx : 5 ≤ x)
    (r : ℤ) (m : ℕ → ℤ) : StdLoc ⟨Function.update σ.loc x r, m⟩ n K b p q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update_apply] <;>
    first | (rw [if_neg (by omega)]; assumption) | omega

theorem StdLoc.args {σ : State} {n K b p q : ℕ} (h : StdLoc σ n K b p q) :
    stdE.map (·.val σ) = stdArgs n K b p q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp [stdE, stdArgs, h0, h1, h2, h3, h4]

theorem StdLoc.args1 {σ : State} {n K b p q : ℕ} (h : StdLoc σ n K b p q) (y : ℕ) (r : ℤ)
    (hy : σ.loc y = r) :
    (stdE ++ [v y]).map (·.val σ) = stdArgs n K b p q ++ [r] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp [stdE, stdArgs, h0, h1, h2, h3, h4, hy]

theorem stdE_safe {lim : Limits} {σ : State} : ∀ e ∈ stdE, e.Safe lim σ := by
  simp [stdE]

theorem stdE1_safe {lim : Limits} {σ : State} (y : ℕ) : ∀ e ∈ stdE ++ [v y], e.Safe lim σ := by
  simp [stdE]

theorem stdE_cost : (stdE.map Expr.cost).sum = 5 := by simp [stdE]
theorem stdE1_cost (y : ℕ) : ((stdE ++ [v y]).map Expr.cost).sum = 6 := by simp [stdE]

theorem Ends.setC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x : ℕ} {e : Expr} {s : Stmt} (T₂ : ℕ)
    (hs : e.Safe lim σ) (hT : e.cost + 1 + T₂ ≤ T)
    (h : Ends lim P d s (σ.setv x (e.val σ)) T₂ Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  Ends.mono (Ends.setK hs h) hT (fun _ h => h)

noncomputable def S0 (J : Rep ℤ n) (p q : ℕ) : Setup n :=
  ⟨rhoJ J, bOf p q, thetaOf (rhoJ J) (bOf p q)⟩

noncomputable def Tfront (n p q : ℕ) : ℕ :=
  3 + (3 + (3 + ((2 + 2 + (bOf p q * 20 + 30)) + ((1 + 2 + (20 * n + 30)) + (4 +
    ((7 + 300 * (n + 1) ^ 2) + ((7 + 300 * (n + 1) ^ 2) + ((7 + 300 * (n + 1) ^ 2) +
    ((8 + 3000 * (n + 1) ^ 2) + ((8 + 1000 * (n + 1) ^ 2) + ((7 + 1000 * (n + 1) ^ 2) +
    ((8 + 1000 * (n + 1) ^ 2) + ((7 + 1000 * (n + 1) ^ 2) + ((7 + 1000 * (n + 1) ^ 2) +
    (7 + costDP n (bOf p q) (gam p q))))))))))))))))

end IntervalMaxCutEPTAS.Impl
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

theorem Ends.setG {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x : ℕ} {e : Expr} {s : Stmt} (T₂ : ℕ)
    (hs : e.Safe lim σ) (hT : e.cost + 1 + T₂ ≤ T)
    (hk : ∀ l : ℕ → ℤ, l x = e.val σ → (∀ y, y ≠ x → l y = σ.loc y) →
      Ends lim P d s ⟨l, σ.mem⟩ T₂ Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  Ends.setC T₂ hs hT (hk _ (by simp) (fun y hy => by simp [hy]))

theorem Ends.callG {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {i : ℕ} {args : List Expr} {x : ℕ} {body s : Stmt} (T₁ T₂ : ℕ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[i]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ + T₂ ≤ T)
    {R : State → Prop}
    (hspec : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁ R)
    (hk : ∀ (l : ℕ → ℤ) (σ'' : State), R σ'' → l x = σ''.loc 0 → (∀ y, y ≠ x → l y = σ.loc y) →
      Ends lim P d s ⟨l, σ''.mem⟩ T₂ Q) :
    Ends lim P d (.seq (.call i args x) s) σ T Q := by
  refine Ends.callC T₁ T₂ hargs hp hd hT (Ends.mono hspec le_rfl ?_)
  intro σ'' hR
  exact hk _ σ'' hR (by simp) (fun y hy => by simp [hy])

theorem Ends.callGL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {i : ℕ} {args : List Expr} {x : ℕ} {body : Stmt} (T₁ : ℕ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[i]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ ≤ T)
    {R : State → Prop}
    (hspec : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁ R)
    (hk : ∀ (l : ℕ → ℤ) (σ'' : State), R σ'' → l x = σ''.loc 0 → (∀ y, y ≠ x → l y = σ.loc y) →
      Q ⟨l, σ''.mem⟩) :
    Ends lim P d (.call i args x) σ T Q := by
  refine Ends.mono (Ends.call' hargs hp hd (Ends.mono hspec le_rfl ?_)) hT (fun _ h => h)
  intro σ'' hR
  exact hk _ σ'' hR (by simp) (fun y hy => by simp [hy])

theorem StdLoc.upd' {σ : State} {l : ℕ → ℤ} {m : ℕ → ℤ} {n K b p q x : ℕ}
    (h : StdLoc σ n K b p q) (hx : 5 ≤ x)
    (hy : ∀ y, y ≠ x → l y = σ.loc y) : StdLoc ⟨l, m⟩ n K b p q := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨by simp only; rw [hy 0 (by omega), h0], by simp only; rw [hy 1 (by omega), h1],
    by simp only; rw [hy 2 (by omega), h2], by simp only; rw [hy 3 (by omega), h3],
    by simp only; rw [hy 4 (by omega), h4]⟩

theorem StructMem.frame {m m' : ℕ → ℤ} {n K : ℕ} {S : Setup n} {p q : ℕ} {W : List (ℕ × ℕ)}
    (h : StructMem m n K S p q) (hF : Frame m m' W)
    (hd : ∀ w ∈ W, (vb n 16 ≤ w.1 ∧ w.1 + w.2 ≤ cb n K 0) ∨ cb n K 6 ≤ w.1) :
    StructMem m' n K S p q := by
  have hv : ∀ j, j ≤ 15 → ∀ w ∈ W, vb n j + n ≤ w.1 ∨ w.1 + w.2 ≤ vb n j := by
    intro j hj w hw
    have e : vb n j + n = 3 + 2 * n + (j + 1) * n := by simp [vb]; ring
    have h1 : (j + 1) * n ≤ 16 * n := Nat.mul_le_mul_right n (by omega)
    have h2 : 0 ≤ j * n := Nat.zero_le _
    rcases hd w hw with ⟨h3, h4⟩ | h3 <;> simp only [vb, cb] at * <;> omega
  have hc : ∀ j, j ≤ 5 → ∀ w ∈ W, cb n K j + K ≤ w.1 ∨ w.1 + w.2 ≤ cb n K j := by
    intro j hj w hw
    have e : cb n K j + K = 3 + 29 * n + (j + 1) * K := by simp [cb]; ring
    have h1 : (j + 1) * K ≤ 6 * K := Nat.mul_le_mul_right K (by omega)
    have h2 : 0 ≤ j * K := Nat.zero_le _
    rcases hd w hw with ⟨h3, h4⟩ | h3 <;> simp only [vb, cb] at * <;> omega
  exact ⟨h.rl.frame hF (hv 0 (by norm_num)), h.rr.frame hF (hv 1 (by norm_num)),
    h.deg.frame hF (hv 2 (by norm_num)), h.len.frame hF (hv 3 (by norm_num)),
    h.sc.frame hF (hv 4 (by norm_num)), h.hd.frame hF (hv 5 (by norm_num)),
    h.hu.frame hF (hv 6 (by norm_num)), h.rej.frame hF (hv 8 (by norm_num)),
    h.aa.frame hF (hv 9 (by norm_num)), h.bb.frame hF (hv 10 (by norm_num)),
    h.anc.frame hF (hv 11 (by norm_num)), h.rep.frame hF (hv 12 (by norm_num)),
    h.gsz.frame hF (hv 13 (by norm_num)), h.dlt.frame hF (hv 14 (by norm_num)),
    h.crd.frame hF (hv 15 (by norm_num)), h.clo.frame hF (hc 0 (by norm_num)),
    h.clen.frame hF (hc 1 (by norm_num)), h.cdep.frame hF (hc 2 (by norm_num)),
    h.cpar.frame hF (hc 3 (by norm_num)), h.wc.frame hF (hc 5 (by norm_num))⟩

set_option maxHeartbeats 1000000 in
theorem front_ok (P : Program) (hB : SpecB P) (hM : SpecM P) (hRank : SpecRank P)
    (hDeg : SpecDeg P) (hVert : SpecVert P) (hShift : SpecShift P) (hRound : SpecRound P)
    (hCells : SpecCells P) (hAnchor : SpecAnchor P) (hGroups : SpecGroups P) (hW : SpecW P)
    (hDP : SpecDP P)
    (lim : Limits) (d p q : ℕ) (hp : 0 < p) (hpq : p < q) (J : Rep ℤ n) (σ : State)
    (hin : InputAt σ.mem J p q)
    (hsp : tbl0 n (8 * bigM n) (bOf p q) + tableTotal (S0 J p q) (gam p q) ≤ lim.space)
    (hword : ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d + 1 + 4 * n + 64 ≤ lim.depth) :
    Ends lim P d mainFront σ (Tfront n p q) (fun σ' => StdLoc σ' n (8 * bigM n) (bOf p q) p q ∧
      StructMem σ'.mem n (8 * bigM n) (S0 J p q) p q ∧
      TablesMem σ'.mem n (8 * bigM n) (bOf p q) (S0 J p q) (gam p q)) := by
  obtain ⟨bB, hPB, sB⟩ := hB
  obtain ⟨bM, hPM, sM⟩ := hM
  obtain ⟨bRank, hPRank, sRank⟩ := hRank
  obtain ⟨bDeg, hPDeg, sDeg⟩ := hDeg
  obtain ⟨bVert, hPVert, sVert⟩ := hVert
  obtain ⟨bShift, hPShift, sShift⟩ := hShift
  obtain ⟨bRound, hPRound, sRound⟩ := hRound
  obtain ⟨bCells, hPCells, sCells⟩ := hCells
  obtain ⟨bAnchor, hPAnchor, sAnchor⟩ := hAnchor
  obtain ⟨bGroups, hPGroups, sGroups⟩ := hGroups
  obtain ⟨bW, hPW, sW⟩ := hW
  obtain ⟨bDP, hPDP, sDP⟩ := hDP
  obtain ⟨hn0, hp1, hq2, hl, hr⟩ := hin
  have hbp := bOf_props p q hp hpq
  have hθ := theta_props (rhoJ J) (bOf p q) (by omega)
  have hγ := gam_pos p q hp hpq
  have hdpf := dpFacts (S0 J p q) (by simp [S0]; omega) hθ.1 (gam p q) hγ.1 hγ.2
  have hok : Ok lim n (8 * bigM n) (bOf p q) p q (d + 1) :=
    ⟨rfl, hword, le_trans (Nat.le_add_right _ _) hsp, by omega, by omega, hbp.2.1, hp, hpq⟩
  have hsp0 := hok.hspace
  have hwN := hword
  push_cast at hwN
  have hN1 : (1:ℤ) ≤ (n:ℤ) + q + 2 := by omega
  have hN4 : ((n:ℤ) + q + 2) ≤ ((n:ℤ) + q + 2) ^ 4 := by
    have := one_le_pow₀ (n := 3) hN1
    calc ((n:ℤ) + q + 2) = ((n:ℤ) + q + 2) * 1 := by ring
      _ ≤ ((n:ℤ) + q + 2) * ((n:ℤ) + q + 2) ^ 3 := by gcongr
      _ = _ := by ring
  have hwsp : (4 * (lim.space : ℤ)) ≤ lim.word := by linarith
  have hpos : (0 : ℤ) < lim.space := by
    have : 0 < tbl0 n (8 * bigM n) (bOf p q) := by simp [tbl0, upB]
    exact_mod_cast lt_of_lt_of_le this hsp0
  have htb : (64 * bigM n : ℤ) ≤ lim.space := by
    have : 64 * bigM n ≤ tbl0 n (8 * bigM n) (bOf p q) := by simp [tbl0, upB]; omega
    exact_mod_cast le_trans this hsp0
  have hw1000 : ((1000 * q : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  have hw8n : ((8 * n + 8 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  unfold mainFront Tfront

  refine Ends.setG _ (by simp [Limits.Addr] <;> omega) (le_refl _) ?_
  intro l1 h1a h1o
  refine Ends.setG _ (by simp [Limits.Addr] <;> omega) (le_refl _) ?_
  intro l2 h2a h2o
  refine Ends.setG _ (by simp [Limits.Addr] <;> omega) (le_refl _) ?_
  intro l3 h3a h3o
  simp at h1a h2a h3a

  have e4 : ([v 3, v 4] : List Expr).map (·.val (⟨l3, σ.mem⟩ : State)) = [(p : ℤ), (q : ℤ)] := by
    simp [h3a, h3o 3 (by omega), h2a, hp1, hq2]
  refine Ends.callG (bOf p q * 20 + 30) _ (by simp) hPB (by omega) (le_refl _)
    (by rw [e4]; exact sB lim (d + 1) p q σ.mem hp hpq hw1000) ?_
  rintro l4 σ' ⟨hb4, hm4⟩ h4a h4o
  rw [hm4]

  have e5 : ([v 0] : List Expr).map (·.val (⟨l4, σ.mem⟩ : State)) = [(n : ℤ)] := by
    simp [h4o 0 (by omega), h3o 0 (by omega), h2o 0 (by omega), h1a, hn0]
  refine Ends.callG (20 * n + 30) _ (by simp) hPM (by omega) (le_refl _)
    (by rw [e5]; exact sM lim (d + 1) n σ.mem hw8n) ?_
  rintro l5 σ'' ⟨hM5, hm5⟩ h5a h5o
  rw [hm5]

  refine Ends.setG _ (by simp [h5a, hM5, abs_le] <;> omega) (le_refl _) ?_
  intro l6 h6a h6o
  dsimp only at h1o h2o h3o h4o h5o h6o h6a
  have hstd : StdLoc ⟨l6, σ.mem⟩ n (8 * bigM n) (bOf p q) p q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only
    · rw [h6o 0 (by omega), h5o 0 (by omega), h4o 0 (by omega), h3o 0 (by omega),
        h2o 0 (by omega), h1a, hn0]
    · rw [h6a]; simp [h5a, hM5]
    · rw [h6o 2 (by omega), h5o 2 (by omega), h4a, hb4]
    · rw [h6o 3 (by omega), h5o 3 (by omega), h4o 3 (by omega), h3o 3 (by omega), h2a, hp1]
    · rw [h6o 4 (by omega), h5o 4 (by omega), h4o 4 (by omega), h3a, hq2]
  clear h1a h1o h2a h2o h3a h3o h4a h4o h5a h5o h6a h6o e4 e5

  refine Ends.callG (300 * (n + 1) ^ 2) _ stdE_safe hPRank (by omega) (le_refl _)
    (by rw [hstd.args]; exact sRank lim (d + 1) n _ _ p q J σ.mem hok hl hr) ?_
  rintro l7 m7 ⟨RL, RR, F7⟩ h7a h7o
  have hstd7 := hstd.upd' (m := m7.mem) (by norm_num) h7o

  refine Ends.callG (300 * (n + 1) ^ 2) _ stdE_safe hPDeg (by omega) (le_refl _)
    (by rw [hstd7.args]; exact sDeg lim (d + 1) n _ _ p q (rhoJ J) m7.mem hok RL RR) ?_
  rintro l8 m8 ⟨SD, DEG, F8⟩ h8a h8o
  have hstd8 := hstd7.upd' (m := m8.mem) (by norm_num) h8o
  have RL := RL.frame F8 (by simp [vb]; omega)
  have RR := RR.frame F8 (by simp [vb]; omega)

  refine Ends.callG (300 * (n + 1) ^ 2) _ stdE_safe hPVert (by omega) (le_refl _)
    (by rw [hstd8.args]; exact sVert lim (d + 1) n _ _ p q (rhoJ J) m8.mem hok RL RR) ?_
  rintro l9 m9 ⟨LEN, SC, HD, HU, F9⟩ h9a h9o
  have hstd9 := hstd8.upd' (m := m9.mem) (by norm_num) h9o
  have RL := RL.frame F9 (by simp [vb]; omega)
  have RR := RR.frame F9 (by simp [vb]; omega)
  have DEG := DEG.frame F9 (by simp [vb]; omega)
  have h96 : (⟨l9, m9.mem⟩ : State).loc 6 = ((∑ v, (rhoJ J).graph.degree v : ℕ) : ℤ) := by
    simp only; rw [h9o 6 (by omega)]; simpa [h8a] using SD

  refine Ends.callG (3000 * (n + 1) ^ 2) _ (stdE1_safe 6) hPShift (by omega) (le_refl _)
    (by rw [hstd9.args1 6 _ h96]
        exact sShift lim (d + 1) n _ _ p q (rhoJ J) m9.mem hok RL RR DEG LEN SC HD HU) ?_
  rintro l10 m10 ⟨TH, RES, F10⟩ h10a h10o
  have hstd10 := hstd9.upd' (m := m10.mem) (by norm_num) h10o
  have RL := RL.frame F10 (by simp [vb]; omega)
  have RR := RR.frame F10 (by simp [vb]; omega)
  have DEG := DEG.frame F10 (by simp [vb]; omega)
  have LEN := LEN.frame F10 (by simp [vb]; omega)
  have SC := SC.frame F10 (by simp [vb]; omega)
  have HD := HD.frame F10 (by simp [vb]; omega)
  have HU := HU.frame F10 (by simp [vb]; omega)
  have h107 : (⟨l10, m10.mem⟩ : State).loc 7 = ((S0 J p q).θ : ℤ) := by
    simp only; rw [h10a, TH]; rfl

  refine Ends.callG (1000 * (n + 1) ^ 2) _ (stdE1_safe 7) hPRound (by omega) (le_refl _)
    (by rw [hstd10.args1 7 _ h107]
        exact sRound lim (d + 1) n _ _ p q (S0 J p q) m10.mem hok rfl hθ.1 RL RR LEN SC HD HU RES) ?_
  rintro l11 m11 ⟨REJ, AA, BB, F11⟩ h11a h11o
  have hstd11 := hstd10.upd' (m := m11.mem) (by norm_num) h11o
  have RL := RL.frame F11 (by simp [vb]; omega)
  have RR := RR.frame F11 (by simp [vb]; omega)
  have DEG := DEG.frame F11 (by simp [vb]; omega)
  have LEN := LEN.frame F11 (by simp [vb]; omega)
  have SC := SC.frame F11 (by simp [vb]; omega)
  have HD := HD.frame F11 (by simp [vb]; omega)
  have HU := HU.frame F11 (by simp [vb]; omega)

  refine Ends.callG (1000 * (n + 1) ^ 2) _ stdE_safe hPCells (by omega) (le_refl _)
    (by rw [hstd11.args]; exact sCells lim (d + 1) n _ _ p q m11.mem hok) ?_
  rintro l12 m12 ⟨CLO, CLEN, CDEP, CPAR, F12⟩ h12a h12o
  have hstd12 := hstd11.upd' (m := m12.mem) (by norm_num) h12o
  have RL := RL.frame F12 (by simp [vb, cb]; omega)
  have RR := RR.frame F12 (by simp [vb, cb]; omega)
  have DEG := DEG.frame F12 (by simp [vb, cb]; omega)
  have LEN := LEN.frame F12 (by simp [vb, cb]; omega)
  have SC := SC.frame F12 (by simp [vb, cb]; omega)
  have HD := HD.frame F12 (by simp [vb, cb]; omega)
  have HU := HU.frame F12 (by simp [vb, cb]; omega)
  have REJ := REJ.frame F12 (by simp [vb, cb]; omega)
  have AA := AA.frame F12 (by simp [vb, cb]; omega)
  have BB := BB.frame F12 (by simp [vb, cb]; omega)
  have h127 : (⟨l12, m12.mem⟩ : State).loc 7 = ((S0 J p q).θ : ℤ) := by
    simp only; rw [h12o 7 (by omega)]; simp only; rw [h11o 7 (by omega)]; exact h107

  refine Ends.callG (1000 * (n + 1) ^ 2) _ (stdE1_safe 7) hPAnchor (by omega) (le_refl _)
    (by rw [hstd12.args1 7 _ h127]
        exact sAnchor lim (d + 1) n _ _ p q (S0 J p q) m12.mem hok rfl hθ.1 RL RR LEN SC HD HU
          REJ AA BB CLO CLEN CDEP CPAR) ?_
  rintro l13 m13 ⟨ANC, F13⟩ h13a h13o
  have hstd13 := hstd12.upd' (m := m13.mem) (by norm_num) h13o
  have RL := RL.frame F13 (by simp [vb, cb]; omega)
  have RR := RR.frame F13 (by simp [vb, cb]; omega)
  have DEG := DEG.frame F13 (by simp [vb, cb]; omega)
  have LEN := LEN.frame F13 (by simp [vb, cb]; omega)
  have SC := SC.frame F13 (by simp [vb, cb]; omega)
  have HD := HD.frame F13 (by simp [vb, cb]; omega)
  have HU := HU.frame F13 (by simp [vb, cb]; omega)
  have REJ := REJ.frame F13 (by simp [vb, cb]; omega)
  have AA := AA.frame F13 (by simp [vb, cb]; omega)
  have BB := BB.frame F13 (by simp [vb, cb]; omega)
  have CLO := CLO.frame F13 (by simp [vb, cb]; omega)
  have CLEN := CLEN.frame F13 (by simp [vb, cb]; omega)
  have CDEP := CDEP.frame F13 (by simp [vb, cb]; omega)
  have CPAR := CPAR.frame F13 (by simp [vb, cb]; omega)

  refine Ends.callG (1000 * (n + 1) ^ 2) _ stdE_safe hPGroups (by omega) (le_refl _)
    (by rw [hstd13.args]
        exact sGroups lim (d + 1) n _ _ p q (S0 J p q) m13.mem hok rfl hθ.1 SC REJ AA BB ANC) ?_
  rintro l14 m14 ⟨REP, GSZ, DLT, CRD, F14⟩ h14a h14o
  have hstd14 := hstd13.upd' (m := m14.mem) (by norm_num) h14o
  have RL := RL.frame F14 (by simp [vb, cb]; omega)
  have RR := RR.frame F14 (by simp [vb, cb]; omega)
  have DEG := DEG.frame F14 (by simp [vb, cb]; omega)
  have LEN := LEN.frame F14 (by simp [vb, cb]; omega)
  have SC := SC.frame F14 (by simp [vb, cb]; omega)
  have HD := HD.frame F14 (by simp [vb, cb]; omega)
  have HU := HU.frame F14 (by simp [vb, cb]; omega)
  have REJ := REJ.frame F14 (by simp [vb, cb]; omega)
  have AA := AA.frame F14 (by simp [vb, cb]; omega)
  have BB := BB.frame F14 (by simp [vb, cb]; omega)
  have ANC := ANC.frame F14 (by simp [vb, cb]; omega)
  have CLO := CLO.frame F14 (by simp [vb, cb]; omega)
  have CLEN := CLEN.frame F14 (by simp [vb, cb]; omega)
  have CDEP := CDEP.frame F14 (by simp [vb, cb]; omega)
  have CPAR := CPAR.frame F14 (by simp [vb, cb]; omega)

  refine Ends.callG (1000 * (n + 1) ^ 2) _ stdE_safe hPW (by omega) (le_refl _)
    (by rw [hstd14.args]
        exact sW lim (d + 1) n _ _ p q (S0 J p q) m14.mem hok rfl hθ.1 REJ ANC) ?_
  rintro l15 m15 ⟨WC, F15⟩ h15a h15o
  have hstd15 := hstd14.upd' (m := m15.mem) (by norm_num) h15o
  have SM : StructMem m15.mem n (8 * bigM n) (S0 J p q) p q :=
    ⟨RL.frame F15 (by simp [vb, cb]; omega), RR.frame F15 (by simp [vb, cb]; omega), DEG.frame F15 (by simp [vb, cb]; omega), LEN.frame F15 (by simp [vb, cb]; omega), SC.frame F15 (by simp [vb, cb]; omega),
      HD.frame F15 (by simp [vb, cb]; omega), HU.frame F15 (by simp [vb, cb]; omega), REJ.frame F15 (by simp [vb, cb]; omega), AA.frame F15 (by simp [vb, cb]; omega), BB.frame F15 (by simp [vb, cb]; omega),
      ANC.frame F15 (by simp [vb, cb]; omega), REP.frame F15 (by simp [vb, cb]; omega), GSZ.frame F15 (by simp [vb, cb]; omega), DLT.frame F15 (by simp [vb, cb]; omega), CRD.frame F15 (by simp [vb, cb]; omega),
      CLO.frame F15 (by simp [vb, cb]; omega), CLEN.frame F15 (by simp [vb, cb]; omega), CDEP.frame F15 (by simp [vb, cb]; omega), CPAR.frame F15 (by simp [vb, cb]; omega), WC⟩

  refine Ends.callGL (costDP n (bOf p q) (gam p q)) stdE_safe hPDP (by omega) (le_refl _)
    (by rw [hstd15.args]
        exact sDP lim (d + 1) n _ _ p q (S0 J p q) m15.mem hok rfl hθ.1 hdpf hsp SM) ?_
  rintro l16 m16 ⟨TM, F16⟩ h16a h16o
  refine ⟨hstd15.upd' (by norm_num) h16o, SM.frame F16 ?_, TM⟩
  simp [vb, cb, upB, tbl0]
  omega

end IntervalMaxCutEPTAS.Impl
end


