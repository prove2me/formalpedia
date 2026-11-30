-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.terminal_machine_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:22:22.13277+00:00
-- url     : https://prove2.me/submissions/8f9a6365-cb9a-4bc9-9108-675cacbbe88f

import Definitions.hex_bf.hex_f2.Def_CCT_TM_MAINB
import Definitions.hex_30.hex_27.Def_CCT_TM_TREE
import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE
import Definitions.hex_7b.hex_c8.Def_CCT_TM_SORT
import Definitions.hex_d6.hex_24.Def_CCT_TM_MATH
import Definitions.hex_85.hex_88.Def_CCT_TM_SCCB
import Definitions.hex_4b.hex_af.Def_CCT_TM_GREEDYB
import Definitions.hex_30.hex_b8.Def_CCT_TM_FINAL
import Definitions.hex_3d.hex_df.Def_CCT_TM_ROUNDB

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem tm_bcard_id (n x : ℕ) (hx : x < n) : bcard n (fun v => v) x = 1 := by
  unfold bcard
  rw [Finset.filter_eq' (Finset.range n) x, if_pos (Finset.mem_range.2 hx)]
  rfl

theorem tm_cost_le (n m d sz : ℕ) (hd : 1 ≤ d) :
    preCost n m + (d * (20000 * (n + m + 1) + 105) + 5 +
      (10000 * (n + m + 1) * (sz + 1) + (5000 * (n + 1) + (n * (300 + 7) + 10 + 0)))) ≤
    1000000 * d * (n + m + 1) * (sz + 1) := by
  unfold preCost
  have h1 : (n + m + 1) * 1 ≤ (n + m + 1) * (sz + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : d * (n + m + 1) * 1 ≤ d * (n + m + 1) * (sz + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (n + m + 1) * (sz + 1) * 1 ≤ (n + m + 1) * (sz + 1) * d := Nat.mul_le_mul_left _ hd
  nlinarith

theorem tm_out_iff {A B C D : Prop} {i1 : Decidable (A ∨ B)} {i2 : Decidable C}
    {i3 : Decidable ((if A ∨ B then (1:ℤ) else 0) = 1 ∨ (if C then (1:ℤ) else 0) = 1 ∧ D)}
    {i4 : Decidable (A ∨ B ∨ C ∧ D)} :
    (if (if A ∨ B then (1:ℤ) else 0) = 1 ∨ (if C then (1:ℤ) else 0) = 1 ∧ D then (1:ℤ) else 0) =
      if A ∨ B ∨ C ∧ D then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  by_cases hab : A ∨ B <;> by_cases hc : C <;> simp only [hab, hc, if_true, if_false] <;> tauto

set_option maxHeartbeats 8000000 in
theorem tm_main (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (round fin : HS)
    (tree : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS)
    (hcsr : CSRSpec csr) (hround : RoundSpec round) (hfin : FinalSpecX fin) (htree : TreeSpec' tree)
    (hGA : GuideAcyclic) (hRL : RunLegal) : MainOK (tmProg csr round fin tree) := by
  intro K G r d L b t hTP hR
  have hTP' := hTP
  obtain ⟨hV, hprep, hd1, hdn, hL, ht1, _⟩ := hTP'
  have hn2 : 2 ≤ G.n := hV.1
  have hrn : r < G.n := by
    have := hprep.2.1
    simpa [IntegerInput.network] using this
  have RF := tm_room_facts K G r d L b t hR
  unfold tmProg
  refine (IRuns.seqs_append (tmPre csr) _ _ (preCost G.n G.arcs.length)
    (d * (20000 * (G.n + G.arcs.length + 1) + 105) + 5 +
      (10000 * (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length) + 1) +
        (5000 * (G.n + 1) + (G.n * (300 + 7) + 10 + 0)))) _ _
    (pre_ok csr hcsr K G r d L b t hTP hR) ?_).mono (tm_cost_le _ _ _ _ hd1) (fun B h => h)
  rintro B0 ⟨hP0, -, hrc0, hgo0, hinit⟩
  have hI0 : LoopInv B0 G.n G.arcs.length d L.num.toNat L.den (aTl G) (aHd G) (aCp G) 0
      (fun _ v => v) := by
    refine ⟨⟨fun v _ => rfl, fun j _ v hv => ⟨hv, rfl⟩, fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun j _ hj => absurd hj (by omega)⟩, by rw [hrc0]; rfl, fun v hv => (hinit v hv).1,
      fun x hx _ => by rw [(hinit x hx).2.1, tm_bcard_id _ _ hx]; rfl,
      Or.inl ⟨hgo0, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩
  refine IRuns.seqs_cons (tm_loop_runs round hround B0 (fun _ v => v) hP0 hI0 hgo0
    ⟨RF.round1, RF.round2⟩ hd1 (by omega) RF.loop) ?_
  rintro B1 ⟨hP1, R, ps, hI1, hgo1⟩
  obtain ⟨hR1, hstop⟩ : 1 ≤ R ∧ (newSrc G.n G.arcs.length (aTl G) (aHd G) (aCp G)
      (thrOf L.num.toNat L.den d) (ps (R - 1))).card ≤ G.n / d := by
    rcases hI1.go with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · rw [hgo1] at h1; norm_num at h1
    · exact ⟨h2, h3⟩
  obtain ⟨hPO, ⟨NR, hNR, hNRm, hrec, hnn⟩, hflag⟩ := hI1.last hR1
  have hM : MergeMap G.n G.arcs.length (aTl G) (aHd G) (aCp G) (thrOf L.num.toNat L.den d)
      (ps (R - 1)) (ps R) := by
    have := hI1.hist.merge (R - 1) (by omega)
    rwa [Nat.sub_add_cancel hR1] at this
  refine IRuns.seqs_cons (hfin K G.n G.arcs.length d L.num.toNat L.den r (aTl G) (aHd G) (aCp G) B1
    (ps (R - 1)) (ps R) NR hP1.arcs ⟨RF.round1, RF.round2⟩ RF.sort hdn hd1 hn2 hP1.vr hrn
    (hI1.hist.rep (R - 1) (by omega)) (hI1.hist.rep R le_rfl) hM hPO hI1.part hNR hNRm hrec hnn hflag) ?_
  rintro B2 ⟨hF2, hgp2, tl, gl, htails, hgreedy, hfinals, hpr⟩
  have hP2 : Persist B2 G.n G.arcs.length r d t L.num.toNat L.den (aTl G) (aHd G) (aCp G) b :=
    tm_persist_of_Fr (by decide) (by decide) hF2 hP1
  have hrun : TRunOK G r d L G.n G.arcs.length (aTl G) (aHd G) (aCp G) R ps (B2.a aGP) tl gl := by
    refine ⟨rfl, rfl, fun j _ => rfl, hprep, hd1, hdn, hL, hR1, hI1.hist.ps0, hI1.hist.rep,
      hI1.hist.merge, hI1.hist.cont, hstop, fun i hi => ?_, fun x hx => ?_, hgreedy, hfinals⟩
    · refine tm_join_congr (hI1.hist.joins i hi) (fun x hx hx' => ?_)
      exact hgp2 x hx.1 (tm_merged_stays ps R hI1.hist.merge hx.1 i (by omega) hx' R (by omega) le_rfl)
    · refine htails x ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hx.1.1, hx⟩
  obtain ⟨dep, hdep⟩ := hGA G r d L G.n G.arcs.length (aTl G) (aHd G) (aCp G) R ps (B2.a aGP) tl gl hrun
  have hpar : ∀ v < G.n, B2.a aGP v = (((B2.a aGP v).toNat : ℕ) : ℤ) ∧ (B2.a aGP v).toNat ≤ G.n ∧
      ((B2.a aGP v).toNat < G.n → dep (B2.a aGP v).toNat < dep v) := by
    intro v hv
    obtain ⟨h0, h1, h2⟩ := hdep v hv
    exact ⟨(Int.toNat_of_nonneg h0).symm, h1, h2⟩
  refine IRuns.seqs_cons (htree K aGP aB aX1 aQS aQA aRS aRA aComp vT (by decide) (by decide) B2 G.n t
    (fun v => (B2.a aGP v).toNat) b dep hP2.arcs.vn hP2.arcs.vnp1 hP2.vt hP2.arcs.vone hpar hP2.mass
    RF.tree1 RF.tree2 RF.tree3) ?_
  rintro B3 ⟨hF3, ret, hret, hmk⟩
  have hP3 : Persist B3 G.n G.arcs.length r d t L.num.toNat L.den (aTl G) (aHd G) (aCp G) b :=
    tm_persist_of_Fr (by decide) (by decide) hF3 hP2
  have hpr3 : B3.a aPr = B2.a aPr := hF3.2.1 aPr (by decide)
  obtain ⟨c, hlegal, hterm⟩ := hRL G r d L b t G.n G.arcs.length (aTl G) (aHd G) (aCp G) R ps (B2.a aGP)
    tl gl ret hrun ht1 hret
  have hpr01 : ∀ v < G.n, B3.a aPr v = 0 ∨ B3.a aPr v = 1 := by
    intro v hv; rw [hpr3, hpr v hv]; split_ifs <;> simp
  have hx101 : ∀ v < G.n, B3.a aX1 v = 0 ∨ B3.a aX1 v = 1 := by
    intro v hv; rw [hmk v hv]; split_ifs <;> simp
  refine IRuns.seqs_cons (c2 := 0) (tm_output_runs B3 G.n r (7 + 3 * G.arcs.length + G.n) hP3.arcs.vn
    hP3.arcs.vone hP3.vr hP3.vl hpr01 hx101 RF.out) ?_
  intro B4 hB4
  refine (IRuns.seqs_nil B4).mono le_rfl (fun B e => ?_)
  subst e
  refine ⟨c, hlegal, fun v hv => ?_⟩
  rw [terminalWords_length, hB4 v hv, hterm]
  unfold outVal
  rw [hpr3, hpr v hv, hmk v hv]
  simp only [Finset.mem_filter, Finset.mem_range, hv, true_and]
  exact tm_out_iff

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem ft_greedy_mem (V : Finset ℕ) : ∀ (l : List ℕ) (groups : List (Finset ℕ)),
    Greedy V groups l → ∀ v ∈ l, v ∈ V
  | [], _, _, v, hv => by simp at hv
  | w :: rest, groups, h, v, hv => by
    obtain ⟨hw, -, -, hr⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact hw
    · exact ft_greedy_mem V rest _ hr v hv'

theorem ft_terminals_sub (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hc : LegalConstruction G.network r d L b t c) :
    c.terminals G.network r ((L : ℝ) / (4 * d)) b t ⊆ Finset.range G.n := by
  classical
  obtain ⟨h1, -, hpart, hmerge, -, -, hrep, -, -, -, -, hgr, -⟩ := hc
  have hV : G.network.vertices = Finset.range G.n := rfl
  intro v hv
  simp only [Construction.terminals, Finset.mem_union, Construction.earlyProbes, Finset.mem_image,
    Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, Construction.marks, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hv
  rcases hv with (⟨C, ⟨hC, -⟩, rfl⟩ | ⟨hg, -⟩) | ⟨⟨hv1 | hv1, -⟩, hne⟩
  · unfold newSources at hC
    rw [Finset.mem_filter] at hC
    have e : c.rounds - 1 + 1 = c.rounds := by omega
    have hC' : C ∈ c.partitions c.rounds := by
      rw [← e, hmerge (c.rounds - 1) (by omega)]; exact hC.1
    rw [← hV]
    exact ((hpart c.rounds le_rfl).1 C hC').2 (hrep c.rounds le_rfl C hC')
  · rw [← hV]; exact ft_greedy_mem _ _ _ hgr v hg
  · exact absurd hv1 hne.2
  · rw [← hV]; exact hv1

theorem ft_words_bound (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (hG : G.Valid) :
    ∀ x ∈ terminalWords G r d L b t, |x| ≤ (mainQ G r d L b t : ℤ) := by
  intro x hx
  have hcap : ∀ e ∈ G.arcs, e.capacity ≤ (G.arcs.map (fun e => e.capacity)).sum := fun e he =>
    List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  have hb : ∀ v < G.n, b v ≤ ∑ v ∈ Finset.range G.n, b v := fun v hv =>
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hv)
  have key : ∀ y : ℕ, y ≤ mainQ G r d L b t → |(y : ℤ)| ≤ (mainQ G r d L b t : ℤ) := fun y hy => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hy
  simp only [terminalWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, arcWords, List.mem_flatMap] at hx
  rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨e, he, hx⟩) | ⟨v, hv, rfl⟩
  · exact key _ (by unfold mainQ; omega)
  · exact key _ (by unfold mainQ; omega)
  · exact key _ (by unfold mainQ; omega)
  · exact key _ (by unfold mainQ; omega)
  · exact key _ (by unfold mainQ; omega)
  · rw [Int.abs_eq_natAbs]; exact_mod_cast (show L.num.natAbs ≤ mainQ G r d L b t by unfold mainQ; omega)
  · exact key _ (by unfold mainQ; omega)
  · have h1 := hG.2 e he
    have h2 := hcap e he
    rcases hx with rfl | rfl | rfl
    · exact key _ (by unfold mainQ; omega)
    · exact key _ (by unfold mainQ; omega)
    · exact key _ (by unfold mainQ; omega)
  · have h1 := hb v hv
    exact key _ (by unfold mainQ; omega)

theorem ft_Q_le (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t p q h : ℕ)
    (hT : TerminalParameters G r d L b t) (hN : NumericClass G L b t p q h) :
    mainQ G r d L b t ≤ 10 * G.n ^ (p + q + h + 1) := by
  obtain ⟨hV, hP, hd1, hdn, -, -, -⟩ := hT
  obtain ⟨⟨hm, hc⟩, ht, hmass, hnum, hden⟩ := hN
  have hn1 : 1 ≤ G.n := by have := hV.1; omega
  have hr : r < G.n := by
    have := hP.2.1
    simpa [IntegerInput.network] using this
  set E := p + q + h + 1
  have mono : ∀ a, a ≤ E → G.n ^ a ≤ G.n ^ E := fun a ha => Nat.pow_le_pow_right hn1 ha
  have hnE : G.n ≤ G.n ^ E := by simpa using mono 1 (by omega)
  have hhE := mono h (by omega)
  have hcap : (G.arcs.map (fun e => e.capacity)).sum ≤ G.n ^ E := by
    have := List.sum_le_card_nsmul (G.arcs.map (fun e => e.capacity)) (G.n ^ q)
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hc e he)
    simp only [List.length_map, smul_eq_mul] at this
    calc _ ≤ G.arcs.length * G.n ^ q := this
      _ ≤ G.n ^ p * G.n ^ q := Nat.mul_le_mul_right _ hm
      _ = G.n ^ (p + q) := (pow_add _ _ _).symm
      _ ≤ G.n ^ E := mono _ (by omega)
  have hbs : (∑ v ∈ Finset.range G.n, b v) ≤ G.n ^ h := hmass
  have h1E : 1 ≤ G.n ^ E := Nat.one_le_pow _ _ (by omega)
  have hmE := mono p (by omega)
  unfold mainQ
  omega

theorem ft_room (n Q E W : ℕ) (hn : 1 ≤ n) (hQ : Q ≤ 10 * n ^ E)
    (hW : (3 * E + 22) * (Nat.log2 n + 1) ≤ W) : 1000 * Q ^ 3 ≤ 2 ^ (W - 1) - 1 := by
  set l := Nat.log2 n
  have hnl : n < 2 ^ (l + 1) := Nat.lt_log2_self
  have h1 : n ^ E ≤ 2 ^ ((l + 1) * E) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hnl.le _
  have h2 : Q ^ 3 ≤ 1000 * 2 ^ ((l + 1) * E * 3) := by
    calc Q ^ 3 ≤ (10 * n ^ E) ^ 3 := Nat.pow_le_pow_left hQ _
      _ = 1000 * (n ^ E) ^ 3 := by ring
      _ ≤ 1000 * (2 ^ ((l + 1) * E)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 1000 * 2 ^ ((l + 1) * E * 3) := by rw [← pow_mul]
  have h3 : (l + 1) * E * 3 + 20 + 2 ≤ W := by nlinarith
  have h4 : 2 ^ ((l + 1) * E * 3 + 20) * 2 ≤ 2 ^ (W - 1) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 1000 * Q ^ 3 ≤ 2 ^ ((l + 1) * E * 3 + 20) := by
    calc 1000 * Q ^ 3 ≤ 1000 * (1000 * 2 ^ ((l + 1) * E * 3)) := Nat.mul_le_mul_left _ h2
      _ ≤ 2 ^ 20 * 2 ^ ((l + 1) * E * 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ ((l + 1) * E * 3 + 20) := by rw [pow_add, mul_comm]
  have h6 : 1 ≤ 2 ^ ((l + 1) * E * 3 + 20) := Nat.one_le_two_pow
  omega

theorem ft_size_log (x : ℕ) (hx : 2 ≤ x) : ((Nat.size x : ℕ) + 1 : ℝ) ≤ 3 * Real.log (2 + x) := by
  set k := Nat.log 2 x
  have hs : Nat.size x ≤ k + 1 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) x)
  have hpk : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hl2 := Real.log_two_gt_d9
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have a1 : (k : ℝ) * Real.log 2 ≤ Real.log (2 + x) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have : ((2 ^ k : ℕ) : ℝ) ≤ x := by exact_mod_cast hpk
    push_cast at this; linarith
  have a2 : 2 * Real.log 2 ≤ Real.log (2 + x) := by
    have e2 : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
    rw [e2]
    apply Real.log_le_log (by positivity)
    norm_num; linarith
  have hsr : (Nat.size x : ℝ) ≤ k + 1 := by exact_mod_cast hs
  have a3 : ((k : ℝ) + 2) * Real.log 2 ≤ 2 * Real.log (2 + x) := by nlinarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hL0 : 0 ≤ Real.log (2 + x) := by linarith
  nlinarith

theorem ft_ofInt_one (W : ℕ) (hW : 2 ≤ W) : (BitVec.ofInt W 1).toNat = 1 := by
  rw [BitVec.toNat_ofInt]
  have h4 : (4 : ℕ) ≤ 2 ^ W := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have : (1 : ℤ) % ((2 ^ W : ℕ) : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  rw [this]; rfl

theorem ft_ofInt_zero (W : ℕ) : (BitVec.ofInt W 0).toNat = 0 := by
  rw [BitVec.toNat_ofInt]; simp

theorem ft_words_length (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) :
    (terminalWords G r d L b t).length = 7 + 3 * G.arcs.length + G.n := by
  have : ∀ xs : List IntegerArc, (arcWords xs).length = 3 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [arcWords, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      rw [ih]; ring
  simp only [terminalWords, List.length_append, List.length_cons, List.length_nil, this,
    List.length_map, List.length_range]

theorem ft_terminalTime (prog : HS) (h : MainOK prog) :
    TerminalTime (plainOf (Stmt.prog hcfg prog.compile)) := by
  intro p q hh
  refine ⟨3 * (p + q + hh + 1) + 22, 20000000, 1, by omega, by norm_num, ?_⟩
  intro G r d L b t hT hN W hW
  have hn2 : 2 ≤ G.n := hT.1.1
  have hd1 : 1 ≤ d := hT.2.2.1
  have hW22 : 22 ≤ W := by
    have : 3 * (p + q + hh + 1) + 22 ≤ (3 * (p + q + hh + 1) + 22) * (Nat.log2 G.n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hQ := ft_Q_le G r d L b t p q hh hT hN
  have hroom : MainRoom (2 ^ (W - 1) - 1) G r d L b t := ft_room G.n _ _ W (by omega) hQ hW
  obtain ⟨tt, A', E, ⟨c, hc, hout⟩, htt⟩ := h _ G r d L b t hT hroom
  have hKlt : 2 ^ (W - 1) - 1 < 2 ^ (W - 1) := by
    have := Nat.one_le_two_pow (n := W - 1); omega
  have hb : ∀ i, |(terminalWords G r d L b t).getD i 0| ≤ ((2 ^ (W - 1) - 1 : ℕ) : ℤ) := by
    intro i
    have hQK : mainQ G r d L b t ≤ 2 ^ (W - 1) - 1 := by
      have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (mainQ G r d L b t)
      unfold MainRoom at hroom; omega
    rcases lt_or_ge i (terminalWords G r d L b t).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact (ft_words_bound G r d L b t hT.1 _ (List.getElem_mem hi)).trans (by exact_mod_cast hQK)
    · rw [List.getD_eq_default _ _ hi]; simp; exact_mod_cast (Nat.one_le_two_pow (n := W - 1))
  obtain ⟨m', hex, hm'⟩ := plain_run_of_iexec hKlt (by omega) prog _ hb E
  have hlen := ft_words_length G r d L b t
  have hsub := ft_terminals_sub G r d L b t c hc
  refine ⟨tt + 1 + (terminalWords G r d L b t).length + G.n, ?_, tt + 1, m', c, hex, hc, ?_, ?_, rfl⟩
  ·
    set S := Nat.size (G.n + G.arcs.length) + 1 with hSdef
    set X := d * (G.n + G.arcs.length + 1) * S with hXdef
    have hcost : MainCost G d = 1000000 * X := by
      unfold MainCost; rw [hXdef, hSdef]; ring
    have hXge : G.n + G.arcs.length + 1 ≤ X := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hd1 (le_refl (G.n + G.arcs.length + 1)))
        (show 1 ≤ S by omega)
      simpa [hXdef] using this
    have hnat : tt + 1 + (terminalWords G r d L b t).length + G.n ≤ 1000020 * X := by
      rw [hlen]; omega
    have hSr : (S : ℝ) ≤ 3 * Real.log (2 + ((G.n + G.arcs.length : ℕ) : ℝ)) := by
      have := ft_size_log (G.n + G.arcs.length) (by omega)
      rw [hSdef]; push_cast at this ⊢; linarith
    have hlogpos : 0 ≤ Real.log (2 + ((G.n + G.arcs.length : ℕ) : ℝ)) :=
      Real.log_nonneg (by have : (0:ℝ) ≤ ((G.n + G.arcs.length : ℕ) : ℝ) := by positivity
                          linarith)
    have hnm : ((G.n + G.arcs.length + 1 : ℕ) : ℝ) ≤ 2 * ((G.n + G.arcs.length : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((G.n + G.arcs.length : ℕ) : ℝ) := by
        have : 1 ≤ G.n + G.arcs.length := by omega
        exact_mod_cast this
      push_cast at this ⊢; linarith
    have hXr : (X : ℝ) ≤ d * (2 * ((G.n + G.arcs.length : ℕ) : ℝ)) *
        (3 * Real.log (2 + ((G.n + G.arcs.length : ℕ) : ℝ))) := by
      rw [hXdef]; push_cast
      have hd0 : (0 : ℝ) ≤ d := by positivity
      have hS0 : (0 : ℝ) ≤ S := by positivity
      have := hnm; push_cast at this
      gcongr
      · push_cast at hSr; exact hSr
    have hpl : polylog G.n G.arcs.length 1 = Real.log (2 + ((G.n + G.arcs.length : ℕ) : ℝ)) := by
      unfold polylog; push_cast; rw [pow_one, add_assoc]
    rw [hpl]
    have hcast : ((tt + 1 + (terminalWords G r d L b t).length + G.n : ℕ) : ℝ) ≤ 1000020 * (X : ℝ) := by
      exact_mod_cast hnat
    have hprod : (0 : ℝ) ≤ d * ((G.n + G.arcs.length : ℕ) : ℝ) *
        Real.log (2 + ((G.n + G.arcs.length : ℕ) : ℝ)) := by positivity
    nlinarith
  · intro v hv
    rw [hm', hout v hv]
    split_ifs
    · rw [ft_ofInt_one W (by omega)]
    · rw [ft_ofInt_zero]; omega
  · ext v
    simp only [wordShore, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, h1⟩
      rw [hm', hout v hv] at h1
      by_contra hmem
      rw [if_neg hmem, ft_ofInt_zero] at h1
      exact absurd h1 (by norm_num)
    · intro hmem
      have hv : v < G.n := Finset.mem_range.1 (hsub hmem)
      refine ⟨hv, ?_⟩
      rw [hm', hout v hv, if_pos hmem, ft_ofInt_one W (by omega)]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem solution : ∃ P : List TrulySubcubicAPSP.Instr, ChenCapacityTerminals.Exact.TerminalTime P :=
  ⟨_, ft_terminalTime _ (tm_main csrProg (roundProg csrProg sccProg) (finalProg csrProg sortProg greedyProg)
    (treeProg csrProg) csr_ok (round_ok csrProg sccProg csr_ok scc_ok)
    (final_ok' csrProg sortProg greedyProg csr_ok sort_ok greedy_ok) (tree_ok csrProg csr_ok)
    mt_acyclic mt_legal)⟩

end
