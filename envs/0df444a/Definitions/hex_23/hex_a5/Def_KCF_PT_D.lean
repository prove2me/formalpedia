-- Prove2me | Definitions.hex_23.hex_a5.Def_KCF_PT_D
-- name    : KCF_PT_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:23:31.636982+00:00
-- url     : https://prove2.me/theorems/23a5f11c-ed9a-5e8c-8e1b-120d0ad22c1e
-- title:
--   Top-level probabilistic specification
-- statement:
--   From an expectation triple for a whole program that starts on the input encoding and ends with an output buffer, conclude that the compiled program runs within the coin budget $B$ on every coin string and that its success probability $\mathrm{coinFrac}$ for a property Good is at least the initial potential.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_5c.hex_22.Def_KCF_PT_C

open Classical

namespace KColoringFaster.RAM
open CongruencyTU

def mainP (c : Code) : Code := .seq (.seq prologue (Code.ofList xfer)) (.seq c emit)

theorem proxfer_ht (x : List ℤ) (W : ℕ) (hx : 1 ≤ x.length)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W) :
    HT W (.seq prologue (Code.ofList xfer)) (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r)
      (PreS x) (proCost x.length + 3) := by
  have hp := prologue_ht x (2 ^ (bitSize x + 8)) W hx (bound_M x) hM
  have hxf : HT W (Code.ofList xfer) (ProDone x) (PreS x) 3 := by
    apply HT.of_forall
    rintro r0 ⟨h10, h11, h12, hin, hz⟩
    have hb := HT.ops W xfer r0 (by simp [xfer, HT.isDet, isBasic])
      (by simp only [xfer, stepsOK_cons, stepsOK_nil, and_true]
          exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
            StepsOK.auto W _ _ (by simp)⟩)
    refine hb.post ?_
    rintro r rfl
    have hinB : inBase x.length = 16 * x.length + 64 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
    · intro j hj
      simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hin j hj
    · intro a ha
      simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hz a ha
  exact hp.seq hxf

noncomputable def goodPot (W : ℕ) (Good : List ℤ → Prop) (r : ℕ → ℤ) : ℝ :=
  if ∃ out, PostS W out r ∧ Good out then 1 else 0

theorem PostS.of_A16 {W : ℕ} {out : List ℤ} {σ r : ℕ → ℤ} (h : PostS W out σ) (hA : A16 σ r) :
    PostS W out r := by
  obtain ⟨B, h19, hB, h16, hW, hBl, hbuf⟩ := h
  exact ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl],
    fun i hi => by rw [← hA (B + 1 + i) (by omega), hbuf i hi]⟩

theorem PostS.unique {W : ℕ} {o1 o2 : List ℤ} {r : ℕ → ℤ} (h1 : PostS W o1 r)
    (h2 : PostS W o2 r) : o1 = o2 := by
  obtain ⟨B1, a19, _, _, _, aBl, abuf⟩ := h1
  obtain ⟨B2, b19, _, _, _, bBl, bbuf⟩ := h2
  have eB : B1 = B2 := by have := a19.symm.trans b19; omega
  subst eB
  have el : o1.length = o2.length := by have := aBl.symm.trans bBl; omega
  apply List.ext_getElem el
  intro i h1 h2
  have := (abuf i h1).symm.trans (bbuf i h2)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem goodPot_inv16 (W : ℕ) (Good : List ℤ → Prop) : Inv16 (goodPot W Good) := by
  intro r r' hA
  unfold goodPot
  congr 1
  apply propext
  constructor
  · rintro ⟨o, h, g⟩; exact ⟨o, h.of_A16 hA, g⟩
  · rintro ⟨o, h, g⟩; exact ⟨o, h.of_A16 hA.symm, g⟩

theorem top_PT (S : PS) (x : List ℤ) (W K T Lout B : ℕ) (Good : List ℤ → Prop) (g : ℝ)
    (q : Polynomial ℕ) (hx : 1 ≤ x.length) (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : PSHT W S (PreS x) (fun σ => ∃ out : List ℤ, out.length ≤ Lout ∧ PostS W out σ)
      (goodPot W Good) (fun _ => g) K T)
    (hB : proCost x.length + 3 + T + emCost Lout ≤ B) (hKB : K ≤ B)
    (hIW : bitSize x ≤ W) (hq : W ≤ q.eval (bitSize x)) :
    ListBootstrap.AllRunsBounded ((mainP S.code).compile 0) q x B ∧
      g ≤ ListBootstrap.coinFrac ((mainP S.code).compile 0) x B Good := by
  have hpx := proxfer_ht x W hx hM
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m1, e1, hpre1, k1, c1⟩ := hpx (fun _ => false) (initMS x) hpre
  have c1' : m1.coinsRead = 0 := by rw [c1]; rfl
  have k1' : m1.cost ≤ proCost x.length + 3 := by have : (initMS x).cost = 0 := rfl; omega
  have hE1 : ∀ c, Exec W c (.seq prologue (Code.ofList xfer)) (initMS x) m1 :=
    fun c => e1.coins c (fun j _ h2 => by omega)
  obtain ⟨hS1, hS2⟩ := hS m1 ⟨m1.reg, hpre1, fun _ _ => rfl⟩
  let F2 : (ℕ → Bool) → MS := fun c => Classical.choose (hS1 c)
  have hF2 : ∀ c, Exec W c S.code m1 (F2 c) ∧
      Lift (fun σ => ∃ out : List ℤ, out.length ≤ Lout ∧ PostS W out σ) (F2 c).reg ∧
      (F2 c).cost ≤ m1.cost + T ∧ (F2 c).coinsRead ≤ m1.coinsRead + K :=
    fun c => Classical.choose_spec (hS1 c)
  have run_fact : ∀ c, ∃ out, PostS W out (F2 c).reg ∧
      RunBounded ((mainP S.code).compile 0) noOracle c x B q 0 ∧
      outputAfter ((mainP S.code).compile 0) noOracle c x B = out := by
    intro c
    obtain ⟨e2, ⟨σ', ⟨out, hlen, hpost⟩, hA⟩, k2, _⟩ := hF2 c
    have hpost' := hpost.of_A16 hA
    obtain ⟨m3, e3, hem, k3, _⟩ := emit_ht out W c (F2 c) hpost'
    have hemc : emCost out.length ≤ emCost Lout := by unfold emCost; omega
    obtain ⟨hrun, hout⟩ := exec_top (a := mainP S.code)
      (.seq _ _ _ _ _ (hE1 c) (.seq _ _ _ _ _ e2 e3)) noOracle B q 0 hIW hq (by omega)
    refine ⟨out, hpost', hrun, ?_⟩
    rw [hout]
    simp only [outputOf, MS.toSt]
    exact readBlock_of_emPost _ _ hem
  refine ⟨fun c' => by obtain ⟨_, _, h, _⟩ := run_fact (extendCoins c'); exact h, ?_⟩
  rw [ListBootstrap.coinFrac_eq_pr]
  have h1 := hS2 F2 fun c => (hF2 c).1
  have h2 := ex_run_len (fun c => (hF2 c).1) (m1.coinsRead + K) B (fun c => (hF2 c).2.2.2)
    (by omega) (fun m => goodPot W Good m.reg)
  rw [← h2] at h1
  refine h1.trans (ex_mono fun c => ?_)
  obtain ⟨out, hpost, _, hout⟩ := run_fact (extendCoins c)
  unfold goodPot
  split_ifs with hg hg'
  · exact le_rfl
  · exfalso
    obtain ⟨o, ho, hgo⟩ := hg
    rw [ho.unique hpost] at hgo
    exact hg' (by show Good _; rw [hout]; exact hgo)
  · norm_num
  · exact le_rfl

end KColoringFaster.RAM


