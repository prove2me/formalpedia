-- Prove2me | Definitions.hex_83.hex_52.Def_HRC_IMPL7
-- name    : HRC_IMPL7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:56:27.288724+00:00
-- url     : https://prove2.me/theorems/8352c064-0f7f-45af-aae3-b35be330f220
-- title:
--   Hypergraph recovery library, part IMPL7 (IMPL)
-- statement:
--   Part `HRC_IMPL7` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FC.Div`: IMPL-FC / Div — binary division, `clog₂`, powers, `TP → PL`
--
--   - `Solutions.IMPL.FLOW.Cert4`: IMPL-FLOW certificates, part 4: backward path (`backPathI`) and `augment`
--
--   - `Solutions.IMPL.FLOW.Cert5`: IMPL-FLOW certificates, part 5: augmentation rounds, the augmentation loop, `capFlowL`
--
--   - `Solutions.IMPL.FLOW.Cert6`: IMPL-FLOW certificates, part 6: the augmentation loop and `capFlowL`
--
--   - `Solutions.IMPL.FLOW.ClassCert`: IMPL-FLOW certificates for the list-level `classesKL` / `bigClassesKL`
--
--   - `Solutions.IMPL.VO.Defs`: IMPL-VO / Defs — first-order raw versions of VER's verifier (values `< pm p`) and transfer
--
--   - `Solutions.IMPL.VO.ORaw`: IMPL-VO / ORaw — first-order raw form of ORC's query (`orcQueryR`) and transfer
--
--   - `Solutions.IMPL.VO.GOdd`: IMPL-VO / GOdd — raw odd-characteristic fragment functional and ORC's `orcG`
--
--   - `Solutions.IMPL.GF.Tower`: IMPL/GF/Tower — certificates for the tower maps `gfEmb`, `gfCoord`
--
--   - `Solutions.IMPL.LA.GaussCert2`: IMPL/LA/GaussCert2 — certificate for Gaussian elimination
--
--   - `Solutions.IMPL.LA.GaussCert3`: IMPL/LA/GaussCert3 — `rGauss_inO`: Gaussian elimination is `PL Φ`, `Φ = w·(m+1)(L+1)`
--
--   - `Solutions.IMPL.SYN.PadeCert`: IMPL/SYN/PadeCert — machine certificates for `rPadeLam`, `rPadeOmega`, `rPadeCoef`
--
--   - `Solutions.IMPL.SYN.TrCertA`: IMPL/SYN/TrCertA — certificates for the trace-splitting pieces
--
--   It builds on the parts `HRC_IMPL4`, `HRC_IMPL5`, `HRC_ORC2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_3a.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Division
import Definitions.hex_32.hex_cb.Def_HRC_IMPL4
import Definitions.hex_53.hex_48.Def_HRC_IMPL5
import Definitions.hex_a7.hex_a1.Def_HRC_ORC2

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM
open HypRecov.LS HypRecov.IMPL
variable {α β γ : Type}
theorem divStep_ls : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool =>
      ((q.1.1, BinaryDiv.divModStep q.1.1 q.1.2 q.2) : ℕ × (ℕ × ℕ)))
    (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := by
  have hb : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool => q.1.1)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat := LS.fst.comp LS.fst
  have hq : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool => q.1.2.1)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.fst)
  have hr : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool => q.1.2.2)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.snd.comp (LS.snd.comp LS.fst)
  have hbit : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool => q.2)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) encBool := LS.snd
  have hr' : LS (fun q : (ℕ × (ℕ × ℕ)) × Bool => 2 * q.1.2.2 + if q.2 then 1 else 0)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool) Turing.MultiTapeTM.encNat :=
    LS.add' (LS.mul' (LS.const 2) hr) (LS.ite hbit (LS.const 1) (LS.const 0))
  have h := hb.prod (LS.ite (LS.eq' hb (LS.const 0)) ((LS.const 0).prod hr')
    (LS.ite (LS.le' hb hr') ((LS.add' (LS.mul' (LS.const 2) hq) (LS.const 1)).prod (LS.sub' hr' hb))
      ((LS.mul' (LS.const 2) hq).prod hr')))
  refine h.congr fun q => ?_
  simp only [BinaryDiv.divModStep, decide_eq_true_eq]
theorem divFold_ls : LS (fun p : ℕ × ℕ => (p.1.bits.reverse.foldl (BinaryDiv.divModStep p.2) (0, 0)))
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) := by
  have hlist : LS (fun p : ℕ × ℕ => p.1.bits.reverse) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits :=
    LS.bitsReverse.comp (LS.bits.comp LS.fst)
  have hinit : LS (fun p : ℕ × ℕ => ((p.2, (0, 0)) : ℕ × (ℕ × ℕ))) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := LS.snd.prod (LS.const (0, 0))
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (list := fun p : ℕ × ℕ => p.1.bits.reverse) (init := fun p : ℕ × ℕ => ((p.2, (0, 0)) : ℕ × (ℕ × ℕ)))
    (step := fun s b => (s.1, BinaryDiv.divModStep s.1 s.2 b)) hlist hinit divStep_ls ⟨4, fun p i _ => by
    rw [foldl_pairStep BinaryDiv.divModStep]
    have h1 := BinaryDiv.length_encPair_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
    have h2 : (p.1.bits.reverse.take i).length ≤ p.1.bits.length := by simp
    simp only [length_encPair, encNat_apply] at h1 ⊢
    omega⟩
  refine (LS.snd.comp h).congr fun p => ?_
  rw [foldl_pairStep BinaryDiv.divModStep]
theorem LS.natDiv : LS (fun p : ℕ × ℕ => p.1 / p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  (LS.fst.comp divFold_ls).congr fun p => by
    show (p.1.bits.reverse.foldl (BinaryDiv.divModStep p.2) (0, 0)).1 = p.1 / p.2
    rw [BinaryDiv.divMod_eq]
theorem LS.div' {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : LS f encIn Turing.MultiTapeTM.encNat)
    (hg : LS g encIn Turing.MultiTapeTM.encNat) : LS (fun x => f x / g x) encIn Turing.MultiTapeTM.encNat := LS.natDiv.comp (hf.prod hg)
theorem PL.div' {sz : γ → ℕ} {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : PL sz f encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn Turing.MultiTapeTM.encNat) : PL sz (fun x => f x / g x) encIn Turing.MultiTapeTM.encNat := PL.ls₂ LS.natDiv hf hg
theorem bitLen_ls' : LS (fun m : ℕ => m.bits.length) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := Turing.MultiTapeTM.encNat)
    (list := Nat.bits) (init := fun _ => 0) (step := fun c _ => c + 1) LS.bits (LS.const 0)
    (LS.add' LS.fst (LS.const 1)) ⟨1, fun m i hi => by
      have : ((m.bits.take i).foldl (fun c (_ : Bool) => c + 1) 0) = (m.bits.take i).length := by
        simp [List.foldl_const]
      rw [this]
      have := FLOW.length_bits_le_self (m.bits.take i).length
      have := List.length_take_le i m.bits
      simp only [encNat_apply] at *
      omega⟩
  exact h.congr fun m => by simp [List.foldl_const]
theorem LS.size : LS (fun m : ℕ => Nat.size m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  bitLen_ls'.congr fun m => (Nat.size_eq_bits_len m)
theorem clog_two_eq_size (m : ℕ) : Nat.clog 2 m = Nat.size (m - 1) := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (m - 1); omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (b := 2) (by norm_num) m
    have := Nat.one_le_two_pow (n := Nat.clog 2 m); omega
theorem LS.clog2 : LS (fun m : ℕ => Nat.clog 2 m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (LS.size.comp (LS.sub' LS.id (LS.const 1))).congr fun m => (clog_two_eq_size m).symm
theorem LS.log2 : LS (fun m : ℕ => Nat.log 2 m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  refine (LS.sub' LS.size (LS.const 1)).congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 := Nat.lt_size_self m
    have hs : 0 < m.size := Nat.size_pos.2 hm
    have h2 : 2 ^ (m.size - 1) ≤ m := by
      by_contra h
      have := Nat.size_le.2 (Nat.lt_of_not_le h)
      omega
    have := Nat.log_eq_of_pow_le_of_lt_pow h2 (by rw [Nat.sub_add_cancel hs]; exact h1)
    omega
theorem PL.pow_w (c : ℕ) {sz : γ → ℕ} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : PL sz x encIn Turing.MultiTapeTM.encNat) (hb : ∀ y, x y ≤ sz y) :
    PL sz (fun y => c ^ x y) encIn Turing.MultiTapeTM.encNat :=
  PL.ls (LS.powU c) (PL.natToUnary.comp_le hx hb)
theorem PL.of_TP {τ : α → ℕ} {sz : α → ℕ} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (h : PR.TP τ f encIn encOut)
    (hτ : PolyBounded (fun a => sz a + (encIn a).length) τ) : PL sz f encIn encOut := by
  obtain ⟨d, h⟩ := h
  have hl : PolyBounded (fun a => sz a + (encIn a).length) (fun a => (encIn a).length) :=
    PolyBounded.of_forall_le 1 1 fun a => by simp; omega
  exact PL.of_poly h (((hτ.add hl).add (PolyBounded.const 1)).pow d) (linB_len.add (LinB.const 1))
theorem polyB_of_le {sz : α → ℕ} {encIn : α ↪ List Bool} {τ : α → ℕ} (c e : ℕ)
    (h : ∀ a, τ a ≤ c * (sz a + 1) ^ e) : PolyBounded (fun a => sz a + (encIn a).length) τ :=
  PolyBounded.of_forall_le c e fun a =>
    (h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev XFT := FI × List ((ℕ × ℕ) × ℤ)
abbrev encXF : XFT ↪ List Bool := encPair encFI encFl
abbrev encPS : ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat encNL
abbrev encBSI : (XFT × (ℕ × List ℕ)) × ℕ ↪ List Bool := encPair (encPair encXF encPS) Turing.MultiTapeTM.encNat
def backStepC (s : XFT × (ℕ × List ℕ)) (i : ℕ) : XFT × (ℕ × List ℕ) :=
  (s.1, backStep (arcsI s.1.1) s.1.2 (List.range (NI s.1.1)) s.1.1.2.2.1 s.2 i)
theorem posResT_ls : LS (fun r : (AFT × ℕ) × ℕ => posRes r.1.1.1 r.1.1.2 r.2 r.1.2)
    (encPair (encPair encAF Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) encBool :=
  posRes_ls.comp ((LS.fst.comp LS.fst).prod (LS.snd.prod (LS.snd.comp LS.fst)))
def bsR (q : (XFT × (ℕ × List ℕ)) × ℕ) : List ℕ := reachI (q.1.1.1, q.1.1.2, q.2)
def bsO (q : (XFT × (ℕ × List ℕ)) × ℕ) : Option ℕ :=
  (bsR q).find? fun z => posRes (arcsI q.1.1.1) q.1.1.2 z q.1.2.1
theorem backStepC_eq (q : (XFT × (ℕ × List ℕ)) × ℕ) : backStepC q.1 q.2 =
    (q.1.1, if (bsR q).contains q.1.2.1 then q.1.2 else
      if (bsO q).isSome then ((bsO q).getD 0, q.1.2.1 :: q.1.2.2) else q.1.2) := by
  unfold backStepC backStep bsO bsR reachI
  rfl
theorem backStepC_cs : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
    (fun q => backStepC q.1 q.2) encBSI (encPair encXF encPS) := by
  have hR : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1) bsR encBSI encNL :=
    CS.pull reachI_cs ((LS.fst.comp (LS.fst.comp LS.fst)).prod
      ((LS.snd.comp (LS.fst.comp LS.fst)).prod LS.snd)) (fun _ => le_refl _)
  have harcs : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => arcsI q.1.1.1) encBSI encArcs :=
    CS.pull arcsI_cs (LS.fst.comp (LS.fst.comp LS.fst)) (fun _ => le_refl _)
  have hy : LS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => q.1.2.1) encBSI Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.fst)
  have hsuf : LS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => q.1.2.2) encBSI encNL :=
    LS.snd.comp (LS.snd.comp LS.fst)
  have hfl : LS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => q.1.1.2) encBSI encFl :=
    LS.snd.comp (LS.fst.comp LS.fst)
  have hc : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => (bsR q).contains q.1.2.1) encBSI encBool :=
    LS.compCS LS.natContains ((CS.of_LS hy).prod hR)
  have hpar : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => (((arcsI q.1.1.1, q.1.1.2), q.1.2.1), bsR q)) encBSI
      (encPair (encPair encAF Turing.MultiTapeTM.encNat) encNL) :=
    ((harcs.prod (CS.of_LS hfl)).prod (CS.of_LS hy)).prod hR
  have ho : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1) bsO encBSI (encOption Turing.MultiTapeTM.encNat) :=
    (LS.compCS (LS.findP posResT_ls) hpar).congr fun q => rfl
  have hst : LS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => q.1.2) encBSI encPS := LS.snd.comp LS.fst
  have hnew : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => ((bsO q).getD 0, q.1.2.1 :: q.1.2.2)) encBSI encPS :=
    (LS.compCS (LS.optionGetD 0) ho).prod (CS.of_LS (LS.cons.comp (hy.prod hsuf)))
  have hsome : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => (bsO q).isSome) encBSI encBool := LS.compCS LS.optionIsSome ho
  have hb : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1)
      (fun q => if (bsR q).contains q.1.2.1 then q.1.2 else
        if (bsO q).isSome then ((bsO q).getD 0, q.1.2.1 :: q.1.2.2) else q.1.2) encBSI encPS :=
    CS.ite hc (CS.of_LS hst) (CS.ite hsome hnew (CS.of_LS hst))
  have hctx : CS (fun q : (XFT × (ℕ × List ℕ)) × ℕ => ΦF q.1.1.1) (fun q => q.1.1) encBSI encXF :=
    CS.of_LS (LS.fst.comp LS.fst)
  exact (hctx.prod hb).congr fun q => (backStepC_eq q).symm
abbrev BPI := FI × List ((ℕ × ℕ) × ℤ) × ℕ × ℕ
abbrev encBPI : BPI ↪ List Bool := encPair encFI (encPair encFl (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
def backPathI (p : BPI) : List ℕ :=
  backPathF (arcsI p.1) p.2.1 (List.range (NI p.1)) p.1.2.2.1 p.2.2.1 p.2.2.2
def Φbp (p : BPI) : ℕ := ΦF p.1 + (NI p.1 + 2) * (p.2.2.2.bits.length + 1)
theorem foldl_backStepC_gen (c : XFT) : ∀ (l : List ℕ) (st : ℕ × List ℕ),
    l.foldl backStepC (c, st) =
      (c, l.foldl (backStep (arcsI c.1) c.2 (List.range (NI c.1)) c.1.2.2.1) st)
  | [], _ => rfl
  | a :: l, st => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_backStepC_gen c l _
theorem backStep_inv (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (N s y : ℕ) :
    ∀ (l : List ℕ), (∀ i ∈ l, i ≤ N) → ∀ (st : ℕ × List ℕ),
      (∀ z ∈ st.1 :: st.2, z = y ∨ z = s ∨ z < N) →
      (l.foldl (backStep arcs fl (List.range N) s) st).2.length ≤ st.2.length + l.length ∧
      ∀ z ∈ (l.foldl (backStep arcs fl (List.range N) s) st).1 ::
        (l.foldl (backStep arcs fl (List.range N) s) st).2, z = y ∨ z = s ∨ z < N
  | [], _, st, h => ⟨by simp, h⟩
  | i :: l, hl, st, h => by
    rw [List.foldl_cons]
    have hR := reachF_eq arcs fl (N := N) s (i := i) (hl i (List.mem_cons_self ..))
    have hstep : (backStep arcs fl (List.range N) s st i).2.length ≤ st.2.length + 1 ∧
        ∀ z ∈ (backStep arcs fl (List.range N) s st i).1 :: (backStep arcs fl (List.range N) s st i).2,
          z = y ∨ z = s ∨ z < N := by
      unfold backStep
      rw [hR]
      split_ifs with h1 h2
      · exact ⟨by omega, h⟩
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
        rw [hx, Option.getD_some]
        have hxm := List.mem_of_find?_eq_some hx
        refine ⟨by simp, fun z hz => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with hz | hz | hz
        · subst hz
          rcases (reach_nodup_mem _ N s i).2 z hxm with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
        · exact h z (by simp [hz])
        · exact h z (by simp [hz])
      · exact ⟨by omega, h⟩
    obtain ⟨h1, h2⟩ := backStep_inv arcs fl N s y l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      _ hstep.2
    exact ⟨by simp only [List.length_cons]; omega, h2⟩
theorem bits_le_max {y B z : ℕ} (h : z = y ∨ z ≤ B) :
    z.bits.length ≤ y.bits.length + B.bits.length := by
  rcases h with h | h
  · subst h; omega
  · have := length_bits_le_of_le' h; omega
def backList (p : BPI) : List ℕ := ((List.range (NI p.1)).filter fun i => decide (i < p.2.2.1)).reverse
theorem backState_le (p : BPI) (m : ℕ) :
    (encPair encXF encPS (((backList p).take m).foldl backStepC ((p.1, p.2.1), (p.2.2.2, [])))).length ≤
      40 * (Φbp p + (encBPI p).length + 1) := by
  rw [foldl_backStepC_gen]
  have hl : ∀ i ∈ (backList p).take m, i ≤ NI p.1 := by
    intro i hi
    have := List.mem_of_mem_take hi
    simp only [backList, List.mem_reverse, List.mem_filter, List.mem_range] at this
    omega
  have hlen : ((backList p).take m).length ≤ NI p.1 := by
    refine (List.length_take_le' _ _).trans ?_
    simp only [backList, List.length_reverse]
    exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨h1, h2⟩ := backStep_inv (arcsI p.1) p.2.1 (NI p.1) p.1.2.2.1 p.2.2.2 _ hl (p.2.2.2, [])
    (by simp)
  generalize ((backList p).take m).foldl (backStep (arcsI p.1) p.2.1 (List.range (NI p.1))
    p.1.2.2.1) (p.2.2.2, []) = st at h1 h2
  simp only [List.length_nil, zero_add] at h1
  have hz : ∀ z ∈ st.1 :: st.2, z.bits.length ≤ p.2.2.2.bits.length + LI p.1 := by
    intro z hz
    refine bits_le_max ?_
    rcases h2 z hz with h | h | h
    · exact Or.inl h
    · right; unfold BI; omega
    · right; unfold BI; omega
  have hsuf := length_encList_le Turing.MultiTapeTM.encNat st.2 (b := p.2.2.2.bits.length + LI p.1)
    (fun z hzm => by simpa using hz z (List.mem_cons_of_mem _ hzm))
  have hy := hz st.1 (List.mem_cons_self ..)
  have hΦ : (NI p.1 + 1) * (LI p.1 + 1) ≤ ΦF p.1 := by rw [ΦF_eq]; nlinarith
  have hΦb : Φbp p = ΦF p.1 + (NI p.1 + 2) * (p.2.2.2.bits.length + 1) := rfl
  have hin : (encBPI p).length = 2 * (encFI p.1).length + 1 + (2 * (encFl p.2.1).length + 1 +
      (2 * p.2.2.1.bits.length + 1 + p.2.2.2.bits.length)) := by simp [length_encPair]
  have hst : (encPair encXF encPS ((p.1, p.2.1), st)).length = 2 * (2 * (encFI p.1).length + 1 +
      (encFl p.2.1).length) + 1 + (2 * st.1.bits.length + 1 + (encNL st.2).length) := by
    simp [length_encPair]
  rw [hst]
  have hsuf' : (encNL st.2).length ≤ NI p.1 * (2 * (p.2.2.2.bits.length + LI p.1) + 1) :=
    hsuf.trans (Nat.mul_le_mul_right _ (h1.trans hlen))
  nlinarith
theorem backPathI_cs : CS Φbp backPathI encBPI encNL := by
  have hrg : CS Φbp (fun p : BPI => List.range (NI p.1)) encBPI encNL :=
    CS.pull rangeI_cs LS.fst (fun p => by unfold Φbp; omega)
  have hfil : CS Φbp (fun p : BPI => (List.range (NI p.1)).filter fun i => decide (i < p.2.2.1))
      encBPI encNL :=
    (LS.compCS (LS.filterP (t := fun q : ℕ × ℕ => decide (q.2 < q.1))
      (LS.lt' LS.snd LS.fst)) ((CS.of_LS (LS.fst.comp (LS.snd.comp LS.snd))).prod hrg)).congr
      fun p => rfl
  have hlist : CS Φbp backList encBPI encNL :=
    (LS.compCS (LS.reverse' (enc := Turing.MultiTapeTM.encNat)) hfil).congr fun p => rfl
  have hinit : CS Φbp (fun p : BPI => ((p.1, p.2.1), (p.2.2.2, ([] : List ℕ)))) encBPI
      (encPair encXF encPS) :=
    CS.of_LS ((LS.fst.prod (LS.fst.comp LS.snd)).prod
      ((LS.snd.comp (LS.snd.comp LS.snd)).prod (LS.const [])))
  have h := CS.foldl (encA := Turing.MultiTapeTM.encNat) (encL := encNL) (encB := encPair encXF encPS)
    (list := backList) (init := fun p : BPI => ((p.1, p.2.1), (p.2.2.2, ([] : List ℕ))))
    (step := backStepC) (Φs := fun q => ΦF q.1.1.1)
    hlist hinit backStepC_cs ⟨40, fun p m _ => backState_le p m⟩
    ⟨1, fun p m hm => by
      rw [foldl_backStepC_gen]
      dsimp only
      unfold Φbp; nlinarith⟩
  have hst := LS.compCS LS.snd h
  refine (LS.compCS LS.cons ((LS.compCS LS.fst hst).prod (LS.compCS LS.snd hst))).congr fun p => ?_
  simp only [backPathI, backPathF, backList, foldl_backStepC_gen]
def augEntry (q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ)) : (ℕ × ℕ) × ℤ :=
  (q.2.1, q.2.2 + (q.1.count q.2.1 : ℤ) - (q.1.count q.2.1.swap : ℤ))
theorem count_eq_countP' (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    l.count a = l.countP (fun b => decide (b = a)) := by
  rw [List.count_eq_countP]; exact List.countP_congr (fun x _ => by simp)
theorem count_ls : LS (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => q.2.count q.1)
    (encPair encKey (encList encKey)) Turing.MultiTapeTM.encNat :=
  (LS.countP (t := fun r : (ℕ × ℕ) × (ℕ × ℕ) => decide (r.2 = r.1))
    (LS.natPairEq.comp (LS.snd.prod LS.fst))).congr fun q => (count_eq_countP' q.1 q.2).symm
def augCounts (q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ)) : ℤ × ℕ × ℕ :=
  (q.2.2, q.1.count q.2.1, q.1.count q.2.1.swap)
theorem augEntry_ls : LS augEntry (encPair (encList encKey) encFE) encFE := by
  have hk : LS (fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => q.2.1) (encPair (encList encKey) encFE) encKey :=
    LS.fst.comp LS.snd
  have hsw : LS (fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => q.2.1.swap) (encPair (encList encKey) encFE)
      encKey := (LS.snd.comp hk).prod (LS.fst.comp hk)
  have hz : LS (fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => q.2.2) (encPair (encList encKey) encFE) encZ :=
    LS.snd.comp LS.snd
  have hc1 : LS (fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => q.1.count q.2.1)
      (encPair (encList encKey) encFE) Turing.MultiTapeTM.encNat := count_ls.comp (hk.prod LS.fst)
  have hc2 : LS (fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℤ) => q.1.count q.2.1.swap)
      (encPair (encList encKey) encFE) Turing.MultiTapeTM.encNat := count_ls.comp (hsw.prod LS.fst)
  have hcnt : LS augCounts (encPair (encList encKey) encFE) (encPair encZ (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
    hz.prod (hc1.prod hc2)
  have hv : LS (fun q => (augCounts q).1 + (augCounts q).2.1 - (augCounts q).2.2)
      (encPair (encList encKey) encFE) encZ := LS.zAddSub.comp hcnt
  exact (hk.prod hv).congr fun q => rfl
theorem length_encList_map_add_le {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → β) (d : ℕ) : ∀ (l : List α), (∀ a ∈ l, (encB (f a)).length ≤ (encA a).length + d) →
    (encList encB (l.map f)).length ≤ (encList encA l).length + 2 * l.length * d
  | [], _ => by simp
  | a :: l, h => by
    have ih := length_encList_map_add_le encA encB f d l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons] at ih ⊢
    nlinarith
theorem natAbs_bits_le (z : ℤ) (a b : ℕ) :
    (z + a - b).natAbs.bits.length ≤ z.natAbs.bits.length + (max a b).bits.length + 1 := by
  have h : (z + a - b).natAbs ≤ z.natAbs + max a b := by omega
  exact (length_bits_le_of_le' h).trans (length_bits_add_le' _ _)
theorem augEntry_len (p : List ℕ) (q : (ℕ × ℕ) × ℤ) :
    (encFE (augEntry (p.zip p.tail, q))).length ≤ (encFE q).length + (p.length.bits.length + 1) := by
  simp only [augEntry, encFE, length_encPair, length_encZ]
  have h1 := natAbs_bits_le q.2 ((p.zip p.tail).count q.1) ((p.zip p.tail).count q.1.swap)
  have hc1 : (p.zip p.tail).count q.1 ≤ p.length :=
    List.count_le_length.trans (by simp [List.length_zip])
  have hc2 : (p.zip p.tail).count q.1.swap ≤ p.length :=
    List.count_le_length.trans (by simp [List.length_zip])
  have h2 := length_bits_le_of_le' (max_le hc1 hc2)
  omega
def Φaug (q : List ((ℕ × ℕ) × ℤ) × List ℕ) : ℕ := q.1.length * (q.2.length.bits.length + 2)
theorem augment_cs : CS Φaug (fun q : List ((ℕ × ℕ) × ℤ) × List ℕ => augment q.1 q.2)
    (encPair encFl encNL) encFl := by
  have h := CS.mapWith (Φ := Φaug) (Φg := fun _ => 0) (CS.of_LS augEntry_ls)
    (par := fun q : List ((ℕ × ℕ) × ℤ) × List ℕ => q.2.zip q.2.tail)
    (list := fun q : List ((ℕ × ℕ) × ℤ) × List ℕ => q.1)
    (CS.of_LS (LS.zipTail.comp LS.snd)) (CS.of_LS LS.fst) ⟨0, fun _ _ _ => by simp⟩
    ⟨2, fun q => by
      have := length_encList_map_add_le encFE encFE (fun a => augEntry (q.2.zip q.2.tail, a))
        (q.2.length.bits.length + 1) q.1 (fun a _ => augEntry_len q.2 a)
      dsimp only
      have h2 : (encPair encFl encNL q).length = 2 * (encFl q.1).length + 1 + (encNL q.2).length :=
        length_encPair _
      unfold Φaug
      show (encList encFE _).length ≤ _
      have h3 : (encFl q.1).length = (encList encFE q.1).length := rfl
      nlinarith⟩
  exact h.congr fun q => rfl
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev AST := FI × (ℕ × List ((ℕ × ℕ) × ℤ))
abbrev encAS : AST ↪ List Bool := encPair encFI (encPair Turing.MultiTapeTM.encNat encFl)
def augStepI (σ : AST) : AST :=
  (σ.1, augStepF (arcsI σ.1) (List.range (NI σ.1)) (NI σ.1) σ.1.2.2.1 σ.1.2.2.2.1 σ.2)
theorem CS.pullL {α γ β : Type} {Φ : α → ℕ} {encA : α ↪ List Bool} {encG : γ ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : CS Φ f encA encB) {π : γ → α} (hπ : LS π encG encA)
    {Ψ : γ → ℕ} (hΨ : LinB (fun g => Ψ g + (encG g).length) (fun g => Φ (π g))) :
    CS Ψ (fun g => f (π g)) encG encB :=
  CS.comp hf (CS.of_LS hπ) hΨ
def Φas (σ : AST) : ℕ := ΦF σ.1 + σ.2.2.length * (LI σ.1 + 3)
theorem backPathF_length (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (N s t : ℕ) :
    (backPathF arcs fl (List.range N) s N t).length ≤ N + 1 := by
  rw [backPathF_eq arcs fl s (le_refl N)]
  exact (backPath_len_mem _ N s N t).1
def asR (σ : AST) : List ℕ := reachI (σ.1, σ.2.2, NI σ.1)
def asP (σ : AST) : List ℕ := backPathI (σ.1, σ.2.2, NI σ.1, σ.1.2.2.2.1)
theorem augStepI_eq (σ : AST) : augStepI σ = (σ.1, if (asR σ).contains σ.1.2.2.2.1 then
    (σ.2.1 + 1, augment σ.2.2 (asP σ)) else σ.2) := by
  rfl
theorem asx_ls : LS (fun σ : AST => σ.1) encAS encFI := LS.fst
theorem asfl_ls : LS (fun σ : AST => σ.2.2) encAS encFl := LS.snd.comp LS.snd
theorem asN_ls : LS (fun σ : AST => NI σ.1) encAS Turing.MultiTapeTM.encNat := NI_ls.comp asx_ls
theorem asv_ls : LS (fun σ : AST => σ.1.2.2.2.1) encAS Turing.MultiTapeTM.encNat :=
  LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp asx_ls)))
theorem asR_cs : CS Φas asR encAS encNL :=
  CS.pull reachI_cs (asx_ls.prod (asfl_ls.prod asN_ls)) (fun σ => by dsimp only; unfold Φas; omega)
theorem asP_cs : CS Φas asP encAS encNL :=
  CS.pullL backPathI_cs (asx_ls.prod (asfl_ls.prod (asN_ls.prod asv_ls))) ⟨3, fun σ => by
    dsimp only
    unfold Φbp Φas
    have h1 : σ.1.2.2.2.1.bits.length ≤ LI σ.1 := bits_le_LI (by unfold BI; omega)
    have h2 := ΦF_eq σ.1
    nlinarith⟩
theorem asP_length (σ : AST) : (asP σ).length.bits.length ≤ LI σ.1 + 1 := by
  have h1 := backPathF_length (arcsI σ.1) σ.2.2 (NI σ.1) σ.1.2.2.1 σ.1.2.2.2.1
  have h1' : (asP σ).length ≤ NI σ.1 + 1 := h1
  have := length_bits_le_of_le' (h1'.trans (by unfold BI; omega : NI σ.1 + 1 ≤ BI σ.1))
  unfold LI; omega
theorem Φaug_le (σ : AST) : Φaug (σ.2.2, asP σ) ≤ Φas σ := by
  unfold Φaug Φas
  have h3 : σ.2.2.length * ((asP σ).length.bits.length + 2) ≤ σ.2.2.length * (LI σ.1 + 3) :=
    Nat.mul_le_mul_left _ (by have := asP_length σ; omega)
  exact h3.trans (Nat.le_add_left _ _)
theorem asA_cs : CS Φas (fun σ : AST => augment σ.2.2 (asP σ)) encAS encFl := by
  have hg : CS Φas (fun σ : AST => (σ.2.2, asP σ)) encAS (encPair encFl encNL) :=
    (CS.of_LS asfl_ls).prod asP_cs
  have hΦ : LinB (fun σ : AST => Φas σ + (encAS σ).length) (fun σ => Φaug (σ.2.2, asP σ)) :=
    ⟨1, fun σ => by have := Φaug_le σ; dsimp only; omega⟩
  exact CS.comp (Φ := Φaug) (f := fun q : List ((ℕ × ℕ) × ℤ) × List ℕ => augment q.1 q.2)
    (g := fun σ : AST => (σ.2.2, asP σ)) (encIn := encPair encFl encNL) (encOut := encFl)
    (encD := encAS) (Ψ := Φas) augment_cs hg hΦ
theorem augStepI_cs : CS Φas augStepI encAS encAS := by
  have hc : LS (fun σ : AST => σ.2.1) encAS Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
  have hst : LS (fun σ : AST => σ.2) encAS (encPair Turing.MultiTapeTM.encNat encFl) := LS.snd
  have hcont : CS Φas (fun σ : AST => (asR σ).contains σ.1.2.2.2.1) encAS encBool :=
    LS.compCS LS.natContains ((CS.of_LS asv_ls).prod asR_cs)
  have hnew : CS Φas (fun σ : AST => (σ.2.1 + 1, augment σ.2.2 (asP σ))) encAS
      (encPair Turing.MultiTapeTM.encNat encFl) :=
    (CS.of_LS (LS.add' hc (LS.const 1))).prod asA_cs
  have hb : CS Φas (fun σ : AST => if (asR σ).contains σ.1.2.2.2.1 then
      (σ.2.1 + 1, augment σ.2.2 (asP σ)) else σ.2) encAS (encPair Turing.MultiTapeTM.encNat encFl) :=
    CS.ite hcont hnew (CS.of_LS hst)
  exact ((CS.of_LS asx_ls).prod hb).congr fun σ => (augStepI_eq σ).symm
theorem augStepI_iterate (x : FI) : ∀ (j : ℕ) (st : ℕ × List ((ℕ × ℕ) × ℤ)),
    augStepI^[j] (x, st) =
      (x, (augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] st)
  | 0, _ => rfl
  | j + 1, st => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact augStepI_iterate x j _
def fl0 (x : FI) : List ((ℕ × ℕ) × ℤ) := (keysOf (arcsI x)).map fun key => (key, 0)
theorem flow_inv (x : FI) : ∀ j,
    ((augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] (0, fl0 x)).2.map Prod.fst =
        keysOf (arcsI x) ∧
      ((augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] (0, fl0 x)).1 ≤ j ∧
      ∀ q ∈ ((augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] (0, fl0 x)).2,
        q.2.natAbs ≤ ((augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j]
          (0, fl0 x)).1 * (NI x + 1)
  | 0 => by
    refine ⟨by simp [fl0, List.map_map, Function.comp_def], le_refl _, fun q hq => ?_⟩
    simp only [Function.iterate_zero, id, fl0, List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    simp
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := flow_inv x j
    rw [Function.iterate_succ_apply']
    generalize (augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] (0, fl0 x) = st
      at h1 h2 h3
    unfold augStepF
    split_ifs
    · have hp := backPathF_length (arcsI x) st.2 (NI x) x.2.2.1 x.2.2.2.1
      generalize backPathF (arcsI x) st.2 (List.range (NI x)) x.2.2.1 (NI x) x.2.2.2.1 = p at hp
      refine ⟨?_, by dsimp only; omega, fun q hq => ?_⟩
      · simp only [augment, List.map_map]
        rw [← h1]
        rfl
      · simp only [augment, List.mem_map] at hq
        obtain ⟨q0, hq0, rfl⟩ := hq
        have := h3 q0 hq0
        have hc1 : (arcsOf p).count q0.1 ≤ NI x + 1 :=
          List.count_le_length.trans ((by simp [arcsOf, List.length_zip] : (arcsOf p).length ≤ p.length).trans hp)
        have hc2 : (arcsOf p).count q0.1.swap ≤ NI x + 1 :=
          List.count_le_length.trans ((by simp [arcsOf, List.length_zip] : (arcsOf p).length ≤ p.length).trans hp)
        dsimp only
        have : (st.1 + 1) * (NI x + 1) = st.1 * (NI x + 1) + (NI x + 1) := by ring
        omega
    · exact ⟨h1, by omega, h3⟩
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
def ainit (x : FI) : AST := (x, (0, fl0 x))
def aout (x : FI) : AST := augStepI^[x.2.2.2.2] (ainit x)
theorem fl0_eq (x : FI) : fl0 x = (arcsI x).map fun a => ((a.1, a.2.1), (0 : ℤ)) := by
  simp [fl0, keysOf, List.map_map, Function.comp_def]
theorem ainit_cs : CS ΦF ainit encFI encAS := by
  have hf : LS (fun a : ℕ × ℕ × ℕ => ((a.1, a.2.1), (0 : ℤ))) encArc encFE :=
    (LS.fst.prod (LS.fst.comp LS.snd)).prod (LS.const 0)
  have hm : CS ΦF (fun x : FI => (arcsI x).map fun a => ((a.1, a.2.1), (0 : ℤ))) encFI encFl :=
    LS.compCS (LS.map (list := fun l => l) hf LS.id) arcsI_cs
  have h : CS ΦF (fun x : FI => (x, ((0 : ℕ), (arcsI x).map fun a => ((a.1, a.2.1), (0 : ℤ)))))
      encFI encAS := CS.id.prod ((CS.const 0).prod hm)
  exact h.congr fun x => by rw [ainit, fl0_eq]
theorem bits_k_le (x : FI) : x.2.2.2.2.bits.length ≤ LI x := bits_le_LI (by unfold BI; omega)
theorem AL_le (x : FI) : AI x * (LI x + 1) ≤ ΦF x ∧ LI x + 1 ≤ ΦF x ∧ x.2.2.2.2 ≤ ΦF x := by
  have h := ΦF_eq x
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> nlinarith
theorem loop_bound (x : FI) (j : ℕ) (hj : j ≤ x.2.2.2.2) :
    (encAS (augStepI^[j] (ainit x))).length ≤ 60 * (ΦF x + (encFI x).length + 1) ∧
      Φas (augStepI^[j] (ainit x)) ≤ 8 * (ΦF x + (encFI x).length + 1) := by
  rw [ainit, augStepI_iterate]
  obtain ⟨h1, h2, h3⟩ := flow_inv x j
  generalize (augStepF (arcsI x) (List.range (NI x)) (NI x) x.2.2.1 x.2.2.2.1)^[j] (0, fl0 x) = st
    at h1 h2 h3
  have hL := AL_le x
  have hk := bits_k_le x
  have hlen : st.2.length ≤ 2 * AI x := by
    have := congrArg List.length h1
    simp only [List.length_map, keysOf] at this
    have := length_arcsI x
    omega
  have hc : st.1.bits.length ≤ LI x := bits_le_LI (by unfold BI; omega)
  have hz : ∀ q ∈ st.2, (encZ q.2).length ≤ 2 * LI x + 3 := by
    intro q hq
    rw [length_encZ]
    have h4 : q.2.natAbs ≤ x.2.2.2.2 * (NI x + 1) :=
      (h3 q hq).trans (Nat.mul_le_mul_right _ (by omega))
    have h5 := (length_bits_le_of_le' h4).trans (length_bits_mul_le _ _)
    have h6 : (NI x + 1).bits.length ≤ LI x := bits_le_LI (by unfold BI; omega)
    omega
  have hfl := len_encFl (2 * LI x + 3) st.2 hz
  rw [h1] at hfl
  have hkeys := len_keys_le (arcsI x)
  have harcs := len_arcsI' x
  have harcs' : (encList encArc (arcsI x)).length = (encArcs (arcsI x)).length := rfl
  have hm : st.2.length * (2 * (2 * LI x + 3) + 1) ≤ 14 * ΦF x := by nlinarith
  have hm2 : st.2.length * (LI x + 3) ≤ 6 * ΦF x := by nlinarith
  constructor
  · have he : (encAS (x, st)).length = 2 * (encFI x).length + 1 +
        (2 * st.1.bits.length + 1 + (encFl st.2).length) := by
      simp only [encAS, length_encPair, encNat_apply]
    rw [he]
    omega
  · unfold Φas
    dsimp only
    omega
theorem aout_cs : CS ΦF aout encFI encAS := by
  have hn : CS ΦF (fun x : FI => x.2.2.2.2) encFI Turing.MultiTapeTM.encNat :=
    CS.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
  exact CS.iterate (n := fun x : FI => x.2.2.2.2) (init := ainit) (step := augStepI) (Φs := Φas)
    hn ainit_cs augStepI_cs
    (PolyBounded.of_linB ⟨1, fun x => by have := (AL_le x).2.2; dsimp only; omega⟩)
    ⟨60, fun x j hj => (loop_bound x j hj).1⟩ ⟨8, fun x j hj => (loop_bound x j hj).2⟩
def capOut (σ : AST) : ℕ × List ℕ :=
  (σ.2.1, if σ.2.1 < σ.1.2.2.2.2 then (asR σ).filter (fun z => decide (z < σ.1.1)) else [])
theorem capOut_cs : CS Φas capOut encAS (encPair Turing.MultiTapeTM.encNat encNL) := by
  have hc : LS (fun σ : AST => σ.2.1) encAS Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
  have hk : LS (fun σ : AST => σ.1.2.2.2.2) encAS Turing.MultiTapeTM.encNat :=
    LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp asx_ls)))
  have hnn : LS (fun σ : AST => σ.1.1) encAS Turing.MultiTapeTM.encNat := LS.fst.comp asx_ls
  have hfilt : CS Φas (fun σ : AST => (asR σ).filter (fun z => decide (z < σ.1.1))) encAS encNL :=
    (LS.compCS (LS.filterP (t := fun q : ℕ × ℕ => decide (q.2 < q.1)) (LS.lt' LS.snd LS.fst))
      ((CS.of_LS hnn).prod asR_cs)).congr fun σ => rfl
  have hb : CS Φas (fun σ : AST => if decide (σ.2.1 < σ.1.2.2.2.2) then
      (asR σ).filter (fun z => decide (z < σ.1.1)) else []) encAS encNL :=
    CS.ite (CS.of_LS (LS.lt' hc hk)) hfilt (CS.const [])
  exact ((CS.of_LS hc).prod hb).congr fun σ => by simp [capOut]
theorem capOut_aout (x : FI) : capOut (aout x) = capFlowF x := by
  rw [aout, ainit, augStepI_iterate]
  rfl
theorem capFlowL_cs : CS ΦF (fun x : FI => capFlowL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encFI
    (encPair Turing.MultiTapeTM.encNat encNL) := by
  have h := CS.comp (Φ := Φas) (f := capOut) (g := aout) (encIn := encAS)
    (encOut := encPair Turing.MultiTapeTM.encNat encNL) (encD := encFI) (Ψ := ΦF) capOut_cs aout_cs
    ⟨8, fun x => by have := (loop_bound x x.2.2.2.2 le_rfl).2; dsimp only; unfold aout; omega⟩
  exact h.congr fun x => by
    rw [capOut_aout, ← capFlowF_eq]
theorem capFlowL_computable : ∃ c d, ComputableInO
    (fun x : FI => capFlowL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encFI (encPair Turing.MultiTapeTM.encNat encNL)
    (fun x => c * (ΦF x + (encFI x).length + 1) ^ d) (fun x => c * (ΦF x + (encFI x).length + 1)) :=
  capFlowL_cs.contract
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open Turing.MultiTapeTM HypRecov.LS HypRecov.FLOW
abbrev CI := ℕ × List (List ℕ × ℕ) × ℕ
abbrev encCI : CI ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair encH Turing.MultiTapeTM.encNat)
def Φcl (c : CI) : ℕ := ΦF (c.1, c.2.1, c.1, c.1, c.2.2)
theorem ΦF_mono (n : ℕ) (H : List (List ℕ × ℕ)) (k u v u' v' : ℕ) (hu : u ≤ u') (hv : v ≤ v') :
    ΦF (n, H, u, v, k) ≤ ΦF (n, H, u', v', k) := by
  rw [ΦF_eq, ΦF_eq]
  refine Nat.mul_le_mul_left _ (Nat.succ_le_succ (length_bits_le_of_le' ?_))
  simp only [BI, NI]
  omega
theorem length_encList_le_unif {α : Type} (enc : α ↪ List Bool) (l : List α) (b : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [length_encList']
  have := List.sum_le_card_nsmul (l.map fun a => 2 * (enc a).length + 1) (2 * b + 1)
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := h a ha; omega)
  simpa using this
abbrev RQ := CI × ℕ × ℕ
abbrev encRQ : RQ ↪ List Bool := encPair encCI (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
def rqFI (q : RQ) : FI := (q.1.1, q.1.2.1, q.2.1, q.2.2, q.1.2.2)
theorem rqFI_ls : LS rqFI encRQ encFI :=
  (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod ((LS.fst.comp LS.snd).prod
    ((LS.snd.comp LS.snd).prod (LS.snd.comp (LS.snd.comp LS.fst)))))
theorem relKL_cs : CS (fun q : RQ => ΦF (rqFI q)) (fun q => relKL q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    encRQ encBool := by
  have hcap : CS (fun q : RQ => ΦF (rqFI q)) (fun q => capFlowL (rqFI q).1 (rqFI q).2.1
      (rqFI q).2.2.1 (rqFI q).2.2.2.1 (rqFI q).2.2.2.2) encRQ (encPair Turing.MultiTapeTM.encNat encNL) :=
    CS.pull capFlowL_cs rqFI_ls (fun _ => le_rfl)
  have hk : CS (fun q : RQ => ΦF (rqFI q)) (fun q => decide ((capFlowL q.1.1 q.1.2.1 q.2.1 q.2.2
      q.1.2.2).1 = q.1.2.2)) encRQ encBool :=
    (LS.compCS (LS.eq' (LS.fst.comp LS.fst) LS.snd)
      (hcap.prod (CS.of_LS (LS.snd.comp (LS.snd.comp LS.fst))))).congr fun q => rfl
  have hxy : CS (fun q : RQ => ΦF (rqFI q)) (fun q => decide (q.2.1 = q.2.2)) encRQ encBool :=
    CS.of_LS (LS.eq' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd))
  exact (LS.compCS LS.bOr (hxy.prod hk)).congr fun q => rfl
abbrev LQ := CI × ℕ
abbrev encLQ : LQ ↪ List Bool := encPair encCI Turing.MultiTapeTM.encNat
abbrev LST := LQ × ℕ
abbrev encLST : LST ↪ List Bool := encPair encLQ Turing.MultiTapeTM.encNat
def Φld (p : LQ) : ℕ := ΦF (p.1.1, p.1.2.1, p.1.1, p.2, p.1.2.2)
def ldStep (p : LQ) (acc x : ℕ) : ℕ := if relKL p.1.1 p.1.2.1 p.1.2.2 x p.2 then x else acc
def Φls (q : LST × ℕ) : ℕ := ΦF (q.1.1.1.1, q.1.1.1.2.1, q.2, q.1.1.2, q.1.1.1.2.2)
theorem ldStep_cs : CS Φls (fun q : LST × ℕ => (q.1.1, ldStep q.1.1 q.1.2 q.2))
    (encPair encLST Turing.MultiTapeTM.encNat) encLST := by
  have hr : CS Φls (fun q : LST × ℕ => relKL q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.2 q.1.1.2)
      (encPair encLST Turing.MultiTapeTM.encNat) encBool :=
    CS.pull relKL_cs ((LS.fst.comp (LS.fst.comp LS.fst)).prod (LS.snd.prod
      (LS.snd.comp (LS.fst.comp LS.fst)))) (fun _ => le_rfl)
  have hb : CS Φls (fun q : LST × ℕ => ldStep q.1.1 q.1.2 q.2) (encPair encLST Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    (CS.ite hr (CS.of_LS LS.snd) (CS.of_LS (LS.snd.comp LS.fst))).congr fun q => rfl
  exact (CS.of_LS (LS.fst.comp LS.fst)).prod hb
theorem foldl_ite_mem (q : ℕ → Bool) : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun acc x => if q x then x else acc) a = a ∨
      l.foldl (fun acc x => if q x then x else acc) a ∈ l
  | [], a => Or.inl rfl
  | x :: l, a => by
    rw [List.foldl_cons]
    rcases foldl_ite_mem q l (if q x then x else a) with h | h
    · rw [h]; split_ifs
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)
theorem Φld_ge (p : LQ) : p.1.1 * (p.1.1.bits.length + 1) ≤ Φld p ∧ p.1.1.bits.length ≤ Φld p := by
  have h := ΦF_eq (p.1.1, p.1.2.1, p.1.1, p.2, p.1.2.2)
  have hb : p.1.1.bits.length ≤ LI (p.1.1, p.1.2.1, p.1.1, p.2, p.1.2.2) :=
    bits_le_LI (by simp only [BI, NI]; omega)
  have hn : p.1.1 ≤ NI (p.1.1, p.1.2.1, p.1.1, p.2, p.1.2.2) := by simp only [NI]; omega
  unfold Φld
  constructor <;> rw [h] <;> nlinarith
theorem leadP_cs : CS Φld (fun p : LQ => leadL p.1.1 p.1.2.1 p.1.2.2 p.2) encLQ Turing.MultiTapeTM.encNat := by
  have hrg : CS Φld (fun p : LQ => List.range p.1.1) encLQ encNL :=
    CS.range (CS.of_LS (LS.fst.comp LS.fst)) ⟨2, fun p => by
      have := Φld_ge p; nlinarith⟩
  have hlist : CS Φld (fun p : LQ => (List.range p.1.1).reverse) encLQ encNL :=
    LS.compCS LS.reverse' hrg
  have h := CS.foldl (encA := Turing.MultiTapeTM.encNat) (encL := encNL) (encB := encLST)
    (list := fun p : LQ => (List.range p.1.1).reverse) (init := fun p => (p, p.2))
    (step := fun s x => (s.1, ldStep s.1 s.2 x)) (Φs := Φls) hlist
    (CS.id.prod (CS.of_LS LS.snd)) ldStep_cs ⟨3, fun p i _ => ?_⟩ ⟨1, fun p i hi => ?_⟩
  · exact (LS.compCS LS.snd h).congr fun p => by rw [foldl_ctx]; rfl
  · rw [foldl_ctx]
    have hl : (encLST (p, ((List.range p.1.1).reverse.take i).foldl (ldStep p) p.2)).length =
        2 * (encLQ p).length + 1 +
          (((List.range p.1.1).reverse.take i).foldl (ldStep p) p.2).bits.length := by
      simp only [encLST, length_encPair, encNat_apply]
    rw [hl]
    have hp : (encLQ p).length = 2 * (encCI p.1).length + 1 + p.2.bits.length := by
      simp only [encLQ, length_encPair, encNat_apply]
    have hg := Φld_ge p
    rcases foldl_ite_mem (fun x => relKL p.1.1 p.1.2.1 p.1.2.2 x p.2)
      ((List.range p.1.1).reverse.take i) p.2 with h | h
    · have h' : ((List.range p.1.1).reverse.take i).foldl (ldStep p) p.2 = p.2 := h
      rw [h']; omega
    · have h' : ((List.range p.1.1).reverse.take i).foldl (ldStep p) p.2 ∈
          (List.range p.1.1).reverse.take i := h
      have hlt := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_mem_take h'))
      have := length_bits_le_of_le' hlt.le
      omega
  · rw [foldl_ctx]
    have hlt : (List.range p.1.1).reverse[i] < p.1.1 :=
      List.mem_range.1 (List.mem_reverse.1 (List.getElem_mem hi))
    have := ΦF_mono p.1.1 p.1.2.1 p.1.2.2 _ p.2 p.1.1 p.2 hlt.le le_rfl
    simp only [Φls, Φld] at this ⊢
    omega
theorem Φld_le (c : CI) (y : ℕ) (hy : y ≤ c.1) : Φld (c, y) ≤ Φcl c :=
  ΦF_mono _ _ _ _ _ _ _ le_rfl hy
theorem Φcl_ge (c : CI) : c.1 * (6 * LI (c.1, c.2.1, c.1, c.1, c.2.2) + 3) ≤ 6 * Φcl c := by
  have h := ΦF_eq (c.1, c.2.1, c.1, c.1, c.2.2)
  have hn : c.1 ≤ NI (c.1, c.2.1, c.1, c.1, c.2.2) := by simp only [NI]; omega
  unfold Φcl
  rw [h]; nlinarith
theorem pairs_cs : CS Φcl (fun c : CI => pairsL c.1 c.2.1 c.2.2) encCI (encList encKey) := by
  have hrg : CS Φcl (fun c : CI => List.range c.1) encCI encNL :=
    CS.range (CS.of_LS LS.fst) ⟨2, fun c => by
      have := Φld_ge (c, c.1); have := Φld_le c c.1 le_rfl; nlinarith⟩
  have hg : CS Φld (fun q : LQ => (q.2, leadL q.1.1 q.1.2.1 q.1.2.2 q.2)) encLQ encKey :=
    (CS.of_LS LS.snd).prod leadP_cs
  refine (CS.mapWith (par := fun c : CI => c) (list := fun c : CI => List.range c.1) hg CS.id hrg
    ⟨1, fun c y hy => ?_⟩ ⟨6, fun c => ?_⟩).congr fun c => rfl
  · have := Φld_le c y (List.mem_range.1 hy).le; omega
  · dsimp only
    have hL : ∀ a ∈ (List.range c.1).map (fun y => (y, leadL c.1 c.2.1 c.2.2 y)),
        (encKey a).length ≤ 3 * LI (c.1, c.2.1, c.1, c.1, c.2.2) + 1 := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have hy' := List.mem_range.1 hy
      have h1 := (leadL_spec c.1 c.2.1 c.2.2 y hy').1
      have b1 : y.bits.length ≤ LI (c.1, c.2.1, c.1, c.1, c.2.2) :=
        bits_le_LI (by simp only [BI, NI]; omega)
      have b2 : (leadL c.1 c.2.1 c.2.2 y).bits.length ≤ LI (c.1, c.2.1, c.1, c.1, c.2.2) :=
        bits_le_LI (by simp only [BI, NI]; omega)
      simp only [encKey, length_encPair, encNat_apply]
      omega
    have := length_encList_le_unif encKey _ _ hL
    rw [List.length_map, List.length_range] at this
    have := Φcl_ge c
    show (encList encKey _).length ≤ _
    nlinarith
theorem sum_ite_eq_count (b : ℕ) : ∀ ls : List ℕ,
    (ls.map fun x => if b = x then 1 else 0).sum = ls.count b
  | [] => rfl
  | x :: ls => by
    rw [List.map_cons, List.sum_cons, sum_ite_eq_count b ls, List.count_cons]
    by_cases h : b = x
    · subst h; simp; omega
    · simp [h, Ne.symm h]
theorem sum_filter_le (f : ℕ → ℕ) (ls : List ℕ) (hnd : ls.Nodup) : ∀ l : List ℕ,
    (ls.map fun x => (l.filter fun y => decide (f y = x)).length).sum ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := sum_filter_le f ls hnd l
    have h1 : (ls.map fun x => ((a :: l).filter fun y => decide (f y = x)).length) =
        ls.map fun x => (l.filter fun y => decide (f y = x)).length + (if f a = x then 1 else 0) :=
      List.map_congr_left fun x _ => by
        rw [List.filter_cons]
        by_cases h : f a = x <;> simp [h]
    rw [h1, List.sum_map_add, sum_ite_eq_count, hnd.count, List.length_cons]
    split_ifs <;> omega
theorem classes_len (c : CI) : (encList encNL (classesKL c.1 c.2.1 c.2.2)).length ≤
    3 * (c.1 * (6 * LI (c.1, c.2.1, c.1, c.1, c.2.2) + 3)) := by
  rw [classesKL_alt]
  set L := LI (c.1, c.2.1, c.1, c.1, c.2.2)
  set ld := (List.range c.1).filter fun x => decide (leadL c.1 c.2.1 c.2.2 x = x)
  have hnd : ld.Nodup := List.nodup_range.filter _
  have hsum := sum_filter_le (leadL c.1 c.2.1 c.2.2) ld hnd (List.range c.1)
  rw [List.length_range] at hsum
  have hld : ld.length ≤ c.1 := (List.length_filter_le _ _).trans (by simp)
  rw [length_encList', List.map_map]
  have hC : ∀ x ∈ ld, (2 * (encNL ((List.range c.1).filter fun y =>
      decide (leadL c.1 c.2.1 c.2.2 y = x))).length + 1) ≤
      2 * (((List.range c.1).filter fun y => decide (leadL c.1 c.2.1 c.2.2 y = x)).length *
        (2 * L + 1)) + 1 := by
    intro x _
    have := length_encList_le_unif Turing.MultiTapeTM.encNat ((List.range c.1).filter fun y =>
      decide (leadL c.1 c.2.1 c.2.2 y = x)) L (fun y hy => by
        have := List.mem_range.1 (List.mem_filter.1 hy).1
        exact bits_le_LI (by simp only [BI, NI]; omega))
    show 2 * (encList Turing.MultiTapeTM.encNat _).length + 1 ≤ _
    omega
  have h2 := List.sum_le_sum hC
  simp only [Function.comp_def] at h2 ⊢
  refine h2.trans ?_
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right]
  have h1s : (ld.map fun _ => 1).sum = ld.length := by simp
  rw [h1s]
  have : ((ld.map fun x => ((List.range c.1).filter fun y =>
      decide (leadL c.1 c.2.1 c.2.2 y = x)).length).sum) * (2 * L + 1) ≤ c.1 * (2 * L + 1) :=
    Nat.mul_le_mul_right _ hsum
  nlinarith
theorem classesKL_cs : CS Φcl (fun c : CI => classesKL c.1 c.2.1 c.2.2) encCI (encList encNL) := by
  have hcls : LS (fun q : List (ℕ × ℕ) × (ℕ × ℕ) =>
      (q.1.filter fun r => decide (r.2 = q.2.1)).map Prod.fst)
      (encPair (encList encKey) encKey) encNL :=
    LS.map (f := Prod.fst) LS.fst ((LS.filterP (t := fun s : (ℕ × ℕ) × (ℕ × ℕ) =>
      decide (s.2.2 = s.1.1)) (LS.eq' (LS.snd.comp LS.snd) (LS.fst.comp LS.fst))).comp
      (LS.snd.prod LS.fst))
  have hlead : CS Φcl (fun c : CI => (pairsL c.1 c.2.1 c.2.2).filter fun p => decide (p.2 = p.1))
      encCI (encList encKey) :=
    LS.compCS ((LS.filterP (t := fun s : List (ℕ × ℕ) × (ℕ × ℕ) => decide (s.2.2 = s.2.1))
      (LS.eq' (LS.snd.comp LS.snd) (LS.fst.comp LS.snd))).comp (LS.id.prod LS.id)) pairs_cs
  refine (CS.mapWith (Φg := fun _ => 0) (CS.of_LS hcls) pairs_cs hlead ⟨0, fun _ _ _ => by simp⟩
    ⟨18, fun c => ?_⟩).congr fun c => rfl
  have h1 := classes_len c
  have h2 := Φcl_ge c
  have h3 : (encList encNL (((pairsL c.1 c.2.1 c.2.2).filter fun p => decide (p.2 = p.1)).map
      fun a => ((pairsL c.1 c.2.1 c.2.2).filter fun r => decide (r.2 = a.1)).map Prod.fst)).length =
      (encList encNL (classesKL c.1 c.2.1 c.2.2)).length := rfl
  dsimp only
  rw [h3]
  omega
theorem bigClassesKL_cs : CS Φcl (fun c : CI => bigClassesKL c.1 c.2.1 c.2.2) encCI (encList encNL) :=
  LS.compCS ((LS.filterP (t := fun s : List (List ℕ) × List ℕ => decide (2 ≤ s.2.length))
    (LS.le' (LS.const 2) (LS.length.comp LS.snd))).comp (LS.id.prod LS.id)) classesKL_cs
theorem classesKL_computable : ∃ c d, ComputableInO (fun x : CI => classesKL x.1 x.2.1 x.2.2) encCI
    (encList encNL) (fun x => c * (Φcl x + (encCI x).length + 1) ^ d)
    (fun x => c * (Φcl x + (encCI x).length + 1)) :=
  classesKL_cs.contract
theorem bigClassesKL_computable : ∃ c d, ComputableInO (fun x : CI => bigClassesKL x.1 x.2.1 x.2.2)
    encCI (encList encNL) (fun x => c * (Φcl x + (encCI x).length + 1) ^ d)
    (fun x => c * (Φcl x + (encCI x).length + 1)) :=
  bigClassesKL_cs.contract
end HypRecov.IMPL.FLOW

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open HypRecov HypRecov.PR
abbrev VC : Type := ℕ × ℕ × ℕ × ℕ × ℕ × List Bool
def mA (p a b : ℕ) : ℕ := (a + b) % pm p
def mS (p a b : ℕ) : ℕ := (a + (pm p - b % pm p)) % pm p
def mM (p a b : ℕ) : ℕ := (a * b) % pm p
def sliceB (ρ : List Bool) (o B : ℕ) : List Bool := (ρ.drop o).take B
def thIdx (c : VC) (t j : ℕ) : ℕ := c.2.2.2.1 + (t * (c.2.1 + 1) + j) * c.2.2.2.2.1
def thN (c : VC) (t j : ℕ) : ℕ :=
  if t < c.2.2.1 ∧ j < c.2.1 + 1 then
    natOfBits (sliceB c.2.2.2.2.2 (thIdx c t j) c.2.2.2.2.1) % pm c.1
  else 0
def sR (c : VC) (t : ℕ) (e : List ℕ) : ℕ := e.foldl (fun acc w => mA c.1 acc (thN c t w)) 0
def affR (c : VC) (i : ℕ) (e : List ℕ) : ℕ := mA c.1 (thN c (i + 2) c.2.1) (sR c (i + 2) e)
def prodAffR (c : VC) (e : List ℕ) : ℕ :=
  (List.range (c.2.2.1 - 2)).foldl (fun acc i => mM c.1 acc (affR c i e)) (1 % pm c.1)
def PvR (c : VC) (v : ℕ) (e : List ℕ) : ℕ :=
  if e.contains v then
    mM c.1 (mS c.1 (mM c.1 (thN c 0 v) (sR c 1 e)) (mM c.1 (thN c 1 v) (sR c 0 e))) (prodAffR c e)
  else 0
def QR (c : VC) (S e : List ℕ) : ℕ := S.foldl (fun acc v => mA c.1 acc (PvR c v e)) 0
def subEdgeR (c : VC) (regs : List ℕ) (e : List ℕ) : List ℕ :=
  (List.range c.2.1).map (fun v => mS c.1 (regs.getD v 0) (PvR c v e))
def subEdgesR (c : VC) (regs : List ℕ) (D : List (List ℕ)) : List ℕ := D.foldl (subEdgeR c) regs
def sumRegsR (c : VC) (regs S : List ℕ) : ℕ := S.foldl (fun acc v => mA c.1 acc (regs.getD v 0)) 0
def sumQR (c : VC) (S : List ℕ) (D : List (List ℕ)) : ℕ :=
  D.foldl (fun acc e => mA c.1 acc (QR c S e)) 0
def verifyR (c : VC) (r K : ℕ) (regs S : List ℕ) (D : List (List ℕ)) : Bool :=
  VER.wfS c.2.1 S && VER.wfProp c.2.1 r K S D && decide (sumRegsR c regs S = sumQR c S D)
def regsR (c : VC) (E : List (List ℕ)) : List ℕ :=
  (List.range c.2.1).map (fun v => E.foldl (fun acc e => mA c.1 acc (PvR c v e)) 0)
theorem mA_lt (p a b : ℕ) : mA p a b < pm p := Nat.mod_lt _ (pm_pos p)
theorem mS_lt (p a b : ℕ) : mS p a b < pm p := Nat.mod_lt _ (pm_pos p)
theorem mM_lt (p a b : ℕ) : mM p a b < pm p := Nat.mod_lt _ (pm_pos p)
theorem foldl_mA_lt {α : Type} (p : ℕ) (g : α → ℕ) (l : List α) (a : ℕ) (ha : a < pm p) :
    l.foldl (fun acc x => mA p acc (g x)) a < pm p := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih _ (mA_lt _ _ _)
theorem foldl_mM_lt {α : Type} (p : ℕ) (g : α → ℕ) (l : List α) (a : ℕ) (ha : a < pm p) :
    l.foldl (fun acc x => mM p acc (g x)) a < pm p := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih _ (mM_lt _ _ _)
theorem thN_lt (c : VC) (t j : ℕ) : thN c t j < pm c.1 := by
  unfold thN; split_ifs
  · exact Nat.mod_lt _ (pm_pos _)
  · exact pm_pos _
theorem sR_lt (c : VC) (t : ℕ) (e : List ℕ) : sR c t e < pm c.1 :=
  foldl_mA_lt _ _ _ _ (pm_pos _)
theorem prodAffR_lt (c : VC) (e : List ℕ) : prodAffR c e < pm c.1 :=
  foldl_mM_lt _ _ _ _ (Nat.mod_lt _ (pm_pos _))
theorem PvR_lt (c : VC) (v : ℕ) (e : List ℕ) : PvR c v e < pm c.1 := by
  unfold PvR; split_ifs
  · exact mM_lt _ _ _
  · exact pm_pos _
theorem QR_lt (c : VC) (S e : List ℕ) : QR c S e < pm c.1 := foldl_mA_lt _ _ _ _ (pm_pos _)
theorem sumRegsR_lt (c : VC) (regs S : List ℕ) : sumRegsR c regs S < pm c.1 :=
  foldl_mA_lt _ _ _ _ (pm_pos _)
theorem sumQR_lt (c : VC) (S : List ℕ) (D : List (List ℕ)) : sumQR c S D < pm c.1 :=
  foldl_mA_lt _ _ _ _ (pm_pos _)
section Transfer
variable {p : ℕ} [hp : Fact p.Prime]
theorem cast_modpm (a : ℕ) : (((a % pm p : ℕ)) : ZMod p) = a := by
  rw [pm_prime p, ZMod.natCast_mod]
theorem cast_mA (a b : ℕ) : ((mA p a b : ℕ) : ZMod p) = a + b := by
  unfold mA; rw [cast_modpm, Nat.cast_add]
theorem cast_mM (a b : ℕ) : ((mM p a b : ℕ) : ZMod p) = a * b := by
  unfold mM; rw [cast_modpm, Nat.cast_mul]
theorem cast_mS (a b : ℕ) : ((mS p a b : ℕ) : ZMod p) = a - b := by
  unfold mS
  rw [cast_modpm, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ (pm_pos p)).le, cast_modpm, pm_prime p,
    ZMod.natCast_self]
  ring
theorem cast_one_modpm : (((1 % pm p : ℕ)) : ZMod p) = 1 := by rw [cast_modpm, Nat.cast_one]
theorem cast_foldl_mA {α : Type} (g : α → ℕ) (G : α → ZMod p) (l : List α)
    (hg : ∀ x ∈ l, (g x : ZMod p) = G x) (a : ℕ) :
    ((l.foldl (fun acc x => mA p acc (g x)) a : ℕ) : ZMod p) = a + (l.map G).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)), cast_mA,
      hg x (List.mem_cons_self ..), List.map_cons, List.sum_cons, add_assoc]
theorem cast_foldl_mM {α : Type} (g : α → ℕ) (G : α → ZMod p) (l : List α)
    (hg : ∀ x ∈ l, (g x : ZMod p) = G x) (a : ℕ) :
    ((l.foldl (fun acc x => mM p acc (g x)) a : ℕ) : ZMod p) = a * (l.map G).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)), cast_mM,
      hg x (List.mem_cons_self ..), List.map_cons, List.prod_cons, mul_assoc]
theorem val_of_cast {a : ℕ} {x : ZMod p} (h : (a : ZMod p) = x) (ha : a < pm p) : x.val = a := by
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (by rwa [pm_prime p] at ha)]
theorem getD_map_cast {R : Type} [AddMonoidWithOne R] (l : List ℕ) (v : ℕ) :
    (l.map (Nat.cast : ℕ → R)).getD v 0 = ((l.getD v 0 : ℕ) : R) := by
  simp [List.getD_eq_getElem?_getD]
  cases l[v]? <;> simp
end Transfer
section TransferC
variable (c : VC) [Fact c.1.Prime] (th : ℕ → ℕ → ZMod c.1) (hth : ∀ t j, th t j = thN c t j)
include hth
theorem cast_sR (t : ℕ) (e : List ℕ) : ((sR c t e : ℕ) : ZMod c.1) = VER.sL th t e := by
  unfold sR VER.sL
  rw [cast_foldl_mA _ (th t) e (fun w _ => (hth t w).symm), Nat.cast_zero, zero_add]
theorem cast_prodAffR (e : List ℕ) :
    ((prodAffR c e : ℕ) : ZMod c.1) = VER.prodAffL th c.2.1 c.2.2.1 e := by
  unfold prodAffR VER.prodAffL
  rw [cast_foldl_mM _ (fun i => VER.affL th c.2.1 i e), cast_one_modpm, one_mul]
  intro i _
  unfold affR VER.affL
  rw [cast_mA, cast_sR c th hth, hth]
theorem cast_PvR (v : ℕ) (e : List ℕ) :
    ((PvR c v e : ℕ) : ZMod c.1) = VER.PvL th c.2.1 c.2.2.1 v e := by
  unfold PvR VER.PvL
  have hc : e.contains v = true ↔ v ∈ e := by simp
  by_cases hv : v ∈ e
  · rw [if_pos (hc.2 hv), if_pos hv, cast_mM, cast_mS, cast_mM, cast_mM, cast_sR c th hth,
      cast_sR c th hth, cast_prodAffR c th hth, hth, hth]
  · rw [if_neg (fun h => hv (hc.1 h)), if_neg hv, Nat.cast_zero]
theorem val_PvL (v : ℕ) (e : List ℕ) : (VER.PvL th c.2.1 c.2.2.1 v e).val = PvR c v e :=
  val_of_cast (cast_PvR c th hth v e) (PvR_lt c v e)
theorem cast_QR (S e : List ℕ) : ((QR c S e : ℕ) : ZMod c.1) = VER.QL th c.2.1 c.2.2.1 S e := by
  unfold QR VER.QL
  rw [cast_foldl_mA _ (fun v => VER.PvL th c.2.1 c.2.2.1 v e) S
    (fun v _ => cast_PvR c th hth v e), Nat.cast_zero, zero_add]
theorem subEdgeR_map (regs : List ℕ) (e : List ℕ) :
    (subEdgeR c regs e).map (Nat.cast : ℕ → ZMod c.1) =
      VER.subEdgeL th c.2.1 c.2.2.1 (regs.map Nat.cast) e := by
  unfold subEdgeR VER.subEdgeL
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply]
  rw [cast_mS (p := c.1), getD_map_cast, cast_PvR c th hth]
theorem subEdgesR_map (regs : List ℕ) (D : List (List ℕ)) :
    (subEdgesR c regs D).map (Nat.cast : ℕ → ZMod c.1) =
      VER.subEdgesL th c.2.1 c.2.2.1 (regs.map Nat.cast) D := by
  unfold subEdgesR VER.subEdgesL
  induction D generalizing regs with
  | nil => rfl
  | cons e D ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, subEdgeR_map c th hth]
theorem regsR_map (E : List (List ℕ)) :
    (regsR c E).map (Nat.cast : ℕ → ZMod c.1) = VER.regsL th c.2.1 c.2.2.1 E := by
  unfold regsR VER.regsL
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply]
  rw [cast_foldl_mA _ (VER.PvL th c.2.1 c.2.2.1 v) E (fun e _ => cast_PvR c th hth v e),
    Nat.cast_zero, zero_add]
theorem verifyR_eq (r K : ℕ) (regs S : List ℕ) (D : List (List ℕ)) :
    verifyR c r K regs S D = VER.verifyL th c.2.1 c.2.2.1 r K (regs.map Nat.cast) S D := by
  unfold verifyR VER.verifyL
  congr 1
  have h1 : ((sumRegsR c regs S : ℕ) : ZMod c.1) =
      (S.map (fun v => (regs.map (Nat.cast : ℕ → ZMod c.1)).getD v 0)).sum := by
    unfold sumRegsR
    rw [cast_foldl_mA _ (fun v => (regs.map (Nat.cast : ℕ → ZMod c.1)).getD v 0) S
      (fun v _ => (getD_map_cast regs v).symm), Nat.cast_zero, zero_add]
  have h2 : ((sumQR c S D : ℕ) : ZMod c.1) = (D.map (VER.QL th c.2.1 c.2.2.1 S)).sum := by
    unfold sumQR
    rw [cast_foldl_mA _ (VER.QL th c.2.1 c.2.2.1 S) D (fun e _ => cast_QR c th hth S e),
      Nat.cast_zero, zero_add]
  rw [← h1, ← h2]
  have l1 := sumRegsR_lt c regs S
  have l2 := sumQR_lt c S D
  rw [pm_prime] at l1 l2
  simp only [decide_eq_decide]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2]
end TransferC
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open HypRecov HypRecov.PR HypRecov.ORC HypRecov.GF HypRecov.SYN
theorem natOfBits_ofFn_getD (B : ℕ) : ∀ (l : List Bool),
    natOfBits (List.ofFn fun j : Fin B => l.getD j.val false) = natOfBits (l.take B) := by
  induction B with
  | zero => intro l; simp [natOfBits]
  | succ B ih =>
    intro l
    rw [List.ofFn_succ]
    cases l with
    | nil =>
      have := ih []
      simp only [List.getD_nil, List.take_nil] at this ⊢
      simp only [natOfBits, this]
      rfl
    | cons a l =>
      have := ih l
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
        List.take_succ_cons] at this ⊢
      simp only [natOfBits, this]
theorem natOfBits_coinFn (ρ : List Bool) (o B : ℕ) :
    natOfBits (bitsOf (coinFn ρ o B 1 0)) = natOfBits (sliceB ρ o B) := by
  have h : bitsOf (coinFn ρ o B 1 0) = List.ofFn fun j : Fin B => (ρ.drop o).getD j.val false := by
    unfold bitsOf coinFn
    congr 1
    funext j
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp only [Fin.val_zero, zero_mul, add_zero]
    cases (ρ[o + j.val]?.getD false) <;> simp
  rw [h, natOfBits_ofFn_getD]
  rfl
def ctxP (p n r k Tq : ℕ) (ρ : List Bool) : VC :=
  (p, n, qv r k, nPrimeCoins n r k Tq, parBits n r k Tq, ρ)
theorem thP_eq (p n r k Tq : ℕ) (ρ : List Bool) (hp : 0 < p) (t j : ℕ) :
    thP p n r k Tq ρ t j = (thN (ctxP p n r k Tq ρ) t j : ZMod p) := by
  unfold thP thN ctxP
  simp only
  split_ifs with h
  · unfold parAt
    rw [natOfBits_coinFn, pm_of_pos hp, ZMod.natCast_mod]
    rfl
  · exact Nat.cast_zero.symm
theorem orcPrime_eq' (n r k Tq : ℕ) (ρ : List Bool) :
    orcPrime n r k Tq ρ = IMPL.PR.pickPrimeL (verP n r k Tq) ((List.range (pTrials n r k Tq)).map
      (fun i => sliceB ρ (i * pBits n r k Tq) (pBits n r k Tq))) := by
  unfold orcPrime
  rw [IMPL.PR.pickPrime_eq]
  unfold IMPL.PR.pickPrimeL
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
  unfold cand
  congr 2
  rw [← natOfBits_coinFn]
  congr 2
  funext j
  unfold coinFn
  simp only [Fin.val_zero, zero_mul, add_zero, zero_add]
def verRegsR (c : VC) (nS : ℕ) (vals : List ℕ) : List ℕ :=
  (List.range c.2.1).map (fun v => vals.getD (nS + v) 0 % pm c.1)
def ctxOf (n r k Tq : ℕ) (ρ : List Bool) : VC := ctxP (orcPrime n r k Tq ρ) n r k Tq ρ
def verCheckR (c : VC) (r K nS : ℕ) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ)
    (L : List (List ℕ)) : Bool :=
  verifyR c r K (subEdgesR c (verRegsR c nS vals) D) S L
theorem verRegsR_map (p n r k Tq : ℕ) (ρ : List Bool) [Fact p.Prime] (vals : List ℕ) :
    (verRegsR (ctxP p n r k Tq ρ) (nSyn n r k) vals).map (Nat.cast : ℕ → ZMod p) =
      verRegs p n r k vals := by
  unfold verRegsR verRegs ctxP
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply]
  exact cast_modpm _
theorem verCheck_eqP (p n r k Tq : ℕ) [hp : Fact p.Prime] (ρ : List Bool) (vals : List ℕ)
    (D : List (List ℕ)) (S : List ℕ) (L : List (List ℕ)) :
    verCheck p n r k Tq ρ vals D S L =
      verCheckR (ctxP p n r k Tq ρ) r (k - 1) (nSyn n r k) vals D S L := by
  have hth : ∀ t j, thP p n r k Tq ρ t j = thN (ctxP p n r k Tq ρ) t j :=
    fun t j => thP_eq p n r k Tq ρ hp.out.pos t j
  have : Fact (ctxP p n r k Tq ρ).1.Prime := hp
  have h1 := verifyR_eq (ctxP p n r k Tq ρ) (thP p n r k Tq ρ) hth r (k - 1)
    (subEdgesR (ctxP p n r k Tq ρ) (verRegsR (ctxP p n r k Tq ρ) (nSyn n r k) vals) D) S L
  have h2 := subEdgesR_map (ctxP p n r k Tq ρ) (thP p n r k Tq ρ) hth
    (verRegsR (ctxP p n r k Tq ρ) (nSyn n r k) vals) D
  have h3 := verRegsR_map p n r k Tq ρ vals
  unfold verCheckR
  rw [h1]
  unfold verCheck
  congr 1
  rw [h2, ← h3]
  rfl
theorem verCheck_eq (n r k Tq : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ))
    (S : List ℕ) (L : List (List ℕ)) :
    verCheck (orcPrime n r k Tq ρ) n r k Tq ρ vals D S L =
      verCheckR (ctxOf n r k Tq ρ) r (k - 1) (nSyn n r k) vals D S L :=
  verCheck_eqP (orcPrime n r k Tq ρ) n r k Tq ρ vals D S L
def decGB (n r k : ℕ) (vals : List ℕ) (v j : ℕ) : List Bool :=
  if v < n ∧ j < 2 * (k - 1) then
    (List.range (Fd n r)).map (fun t => decide (vals.getD (synIdx n r k v j t) 0 ≠ 0))
  else gfZero (levB n r)
def fcvB (n r v j : ℕ) (C : List ℕ) : List Bool := ((gLD n r).fcValL r v j C).val
def synRB (n r k : ℕ) (vals : List ℕ) (D : List (List ℕ)) (v j : ℕ) : List Bool :=
  gfAdd (decGB n r k vals v j) (D.foldl (fun acc C => gfAdd acc (fcvB n r v j C)) (gfZero (levB n r)))
def TsB (n r k : ℕ) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ) : List (List Bool) :=
  (List.range (2 * (k - 1))).map (fun j =>
    ((List.range n).filter (fun v => decide (v ∈ S))).foldl
      (fun acc v => gfAdd acc (synRB n r k vals D v j)) (gfZero (levB n r)))
theorem val_decG (n r k : ℕ) (vals : List ℕ) (v j : ℕ) :
    (decG n r k vals v j).val = decGB n r k vals v j := by
  unfold decG decGB
  split_ifs
  · unfold mkG
    apply List.ext_getElem (by simp [Fd])
    intro i h1 h2
    simp
  · rfl
theorem val_foldl_add {α : Type} {l : ℕ} (f : α → G l) (xs : List α) (a : G l) :
    (xs.foldl (fun acc x => acc + f x) a).val = xs.foldl (fun acc x => gfAdd acc (f x).val) a.val := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl
theorem sum_map_eq_foldl {α : Type} {l : ℕ} (f : α → G l) (xs : List α) :
    (xs.map f).sum = xs.foldl (fun acc x => acc + f x) 0 := by
  have h : ∀ a : G l, xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum := by
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  rw [h, zero_add]
theorem val_sum_map {α : Type} {l : ℕ} (f : α → G l) (xs : List α) :
    ((xs.map f).sum).val = xs.foldl (fun acc x => gfAdd acc (f x).val) (gfZero l) := by
  rw [sum_map_eq_foldl, val_foldl_add]; rfl
theorem val_synR (n r k : ℕ) (vals : List ℕ) (D : List (List ℕ)) (v j : ℕ) :
    (synR n r k vals D v j).val = synRB n r k vals D v j := by
  unfold synR synRB
  show gfAdd _ _ = _
  rw [val_decG, val_sum_map]
  rfl
def fcdT (n r Kb : ℕ) (T : List (G (levB n r))) (S : List ℕ) : Option (List (List ℕ)) := do
  let M ← outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r)
    ((gLD n r).innerDec n r) ((gLD n r).alphaL r) r Kb T
  if M.all (fun p => p.1.any (fun v => decide (v ∈ S)) && p.1.any (fun v => decide (v ∉ S)) &&
      p.2 == (gLD n r).alphaL r (p.1.filter (fun v => decide (v ∈ S))) *
        (gLD n r).alphaL r (p.1.filter (fun v => decide (v ∉ S))))
  then some ((M.map Prod.fst).mergeSort (fun a b => decide (a ≤ b))) else none
theorem gFullCutDec_eq (n r Kb : ℕ) (R : ℕ → ℕ → G (levB n r)) (S : List ℕ) :
    gFullCutDec n r Kb R S = fcdT n r Kb ((List.range (2 * Kb)).map (fun j =>
      (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => R v j)).sum)) S := rfl
abbrev FcdIn : Type := ℕ × ℕ × ℕ × List (List Bool) × List ℕ
def fcdB (x : FcdIn) : Option (List (List ℕ)) :=
  fcdT x.1 x.2.1 x.2.2.1 (x.2.2.2.1.map (IMPL.GFB.mkB (levB x.1 x.2.1))) x.2.2.2.2
def orcQueryR (n r k Tq : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ) :
    Option (List (List ℕ)) :=
  if (fcdB (n, r, k - 1, TsB n r k vals D (canonS n S), canonS n S)).isSome &&
      verCheckR (ctxOf n r k Tq ρ) r (k - 1) (nSyn n r k) vals D (canonS n S)
        ((fcdB (n, r, k - 1, TsB n r k vals D (canonS n S), canonS n S)).getD [])
  then fcdB (n, r, k - 1, TsB n r k vals D (canonS n S), canonS n S) else none
theorem TsB_eq (n r k : ℕ) (vals : List ℕ) (D : List (List ℕ)) (S : List ℕ) :
    (TsB n r k vals D S).map (IMPL.GFB.mkB (levB n r)) = (List.range (2 * (k - 1))).map (fun j =>
      (((List.range n).filter (fun v => decide (v ∈ S))).map (fun v => synR n r k vals D v j)).sum) := by
  unfold TsB
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← IMPL.GFB.mkB_val ((((List.range n).filter (fun v => decide (v ∈ S))).map
    (fun v => synR n r k vals D v j)).sum), val_sum_map]
  simp only [val_synR]
theorem orcQuery_eq (n r k Tq : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ))
    (S : List ℕ) : orcQuery n r k Tq ρ vals D S = orcQueryR n r k Tq ρ vals D S := by
  have hf : fcdB (n, r, k - 1, TsB n r k vals D (canonS n S), canonS n S) =
      gFullCutDec n r (k - 1) (synR n r k vals D) (canonS n S) := by
    rw [gFullCutDec_eq]; unfold fcdB; simp only; rw [TsB_eq]
  unfold orcQuery orcQueryR
  rw [hf]
  cases gFullCutDec n r (k - 1) (synR n r k vals D) (canonS n S) with
  | none => simp
  | some L => simp only [Option.isSome_some, Bool.true_and, Option.getD_some, verCheck_eq]
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open HypRecov HypRecov.PR HypRecov.ORC HypRecov.MEAS
def zinv (p a : ℕ) : ℕ := (zOps p).inv a
def mobN (p : ℕ) (f : List ℕ → ℕ) (B : List ℕ) : ℕ :=
  (B.sublists').foldl (fun acc C =>
    if (B.length - C.length) % 2 = 0 then mA p acc (f C) else mS p acc (f C)) 0
def gOddN (p r q : ℕ) (f : List ℕ → ℕ) (A : List ℕ) : ℕ :=
  (A.sublists').foldl (fun acc B =>
    mA p acc (mM p (mobN p f B) (zinv p ((r - B.length).choose (q - B.length))))) 0
theorem gOddN_lt (p r q : ℕ) (f : List ℕ → ℕ) (A : List ℕ) : gOddN p r q f A < pm p :=
  foldl_mA_lt _ _ _ _ (pm_pos _)
section Transfer
variable {p : ℕ} [hp : Fact p.Prime]
theorem cast_zinv (a : ℕ) : ((zinv p a : ℕ) : ZMod p) = ((a : ZMod p))⁻¹ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h := (zHom p).inv (a : ZMod p)
  have e1 : ((a : ZMod p)⁻¹).val = (zOps p).inv ((a : ZMod p).val) := h
  have e2 : (zOps p).inv ((a : ZMod p).val) = zinv p a := by
    rw [ZMod.val_natCast]
    unfold zinv zOps
    simp only [pm_prime p, Nat.mod_mod]
  rw [← e2, ← e1, ZMod.natCast_zmod_val]
theorem cast_mobN (f : List ℕ → ℕ) (F : List ℕ → ZMod p) (hf : ∀ C, (f C : ZMod p) = F C)
    (B : List ℕ) : ((mobN p f B : ℕ) : ZMod p) = mobL F B := by
  unfold mobN mobL
  have key : ∀ (l : List (List ℕ)) (a : ℕ),
      ((l.foldl (fun acc C => if (B.length - C.length) % 2 = 0 then mA p acc (f C)
        else mS p acc (f C)) a : ℕ) : ZMod p) =
        a + (l.map (fun C => ((-1 : ℤ) ^ (B.length - C.length)) • F C)).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons C l ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      split_ifs with h
      · rw [cast_mA, hf, Even.neg_one_pow (Nat.even_iff.2 h), one_smul]
      · rw [cast_mS, hf, Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_zsmul, sub_eq_add_neg]
  rw [key, Nat.cast_zero, zero_add]
theorem cast_gOddN (r q : ℕ) (f : List ℕ → ℕ) (F : List ℕ → ZMod p)
    (hf : ∀ C, (f C : ZMod p) = F C) (A : List ℕ) :
    ((gOddN p r q f A : ℕ) : ZMod p) = gOddL r q F A := by
  unfold gOddN gOddL
  rw [cast_foldl_mA _ (fun B => mobL F B / ((((r - B.length).choose (q - B.length)) : ℕ) : ZMod p)),
    Nat.cast_zero, zero_add]
  intro B _
  rw [cast_mM, cast_mobN f F hf, cast_zinv, div_eq_mul_inv]
theorem val_gOddL (r q : ℕ) (f : List ℕ → ℕ) (F : List ℕ → ZMod p)
    (hf : ∀ C, (f C : ZMod p) = F C) (A : List ℕ) : (gOddL r q F A).val = gOddN p r q f A :=
  val_of_cast (cast_gOddN r q f F hf A) (gOddN_lt p r q f A)
end Transfer
theorem gOddL_map {α β 𝕜 : Type} [DecidableEq α] [DecidableEq β] [Field 𝕜] (r q : ℕ)
    (g : α → β) (G : List β → 𝕜) (l : List α) :
    gOddL r q (fun C => G (C.map g)) l = gOddL r q G (l.map g) := by
  unfold gOddL mobL
  rw [List.sublists'_map, List.map_map]
  congr 1
  refine List.map_congr_left fun B _ => ?_
  simp only [Function.comp_apply, List.sublists'_map, List.map_map, List.length_map]
  congr 2
  refine List.map_congr_left fun C _ => ?_
  simp
theorem toFinL_map_val (n : ℕ) (A : List ℕ) :
    (toFinL n A).map Fin.val = A.filter (fun i => decide (i < n)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold toFinL at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    by_cases h : a < n
    · simp only [h, dite_true, decide_true, if_true, List.map_cons, ih]
    · simp only [h, dite_false, decide_false, Bool.false_eq_true, if_false, ih]
def verGR (c : VC) (r q v : ℕ) (A : List ℕ) : ℕ :=
  gOddN c.1 r q (PvR c v) (A.filter (fun i => decide (i < c.2.1)))
theorem verGP_eq (p : ℕ) [hp : Fact p.Prime] (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ) :
    verGP p n r k Tq ρ v A = verGR (ctxP p n r k Tq ρ) r (qv r k) v A := by
  have hth : ∀ t j, thP p n r k Tq ρ t j = thN (ctxP p n r k Tq ρ) t j :=
    fun t j => thP_eq p n r k Tq ρ hp.out.pos t j
  have : Fact (ctxP p n r k Tq ρ).1.Prime := hp
  unfold verGP pvF
  rw [gOddL_map r (qv r k) Fin.val (fun C => VER.PvL (thP p n r k Tq ρ) n (qv r k) v C),
    toFinL_map_val]
  exact val_gOddL (p := p) r (qv r k) (PvR (ctxP p n r k Tq ρ) v) _
    (fun C => cast_PvR (ctxP p n r k Tq ρ) (thP p n r k Tq ρ) hth v C) _
theorem verG_eq (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ) :
    verG n r k Tq ρ v A = verGR (ctxOf n r k Tq ρ) r (qv r k) v A :=
  verGP_eq (orcPrime n r k Tq ρ) n r k Tq ρ v A
def orcGR (n r k Tq : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < nSyn n r k then
    synG n r k (i / Fd n r / (2 * (k - 1))) (i / Fd n r % (2 * (k - 1))) (i % Fd n r) A
  else verGR (ctxOf n r k Tq ρ) r (qv r k) (i - nSyn n r k) A
theorem orcG_eq (n r k Tq : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) :
    orcG n r k Tq ρ i A = orcGR n r k Tq ρ i A := by
  unfold orcG orcGR
  split_ifs
  · rfl
  · exact verG_eq n r k Tq ρ _ A
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS HypRecov.GF
theorem kU_pl : PL (fun q : ℕ × ℕ => wG q.2) (fun q => 3 ^ (q.2 - q.1)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    encUnary := by
  have hsub : PL (fun q : ℕ × ℕ => wG q.2) (fun q => q.2 - q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.of_LS (LS.sub' LS.snd LS.fst)
  have hu : PL (fun q : ℕ × ℕ => wG q.2) (fun q => q.2 - q.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encUnary :=
    PL.natToUnary.comp hsub (sz' := fun n => n) ⟨1, fun q => by
      have := l_le_wG q.2; dsimp only; omega⟩
  exact PL.natToUnary.comp (PL.ls (LS.powU 3) hu) (sz' := fun n => n) ⟨1, fun q => by
    have : 3 ^ (q.2 - q.1) ≤ 3 ^ q.2 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have := d_le_wG q.2
    have h2 : d q.2 = 2 * 3 ^ q.2 := rfl
    dsimp only; omega⟩
def blk (k : ℕ) (bit : Bool) : List Bool := bit :: List.replicate (k - 1) false
theorem length_blk (k : ℕ) (bit : Bool) (hk : 1 ≤ k) : (blk k bit).length = k := by
  simp [blk]; omega
theorem getElem_blk' (k : ℕ) (bit : Bool) (i : ℕ) (h : i < (blk k bit).length) :
    (blk k bit)[i] = if i = 0 then bit else false := by
  unfold blk at *; cases i <;> simp
theorem length_flatMap_blk (k : ℕ) (hk : 1 ≤ k) (L : List Bool) :
    (L.flatMap (blk k)).length = L.length * k := by
  induction L with
  | nil => simp
  | cons b L ih => rw [List.flatMap_cons, List.length_append, ih, length_blk k b hk]; simp; ring
theorem flatMap_blk_getElem (k : ℕ) (hk : 1 ≤ k) (L : List Bool) (j : ℕ)
    (h : j < (L.flatMap (blk k)).length) :
    (L.flatMap (blk k))[j] = if j % k = 0 then L.getD (j / k) false else false := by
  induction L generalizing j with
  | nil => simp at h
  | cons bit L ih =>
    have hl := length_blk k bit hk
    simp only [List.flatMap_cons] at h ⊢
    by_cases hj : j < k
    · rw [List.getElem_append_left (by omega), getElem_blk', Nat.mod_eq_of_lt hj,
        Nat.div_eq_of_lt hj]
      by_cases h0 : j = 0 <;> simp [h0]
    · obtain ⟨t, rfl⟩ : ∃ t, j = t + k := ⟨j - k, by omega⟩
      have h' : t + k - (blk k bit).length < (L.flatMap (blk k)).length := by
        rw [List.length_append] at h; omega
      rw [List.getElem_append_right (by omega), ih _ h', hl, Nat.add_sub_cancel,
        Nat.add_mod_right, Nat.add_div_right _ (by omega : 0 < k)]
      simp
theorem take_append_take' (l₁ l₂ : List Bool) (n : ℕ) :
    (l₁.take n ++ l₂).take n = (l₁ ++ l₂).take n := by
  simp only [List.take_append, List.take_take, List.length_take, min_self]
  rcases le_total n l₁.length with h | h
  · simp [Nat.sub_eq_zero_of_le h, min_eq_left h]
  · simp [min_eq_right h]
theorem foldl_blk (D k : ℕ) (L s : List Bool) :
    L.foldl (fun acc bit => (acc ++ blk k bit).take D) (s.take D) =
      (s ++ L.flatMap (blk k)).take D := by
  induction L generalizing s with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, take_append_take', ih, List.flatMap_cons, List.append_assoc]
theorem getD_gfFit {l i : ℕ} (bs : List Bool) (h : i < d l) :
    (gfFit l bs).getD i false = bs.getD i false := by
  unfold gfFit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]
  rcases lt_or_ge i bs.length with h' | h'
  · rw [List.getElem?_append_left h']
  · rw [List.getElem?_append_right h', List.getElem?_eq_none h']
    simp only [List.getElem?_replicate]
    split <;> rfl
theorem gfEmb_eq (a b : ℕ) (x : List Bool) :
    gfEmb a b x = ((gfFit b x).flatMap (blk (3 ^ (b - a)))).take (d b) := by
  have hk : 1 ≤ 3 ^ (b - a) := Nat.one_le_pow _ _ (by norm_num)
  apply List.ext_getElem
  · rw [length_gfEmb, List.length_take, length_flatMap_blk _ hk, length_gfFit]
    exact (min_eq_left (Nat.le_mul_of_pos_right _ hk)).symm
  · intro j h1 h2
    rw [length_gfEmb] at h1
    rw [List.getElem_take, flatMap_blk_getElem _ hk]
    simp only [gfEmb, List.getElem_map, List.getElem_range]
    split_ifs with hm
    · rw [getD_gfFit]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
    · rfl
theorem gfEmb_pl : PL (fun q : ℕ × ℕ × List Bool => wG q.2.1) (fun q => gfEmb q.1 q.2.1 q.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat eB)) eB := by
  let S := fun q : ℕ × ℕ × List Bool => wG q.2.1
  let E := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat eB)
  have ha : PL S (fun q => q.1) E Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hb : PL S (fun q => q.2.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
  have hx : PL S (fun q => q.2.2) E eB := PL.snd' (PL.snd' PL.id)
  have hk : PL S (fun q => 3 ^ (q.2.1 - q.1)) E encUnary := kU_pl.comp_le (ha.prod hb) fun _ => le_rfl
  have hD : PL S (fun q => d q.2.1) E encUnary := PL.dU.comp_le hb fun _ => le_rfl
  have hxx : PL S (fun q => gfFit q.2.1 q.2.2) E eB := gfFit_pl.comp_le (hb.prod hx) fun _ => le_rfl
  have hstep : PL (fun _ : ((ℕ × ℕ) × List Bool) × Bool => 0)
      (fun y => (y.1.2 ++ (y.2 :: List.replicate y.1.1.2 false)).take y.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) eB) encBool) eB :=
    PL.of_LS (LS.take.comp ((LS.append.comp ((LS.snd.comp LS.fst).prod (LS.cons.comp (LS.snd.prod
      ((LS.replicateU false).comp (LS.snd.comp (LS.fst.comp LS.fst))))))).prod
      (LS.fst.comp (LS.fst.comp LS.fst))))
  have hfold := PL.foldlWith (encP := encPair encUnary encUnary) (encA := encBool) (encL := eB)
    (encB := eB) (par := fun q : ℕ × ℕ × List Bool => (d q.2.1, 3 ^ (q.2.1 - q.1) - 1))
    (list := fun q : ℕ × ℕ × List Bool => gfFit q.2.1 q.2.2)
    (init := fun _ : ℕ × ℕ × List Bool => ([] : List Bool)) (step := fun (pk : ℕ × ℕ) (acc : List Bool) (bit : Bool) =>
      (acc ++ (bit :: List.replicate pk.2 false)).take pk.1)
    (hD.prod (PL.ls LS.unaryPred hk)) hxx (PL.const []) hstep
    ⟨1, fun q i _ => by
      have := foldl_take_inv (fun s : List Bool => s.length ≤ d q.2.1)
        (fun acc bit => (acc ++ (bit :: List.replicate (3 ^ (q.2.1 - q.1) - 1) false)).take (d q.2.1))
        (gfFit q.2.1 q.2.2) [] (by simp) (fun s _ _ _ => by simp) i
      have := d_le_wG q.2.1
      rw [length_eB]
      simp only [S] at *
      unfold wG at *
      omega⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  refine hfold.congr fun q => ?_
  have := foldl_blk (d q.2.1) (3 ^ (q.2.1 - q.1)) (gfFit q.2.1 q.2.2) []
  simp only [List.take_nil, List.nil_append] at this
  rw [gfEmb_eq]
  exact this
def coordStep (k : ℕ) (s : List Bool × List Bool) (_ : Bool) : List Bool × List Bool :=
  (s.1.drop k, s.2 ++ [s.1.headD false])
theorem coord_fold (k : ℕ) (z : List Bool) (i : ℕ) :
    (List.replicate i true).foldl (coordStep k) (z, []) =
      (z.drop (i * k), (List.range i).map fun t => z.getD (t * k) false) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, coordStep, List.drop_drop, List.range_succ,
      List.map_append, List.map_cons, List.map_nil]
    rw [← getD_eq_headD_drop, Nat.add_mul, Nat.one_mul]
theorem drop_min_length (y : List Bool) (j : ℕ) : y.drop (min j y.length) = y.drop j := by
  rcases le_total j y.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
theorem gfCoord_eq (a b : ℕ) (y : List Bool) (j : ℕ) :
    gfCoord a b y j = ((List.replicate (d a) true).foldl (coordStep (3 ^ (b - a)))
      (y.drop (min j y.length), [])).2 := by
  rw [coord_fold, drop_min_length]
  simp only [gfCoord]
  apply List.map_congr_left
  intro t _
  rw [getD_eq_headD_drop, getD_eq_headD_drop, List.drop_drop, Nat.add_comm]
theorem gfCoord_pl : PL (fun q : ℕ × ℕ × List Bool × ℕ => wG q.1 + wG q.2.1)
    (fun q => gfCoord q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair eB Turing.MultiTapeTM.encNat))) eB := by
  let S := fun q : ℕ × ℕ × List Bool × ℕ => wG q.1 + wG q.2.1
  let E := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair eB Turing.MultiTapeTM.encNat))
  have ha : PL S (fun q => q.1) E Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hb : PL S (fun q => q.2.1) E Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
  have hy : PL S (fun q => q.2.2.1) E eB := PL.fst' (PL.snd' (PL.snd' PL.id))
  have hj : PL S (fun q => q.2.2.2) E Turing.MultiTapeTM.encNat := PL.snd' (PL.snd' (PL.snd' PL.id))
  have hk : PL S (fun q => 3 ^ (q.2.1 - q.1)) E encUnary :=
    kU_pl.comp_le (ha.prod hb) fun q => by simp only [S]; omega
  have hD : PL S (fun q => d q.1) E encUnary := PL.dU.comp_le ha fun q => by simp only [S]; omega
  have hlen : PL S (fun q => q.2.2.1.length) E Turing.MultiTapeTM.encNat := PL.ls LS.lenN hy
  have hmin : PL S (fun q => min q.2.2.2 q.2.2.1.length) E Turing.MultiTapeTM.encNat :=
    (PL.ite (PL.ls₂ LS.natLe hj hlen) hj hlen).congr fun q => by
      simp only [decide_eq_true_eq]; split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
  have hminU : PL S (fun q => min q.2.2.2 q.2.2.1.length) E encUnary :=
    PL.natToUnary.comp hmin (sz' := fun n => n) ⟨1, fun q => by
      have h1 : min q.2.2.2 q.2.2.1.length ≤ q.2.2.1.length := min_le_right _ _
      have h2 : (E q).length = 2 * (Turing.MultiTapeTM.encNat q.1).length + 1 + (2 * (Turing.MultiTapeTM.encNat q.2.1).length + 1 +
          (2 * (eB q.2.2.1).length + 1 + (Turing.MultiTapeTM.encNat q.2.2.2).length)) := by
        simp only [E, length_encPair]
      rw [length_eB] at h2
      dsimp only; omega⟩
  have hinit : PL S (fun q => (q.2.2.1.drop (min q.2.2.2 q.2.2.1.length), ([] : List Bool))) E
      (encPair eB eB) := (PL.ls₂ LS.drop hy hminU).prod (PL.const [])
  have hstep : PL (fun _ : (ℕ × (List Bool × List Bool)) × Bool => 0)
      (fun y => coordStep y.1.1 y.1.2 y.2)
      (encPair (encPair encUnary (encPair eB eB)) encBool) (encPair eB eB) :=
    PL.of_LS ((LS.drop.comp ((LS.fst.comp (LS.snd.comp LS.fst)).prod (LS.fst.comp LS.fst))).prod
      (LS.snoc.comp ((LS.snd.comp (LS.snd.comp LS.fst)).prod
        ((LS.headD false).comp (LS.fst.comp (LS.snd.comp LS.fst))))))
  have hfold := PL.foldlWith (encP := encUnary) (encA := encBool) (encL := eB)
    (encB := encPair eB eB) (par := fun q : ℕ × ℕ × List Bool × ℕ => 3 ^ (q.2.1 - q.1))
    (list := fun q : ℕ × ℕ × List Bool × ℕ => List.replicate (d q.1) true)
    (init := fun q : ℕ × ℕ × List Bool × ℕ => (q.2.2.1.drop (min q.2.2.2 q.2.2.1.length), []))
    (step := coordStep) hk (PL.ls (LS.replicateU true) hD) hinit hstep
    ⟨3, fun q i _ => by
      rw [List.take_replicate, coord_fold, length_encPair, length_eB, length_eB]
      simp only [List.length_drop, List.length_map, List.length_range]
      have h1 : min i (d q.1) ≤ d q.1 := min_le_right _ _
      have := d_le_wG q.1
      have h2 : (E q).length = 2 * (Turing.MultiTapeTM.encNat q.1).length + 1 + (2 * (Turing.MultiTapeTM.encNat q.2.1).length + 1 +
          (2 * (eB q.2.2.1).length + 1 + (Turing.MultiTapeTM.encNat q.2.2.2).length)) := by
        simp only [E, length_encPair]
      rw [length_eB] at h2
      simp only [S]
      omega⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (PL.snd' hfold).congr fun q => (gfCoord_eq _ _ _ _).symm
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
def maxLen {R : Type} (A : List (List R)) : ℕ := (A.map List.length).foldr max 0
theorem le_maxLen {R : Type} {A : List (List R)} {r : List R} (h : r ∈ A) : r.length ≤ maxLen A := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)
def maxRow {R : Type} (rows : List (Row R)) : ℕ := (rows.map fun r => r.1.length).foldr max 0
theorem maxRow_le {R : Type} {rows : List (Row R)} {L : ℕ} (h : ∀ r ∈ rows, r.1.length ≤ L) :
    maxRow rows ≤ L := by
  induction rows with
  | nil => simp [maxRow]
  | cons a rows ih =>
    simp only [maxRow, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a (List.mem_cons_self ..)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
theorem le_maxRow {R : Type} {rows : List (Row R)} {r : Row R} (h : r ∈ rows) :
    r.1.length ≤ maxRow rows := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
    simp only [maxRow, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)
variable {U : UFam}
def RowsOK (U : UFam) (p : U.Par) (L : ℕ) (rows : List (Row U.R)) : Prop :=
  ∀ r ∈ rows, (∀ e ∈ r.1, U.valid p e) ∧ U.valid p r.2 ∧ r.1.length ≤ L
theorem eRow_le {p : U.Par} {L : ℕ} {r : Row U.R} (h : (∀ e ∈ r.1, U.valid p e) ∧ U.valid p r.2 ∧
    r.1.length ≤ L) : (eRow U r).length ≤ 6 * U.w p * (L + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := (encL_le h1).trans (Nat.mul_le_mul_right (2 * U.w p + 1) h3)
  have e2 := U.len_valid _ _ h2
  have := U.w_pos p
  rw [length_encPair]
  nlinarith
theorem eRows_le {p : U.Par} {L : ℕ} {rows : List (Row U.R)} (h : RowsOK U p L rows) :
    (eRows U rows).length ≤ 13 * (U.w p * (rows.length * (L + 1))) := by
  have := length_encList_le (eRow U) rows (b := 6 * U.w p * (L + 1)) fun r hr => eRow_le (h r hr)
  have hw := U.w_pos p
  have : rows.length ≤ U.w p * (rows.length * (L + 1)) := by
    calc rows.length ≤ rows.length * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U.w p * (rows.length * (L + 1)) := Nat.le_mul_of_pos_left _ hw
  nlinarith
theorem rowsOK_mono {p : U.Par} {L : ℕ} {l₁ l₂ : List (Row U.R)} (h : RowsOK U p L l₂)
    (hs : ∀ r ∈ l₁, r ∈ l₂) : RowsOK U p L l₁ := fun r hr => h r (hs r hr)
theorem rFwdStep_pl : PL (fun y : (U.Par × (Bool × List (Row U.R) × List (Row U.R))) × Bool =>
      U.w y.1.1 * ((y.1.2.2.1.length + 1) * (maxRow y.1.2.2.1 + 1)))
    (fun y => rFwdStep (U.ops y.1.1) y.1.2 y.2)
    (encPair (encPair U.encPar (eFwd U)) encBool) (eFwd U) := by
  let S := fun y : (U.Par × (Bool × List (Row U.R) × List (Row U.R))) × Bool =>
      U.w y.1.1 * ((y.1.2.2.1.length + 1) * (maxRow y.1.2.2.1 + 1))
  let E := encPair (encPair U.encPar (eFwd U)) encBool
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hs : PL S (fun y => y.1.2) E (eFwd U) := PL.snd' pl_fst
  have hb : PL S (fun y => y.1.2.1) E encBool := PL.fst' hs
  have hrows : PL S (fun y => y.1.2.2.1) E (eRows U) := PL.fst' (PL.snd' hs)
  have hpivs : PL S (fun y => y.1.2.2.2) E (eRows U) := PL.snd' (PL.snd' hs)
  have hw0 : ∀ y, U.w y.1.1 ≤ S y := fun y => Nat.le_mul_of_pos_right _ (by positivity)
  have hpv := rPivot_pl hpp hrows hw0
  have hf : PL (fun q : (U.Par × Row U.R) × Row U.R => U.w q.1.1 * (q.1.2.1.length + q.2.1.length + 1))
      (fun q => rElim (U.ops q.1.1) q.1.2 q.2) (encPair (encPair U.encPar (eRow U)) (eRow U))
      (eRow U) :=
    rElim_pl (PL.fst' pl_fst) (PL.snd' pl_fst) pl_snd fun _ => le_rfl
  have hmap := PL.mapWith (encP := encPair U.encPar (eRow U)) (enc := eRow U) (encB := eRow U)
    (par := fun y : (U.Par × (Bool × List (Row U.R) × List (Row U.R))) × Bool =>
      (y.1.1, (rPivot (U.ops y.1.1) y.1.2.2.1).2.1))
    (list := fun y : (U.Par × (Bool × List (Row U.R) × List (Row U.R))) × Bool =>
      (rPivot (U.ops y.1.1) y.1.2.2.1).2.2)
    hf (hpp.prod (PL.fst' (PL.snd' hpv))) (PL.snd' (PL.snd' hpv))
    ⟨2, fun y a ha => by
      obtain ⟨h1, h2, h3, -⟩ := pivInv_rPivot (U.ops y.1.1) y.1.2.2.1
      have hpl : (rPivot (U.ops y.1.1) y.1.2.2.1).2.1.1.length ≤ maxRow y.1.2.2.1 := by
        cases hc : (rPivot (U.ops y.1.1) y.1.2.2.1).1
        · rw [h3 hc]; simp
        · exact le_maxRow (h2 hc)
      have hal := le_maxRow (h1.subset ha)
      have : U.w y.1.1 * ((rPivot (U.ops y.1.1) y.1.2.2.1).2.1.1.length + a.1.length + 1) ≤
          2 * S y := by
        simp only [S]
        calc U.w y.1.1 * (_ + _ + 1) ≤ U.w y.1.1 * (2 * (maxRow y.1.2.2.1 + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ U.w y.1.1 * (2 * ((y.1.2.2.1.length + 1) * (maxRow y.1.2.2.1 + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
          _ = 2 * (U.w y.1.1 * ((y.1.2.2.1.length + 1) * (maxRow y.1.2.2.1 + 1))) := by ring
      dsimp only
      omega⟩
    ⟨13, fun y => by
      obtain ⟨h1, h2, h3, h4⟩ := pivInv_rPivot (U.ops y.1.1) y.1.2.2.1
      have hok : RowsOK U y.1.1 (maxRow y.1.2.2.1)
          ((rPivot (U.ops y.1.1) y.1.2.2.1).2.2.map fun a =>
            rElim (U.ops y.1.1) (rPivot (U.ops y.1.1) y.1.2.2.1).2.1 a) := by
        intro r hr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
        obtain ⟨v1, v2⟩ := rElim_valid (U.closed y.1.1) (rPivot (U.ops y.1.1) y.1.2.2.1).2.1 a
        refine ⟨v1, v2, ?_⟩
        rw [length_rElim]
        have hal := le_maxRow (h1.subset ha)
        have hpl : (rPivot (U.ops y.1.1) y.1.2.2.1).2.1.1.length ≤ maxRow y.1.2.2.1 := by
          cases hc : (rPivot (U.ops y.1.1) y.1.2.2.1).1
          · rw [h3 hc]; simp
          · exact le_maxRow (h2 hc)
        omega
      have hb := eRows_le hok
      have hl : ((rPivot (U.ops y.1.1) y.1.2.2.1).2.2.map fun a =>
          rElim (U.ops y.1.1) (rPivot (U.ops y.1.1) y.1.2.2.1).2.1 a).length ≤ y.1.2.2.1.length := by
        rw [List.length_map]; split_ifs at h4 <;> omega
      have : U.w y.1.1 * (((rPivot (U.ops y.1.1) y.1.2.2.1).2.2.map fun a =>
          rElim (U.ops y.1.1) (rPivot (U.ops y.1.1) y.1.2.2.1).2.1 a).length *
            (maxRow y.1.2.2.1 + 1)) ≤ S y :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      simp only [eRows] at hb
      simp only [S] at this ⊢
      omega⟩
  have hAux : PL S (fun y => rFwdAux (U.ops y.1.1) (rPivot (U.ops y.1.1) y.1.2.2.1) y.1.2) E (eFwd U) :=
    (PL.ite (PL.fst' hpv) ((PL.const true).prod (hmap.prod
      (PL.ls₂ LS.cons (PL.fst' (PL.snd' hpv)) hpivs)))
      ((PL.const false).prod (hrows.prod hpivs))).congr fun y => rfl
  exact (PL.ite hb hAux hs).congr fun y => rfl
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL
open Turing.MultiTapeTM HypRecov.LS UFam
variable {U : UFam}
theorem rDot_valid {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P) (r x : List R) :
    P (rDot O r x) := by
  unfold rDot
  have := foldl_inv (fun s : List R × R => (∀ e ∈ s.1, P e) ∧ P s.2) (rDotStep O) (r.map O.norm)
    (x.map O.norm, O.zero) ⟨fun e he => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact hc.norm a, hc.zero⟩
    (fun s a ha hs => by
      refine ⟨fun e he => hs.1 e (List.mem_of_mem_tail he), ?_⟩
      simp only [rDotStep]
      split_ifs
      · exact hs.2
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        refine hc.add _ _ hs.2 (hc.mul _ _ (hc.norm b) ?_)
        cases hl : s.1 with
        | nil => exact hc.zero
        | cons e l => exact hs.1 e (by rw [hl]; exact List.mem_cons_self ..))
  exact this.2
def FwdInv (U : UFam) (p : U.Par) (L m : ℕ) (s : Bool × List (Row U.R) × List (Row U.R)) : Prop :=
  RowsOK U p L s.2.1 ∧ RowsOK U p L s.2.2 ∧ s.2.1.length + s.2.2.length ≤ m
theorem fwdInv_step {p : U.Par} {L m : ℕ} (s : Bool × List (Row U.R) × List (Row U.R))
    (h : FwdInv U p L m s) (b : Bool) : FwdInv U p L m (rFwdStep (U.ops p) s b) := by
  obtain ⟨hr, hq, hc⟩ := h
  unfold rFwdStep
  split_ifs with hs
  · unfold rFwdAux
    obtain ⟨h1, h2, -, h4⟩ := pivInv_rPivot (U.ops p) s.2.1
    split_ifs with hf
    · have hpv := hr _ (h2 hf)
      refine ⟨fun r hr' => ?_, fun r hr' => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr'
        obtain ⟨v1, v2⟩ := rElim_valid (U.closed p) (rPivot (U.ops p) s.2.1).2.1 a
        have ha' := hr a (h1.subset ha)
        refine ⟨v1, v2, ?_⟩
        rw [length_rElim]
        omega
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact hpv
        · exact hq r hr'
      · simp only [hf, if_true] at h4
        simp only [List.length_map, List.length_cons]
        omega
    · exact ⟨hr, hq, hc⟩
  · exact ⟨hr, hq, hc⟩
theorem rAug_len {R : Type} (O : FOps R) (l : List (List R)) (bs : List R) (acc : List (Row R)) :
    (l.foldl (rAugStep O) (bs, acc)).2.length = acc.length + l.length := by
  induction l generalizing bs acc with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons]; simp only [rAugStep]; rw [ih]; simp; omega
theorem rAug_inv (p : U.Par) (A : List (List U.R)) (b : List U.R) (l : List (List U.R))
    (hl : ∀ r ∈ l, r ∈ A) :
    (l.foldl (rAugStep (U.ops p)) (b, [])).1.Sublist b ∧
      RowsOK U p (maxLen A) (l.foldl (rAugStep (U.ops p)) (b, [])).2 := by
  have := foldl_inv (fun s : List U.R × List (Row U.R) => s.1.Sublist b ∧ RowsOK U p (maxLen A) s.2)
    (rAugStep (U.ops p)) l (b, []) ⟨List.Sublist.refl _, by simp [RowsOK]⟩ (fun s row hrow hs => by
      refine ⟨(List.tail_sublist _).trans hs.1, fun r hr => ?_⟩
      simp only [rAugStep, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hs.2 r hr
      · refine ⟨valid_map_norm _ _, valid_norm _ _, ?_⟩
        rw [List.length_map]; exact le_maxLen (hl _ hrow))
  exact this
theorem rBack_len {R : Type} (O : FOps R) (l : List (Row R)) (x : List R) :
    (l.foldl (rBackStep O) x).length = x.length + l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp [rBackStep]; omega
theorem rAugStep_pl : PL (fun y : (U.Par × (List U.R × List (Row U.R))) × List U.R =>
      U.w y.1.1 * (y.2.length + 1))
    (fun y => rAugStep (U.ops y.1.1) y.1.2 y.2)
    (encPair (encPair U.encPar (encPair U.eL (eRows U))) U.eL) (encPair U.eL (eRows U)) := by
  let S := fun y : (U.Par × (List U.R × List (Row U.R))) × List U.R => U.w y.1.1 * (y.2.length + 1)
  let E := encPair (encPair U.encPar (encPair U.eL (eRows U))) U.eL
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hbs : PL S (fun y => y.1.2.1) E U.eL := PL.fst' (PL.snd' pl_fst)
  have hacc : PL S (fun y => y.1.2.2) E (eRows U) := PL.snd' (PL.snd' pl_fst)
  have hrow : PL S (fun y => y.2) E U.eL := pl_snd
  have hw0 : ∀ y, U.w y.1.1 ≤ S y := fun y => Nat.le_mul_of_pos_right _ (by omega)
  have hnew : PL S (fun y => ((y.2.map (U.ops y.1.1).norm,
      (U.ops y.1.1).norm (y.1.2.1.headD (U.ops y.1.1).zero)) : Row U.R)) E (eRow U) :=
    (mapNormC hpp hrow fun _ => le_rfl).prod (normC hpp (headDzC hbs (zeroC hpp hw0)) hw0)
  exact ((PL.ls LS.tail hbs).prod (PL.ls₂ LS.snoc hacc hnew)).congr fun y => rfl
theorem rBackStep_pl : PL (fun y : (U.Par × List U.R) × Row U.R =>
      U.w y.1.1 * (y.2.1.length + y.1.2.length + 1))
    (fun y => rBackStep (U.ops y.1.1) y.1.2 y.2)
    (encPair (encPair U.encPar U.eL) (eRow U)) U.eL := by
  let S := fun y : (U.Par × List U.R) × Row U.R => U.w y.1.1 * (y.2.1.length + y.1.2.length + 1)
  let E := encPair (encPair U.encPar U.eL) (eRow U)
  have hpp : PL S (fun y => y.1.1) E U.encPar := PL.fst' pl_fst
  have hx : PL S (fun y => y.1.2) E U.eL := PL.snd' pl_fst
  have hp : PL S (fun y => y.2) E (eRow U) := pl_snd
  have hw0 : ∀ y, U.w y.1.1 ≤ S y := fun y => Nat.le_mul_of_pos_right _ (by omega)
  have hdot := rDot_pl hpp (PL.ls LS.tail (PL.fst' hp)) hx fun y =>
    Nat.mul_le_mul_left _ (by simp only [List.length_tail]; omega)
  have hhd := mulC hpp (subC hpp (normC hpp (PL.snd' hp) hw0) hdot hw0)
    (invC hpp (normC hpp (headDzC (PL.fst' hp) (zeroC hpp hw0)) hw0) hw0) hw0
  exact (PL.ls₂ LS.cons hhd hx).congr fun y => rfl
def ΦG (U : UFam) (q : U.Par × List (List U.R) × List U.R) : ℕ :=
  U.w q.1 * ((q.2.1.length + 1) * (maxLen q.2.1 + 1))
abbrev EG (U : UFam) : U.Par × List (List U.R) × List U.R ↪ List Bool :=
  encPair U.encPar (encPair (encList U.eL) U.eL)
theorem rAug_inO : PL (ΦG U) (fun q => rAug (U.ops q.1) q.2.1 q.2.2) (EG U) (eRows U) := by
  have hp : PL (ΦG U) (fun q => q.1) (EG U) U.encPar := PL.fst' PL.id
  have hA : PL (ΦG U) (fun q => q.2.1) (EG U) (encList U.eL) := PL.fst' (PL.snd' PL.id)
  have hb : PL (ΦG U) (fun q => q.2.2) (EG U) U.eL := PL.snd' (PL.snd' PL.id)
  have hfold := PL.foldlWith (encP := U.encPar) (encA := U.eL) (encL := encList U.eL)
    (encB := encPair U.eL (eRows U)) (par := fun q : U.Par × List (List U.R) × List U.R => q.1)
    (list := fun q : U.Par × List (List U.R) × List U.R => q.2.1)
    (init := fun q : U.Par × List (List U.R) × List U.R => (q.2.2, ([] : List (Row U.R))))
    (step := fun pp => rAugStep (U.ops pp)) hp hA (hb.prod (PL.const [])) rAugStep_pl
    ⟨27, fun q i _ => by
      obtain ⟨h1, h2⟩ := rAug_inv q.1 q.2.1 q.2.2 (q.2.1.take i) fun r hr => List.mem_of_mem_take hr
      have hlen := rAug_len (U.ops q.1) (q.2.1.take i) q.2.2 []
      have e1 := length_encList_sublist U.encR h1
      have e2 := eRows_le h2
      have hl : (q.2.1.take i).length ≤ q.2.1.length := by
        rw [List.length_take]; exact min_le_right _ _
      have e3 : U.w q.1 * (((q.2.1.take i).foldl (rAugStep (U.ops q.1)) (q.2.2, [])).2.length *
          (maxLen q.2.1 + 1)) ≤ ΦG U q := by
        unfold ΦG
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by simp at hlen; omega))
      have e4 : (U.eL q.2.2).length ≤ (EG U q).length := by
        simp only [EG, length_encPair]; omega
      rw [length_encPair]
      simp only [eRows, UFam.eL] at e1 e2 e4 ⊢
      omega⟩
    ⟨1, fun q i hi => by
      have := le_maxLen (List.getElem_mem hi)
      unfold ΦG
      calc U.w q.1 * (q.2.1[i].length + 1) ≤ U.w q.1 * (maxLen q.2.1 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ U.w q.1 * ((q.2.1.length + 1) * (maxLen q.2.1 + 1)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ _ := by omega⟩
  exact (PL.snd' hfold).congr fun q => rfl
theorem rAug_ok (p : U.Par) (A : List (List U.R)) (b : List U.R) :
    RowsOK U p (maxLen A) (rAug (U.ops p) A b) ∧ (rAug (U.ops p) A b).length = A.length := by
  refine ⟨(rAug_inv p A b A fun _ h => h).2, ?_⟩
  unfold rAug; rw [rAug_len]; simp
theorem rFwd_take_inv (p : U.Par) (A : List (List U.R)) (b : List U.R) (i : ℕ) :
    FwdInv U p (maxLen A) A.length (((List.replicate A.length true).take i).foldl
      (rFwdStep (U.ops p)) (true, rAug (U.ops p) A b, [])) := by
  obtain ⟨h1, h2⟩ := rAug_ok p A b
  exact foldl_take_inv (FwdInv U p (maxLen A) A.length) (rFwdStep (U.ops p)) _ _
    ⟨h1, by simp [RowsOK], by simp [h2]⟩ (fun s b _ hs => fwdInv_step s hs b) i
theorem rFwd_inO : PL (ΦG U) (fun q => rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2))
    (EG U) (eFwd U) := by
  have hp : PL (ΦG U) (fun q => q.1) (EG U) U.encPar := PL.fst' PL.id
  have hA : PL (ΦG U) (fun q => q.2.1) (EG U) (encList U.eL) := PL.fst' (PL.snd' PL.id)
  have hfold := PL.foldlWith (encP := U.encPar) (encA := encBool) (encL := encList encBool)
    (encB := eFwd U) (par := fun q : U.Par × List (List U.R) × List U.R => q.1)
    (list := fun q : U.Par × List (List U.R) × List U.R => List.replicate q.2.1.length true)
    (init := fun q : U.Par × List (List U.R) × List U.R =>
      (true, rAug (U.ops q.1) q.2.1 q.2.2, ([] : List (Row U.R))))
    (step := fun pp => rFwdStep (U.ops pp)) hp
    (PL.ls (LS.replicateU (enc := encBool) true) (PL.ls LS.lenU hA))
    ((PL.const true).prod (rAug_inO.prod (PL.const []))) rFwdStep_pl
    ⟨80, fun q i _ => by
      obtain ⟨h1, h2, h3⟩ := rFwd_take_inv q.1 q.2.1 q.2.2 i
      have e1 := eRows_le h1
      have e2 := eRows_le h2
      have m1 : U.w q.1 * ((((List.replicate q.2.1.length true).take i).foldl
          (rFwdStep (U.ops q.1)) (true, rAug (U.ops q.1) q.2.1 q.2.2, [])).2.1.length *
            (maxLen q.2.1 + 1)) ≤ ΦG U q := by
        unfold ΦG; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have m2 : U.w q.1 * ((((List.replicate q.2.1.length true).take i).foldl
          (rFwdStep (U.ops q.1)) (true, rAug (U.ops q.1) q.2.1 q.2.2, [])).2.2.length *
            (maxLen q.2.1 + 1)) ≤ ΦG U q := by
        unfold ΦG; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hb1 : ∀ c : Bool, (encBool c).length = 1 := fun _ => rfl
      simp only [eFwd, eRows] at e1 e2 ⊢
      rw [length_encPair, length_encPair, hb1]
      omega⟩
    ⟨1, fun q i _ => by
      obtain ⟨h1, -, h3⟩ := rFwd_take_inv q.1 q.2.1 q.2.2 i
      have hm := maxRow_le fun r hr => (h1 r hr).2.2
      dsimp only
      unfold ΦG
      generalize ((List.replicate q.2.1.length true).take i).foldl (rFwdStep (U.ops q.1))
        (true, rAug (U.ops q.1) q.2.1 q.2.2, []) = s at h1 h3 hm ⊢
      have : U.w q.1 * ((s.2.1.length + 1) * (maxRow s.2.1 + 1)) ≤
          U.w q.1 * ((q.2.1.length + 1) * (maxLen q.2.1 + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      omega⟩
  exact hfold.congr fun q => rfl
theorem rGauss_inO : PL (ΦG U) (fun q => rGauss (U.ops q.1) q.2.1 q.2.2) (EG U)
    (encPair encBool U.eL) := by
  have hp : PL (ΦG U) (fun q => q.1) (EG U) U.encPar := PL.fst' PL.id
  have hfin : ∀ q : U.Par × List (List U.R) × List U.R,
      FwdInv U q.1 (maxLen q.2.1) q.2.1.length
        (rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)) := fun q => by
    have := rFwd_take_inv q.1 q.2.1 q.2.2 q.2.1.length
    rwa [List.take_of_length_le (by simp)] at this
  have hback := PL.foldlWith (encP := U.encPar) (encA := eRow U) (encL := eRows U) (encB := U.eL)
    (par := fun q : U.Par × List (List U.R) × List U.R => q.1)
    (list := fun q : U.Par × List (List U.R) × List U.R =>
      (rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2)
    (init := fun _ : U.Par × List (List U.R) × List U.R => ([] : List U.R))
    (step := fun pp => rBackStep (U.ops pp)) hp (PL.snd' (PL.snd' rFwd_inO)) (PL.const [])
    rBackStep_pl
    ⟨3, fun q i _ => by
      obtain ⟨-, -, h3⟩ := hfin q
      have hl := rBack_len (U.ops q.1)
        ((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i) []
      have hv : ∀ e ∈ ((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i).foldl
          (rBackStep (U.ops q.1)) [], U.valid q.1 e := by
        have := foldl_inv (fun x : List U.R => ∀ e ∈ x, U.valid q.1 e) (rBackStep (U.ops q.1))
          ((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i) []
          (by simp) (fun x p _ hx e he => by
            simp only [rBackStep, List.mem_cons] at he
            rcases he with rfl | he
            · exact (U.closed _).mul _ _ ((U.closed _).sub _ _ ((U.closed _).norm _)
                (rDot_valid (U.closed _) _ _)) ((U.closed _).inv _ ((U.closed _).norm _))
            · exact hx e he)
        exact this
      have e1 := encL_le hv
      have hlt : (((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i).foldl
          (rBackStep (U.ops q.1)) []).length ≤ q.2.1.length := by
        rw [hl]; simp only [List.length_nil, List.length_take]; omega
      have e2 := Nat.mul_le_mul_right (2 * U.w q.1 + 1) hlt
      have hw := U.w_pos q.1
      have : q.2.1.length * (2 * U.w q.1 + 1) ≤ 3 * ΦG U q := by
        unfold ΦG
        have : q.2.1.length * (2 * U.w q.1 + 1) ≤ 3 * (U.w q.1 * (q.2.1.length + 1)) := by nlinarith
        refine this.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega⟩
    ⟨2, fun q i hi => by
      obtain ⟨-, h2, h3⟩ := hfin q
      have hpl := (h2 _ (List.getElem_mem hi)).2.2
      have hl := rBack_len (U.ops q.1)
        ((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i) []
      have hlt : (((rFwd (U.ops q.1) q.2.1.length (rAug (U.ops q.1) q.2.1 q.2.2)).2.2.take i).foldl
          (rBackStep (U.ops q.1)) []).length ≤ q.2.1.length := by
        rw [hl]; simp only [List.length_nil, List.length_take]; omega
      dsimp only
      unfold ΦG
      calc U.w q.1 * (_ + _ + 1) ≤ U.w q.1 * (maxLen q.2.1 + q.2.1.length + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ U.w q.1 * (2 * ((q.2.1.length + 1) * (maxLen q.2.1 + 1))) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = 2 * (U.w q.1 * ((q.2.1.length + 1) * (maxLen q.2.1 + 1))) := by ring
        _ ≤ _ := by omega⟩
  exact ((PL.fst' rFwd_inO).prod hback).congr fun q => rfl
theorem rAug_renorm {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
    (A : List (List R)) (b : List R) :
    rAug O (A.map (List.map O.norm)) (b.map O.norm) = rAug O A b := by
  unfold rAug
  suffices ∀ (bs : List R) (acc : List (Row R)),
      ((A.map (List.map O.norm)).foldl (rAugStep O) (bs.map O.norm, acc)).2 =
        (A.foldl (rAugStep O) (bs, acc)).2 from this b []
  induction A with
  | nil => intro bs acc; rfl
  | cons row A ih =>
    intro bs acc
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have : rAugStep O (bs.map O.norm, acc) (row.map O.norm) =
        (bs.tail.map O.norm, acc ++ [(row.map O.norm, O.norm (bs.headD O.zero))]) := by
      simp only [rAugStep, ← List.map_tail, hc.map_norm_norm]
      cases bs with
      | nil => rfl
      | cons a bs => simp [hc.norm_norm]
    rw [this, ih]
    rfl
theorem rGauss_renorm {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
    (A : List (List R)) (b : List R) :
    rGauss O (A.map (List.map O.norm)) (b.map O.norm) = rGauss O A b := by
  unfold rGauss
  rw [rAug_renorm hc, List.length_map]
section Sem
variable {R K : Type} [Field K] [DecidableEq K] {O : FOps R} {v : K → R} {mk : R → K}
  {P : R → Prop}
theorem sem_gaussSolve (hc : O.Closed P) (hh : (fieldOps K).Hom O v)
    (hvm : ∀ r, v (mk r) = O.norm r) (A : List (List R)) (b : List R) :
    (HypRecov.LA.gaussSolve (A.map (List.map mk)) (b.map mk)).map (List.map v) =
      if (rGauss O A b).1 then some (rGauss O A b).2 else none := by
  rw [rGauss_field]
  have hA : (A.map (List.map mk)).map (List.map v) = A.map (List.map O.norm) := by
    simp [List.map_map, Function.comp_def, hvm]
  have hb : (b.map mk).map v = b.map O.norm := by simp [List.map_map, Function.comp_def, hvm]
  have := rGauss_map hh (A.map (List.map mk)) (b.map mk)
  rw [hA, hb, rGauss_renorm hc] at this
  rw [this]
  split_ifs <;> rfl
end Sem
theorem LS.optSome {α : Type} {enc : α ↪ List Bool} :
    LS (fun a : α => some a) enc (encOption enc) :=
  LS.of_poly ComputableInO.some' LinB.self.poly LinB.self
theorem gaussOpt_inO : PL (ΦG U)
    (fun q => if (rGauss (U.ops q.1) q.2.1 q.2.2).1 then some (rGauss (U.ops q.1) q.2.1 q.2.2).2
      else none) (EG U) (encOption U.eL) :=
  PL.ite (PL.fst' rGauss_inO) (PL.ls LS.optSome (PL.snd' rGauss_inO)) (PL.const none)
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL UFam
abbrev eES (U : UFam) : EState U.R ↪ List Bool :=
  encPair encBool (encPair U.eL (encPair U.eL (encPair U.eL U.eL)))
section Facts
variable {R : Type} {O : FOps R}
def EInv (P : R → Prop) (K : ℕ) (st : EState R) : Prop :=
  (st.2.1.length ≤ 2 * K + 1 ∧ st.2.2.1.length ≤ 2 * K + 1 ∧ st.2.2.2.1.length ≤ 2 * K + 1 ∧
    st.2.2.2.2.length ≤ 2 * K + 1) ∧
  ((∀ e ∈ st.2.1, P e) ∧ (∀ e ∈ st.2.2.1, P e) ∧ (∀ e ∈ st.2.2.2.1, P e) ∧ (∀ e ∈ st.2.2.2.2, P e))
theorem length_rDeriv_le (O : FOps R) (l : List R) : (rDeriv O l).length ≤ l.length := by
  unfold rDeriv; rw [rDeriv_fold_len]; simp
variable {P : R → Prop} (hc : O.Closed P)
include hc
theorem rEeaInit_inv (K : ℕ) (s : List R) : EInv P K (rEeaInit O K s) := by
  have h1 := length_rTrim_le O (s.take (2 * K))
  have h2 := List.length_take_le (2 * K) s
  refine ⟨⟨by simp [rEeaInit, monoR], by simp only [rEeaInit]; omega, by simp [rEeaInit],
    by simp [rEeaInit]⟩, ?_, rTrim_valid hc _, by simp [rEeaInit], ?_⟩
  · intro e he
    simp only [rEeaInit, monoR, List.mem_append, List.mem_replicate, List.mem_singleton] at he
    rcases he with ⟨-, rfl⟩ | rfl
    · exact hc.zero
    · exact hc.one
  · intro e he
    simp only [rEeaInit, List.mem_singleton] at he
    subst he; exact hc.one
theorem rEeaStep_inv (K : ℕ) (st : EState R) (b : Bool) (h : EInv P K st) :
    EInv P K (rEeaStep O K st b) := by
  obtain ⟨d, r0, r1, t0, t1⟩ := st
  obtain ⟨⟨l0, l1, l2, l3⟩, v0, v1, v2, v3⟩ := h
  unfold rEeaStep
  split_ifs
  · exact ⟨⟨l0, l1, l2, l3⟩, v0, v1, v2, v3⟩
  · exact ⟨⟨l0, l1, l2, l3⟩, v0, v1, v2, v3⟩
  · have hm : (rDivMod O r0 r1).2.length ≤ max r0.length r1.length := length_rMod_le O r0 r1
    have ht := length_rTrim_le O (rDivMod O r0 r1).2
    unfold rEeaCont
    refine ⟨⟨l1, ?_, l3, List.length_take_le _ _⟩, v1, rTrim_valid hc _, v3, ?_⟩
    · simp only at l0 l1 ⊢; omega
    · intro e he; exact rTrim_valid hc _ e (List.mem_of_mem_take he)
theorem rEeaFold_inv (K : ℕ) (s : List R) : EInv P K (rEeaFold O K s) :=
  foldl_inv _ _ _ _ (rEeaInit_inv hc K s) (fun st b _ h => rEeaStep_inv hc K st b h)
end Facts
theorem eES_le {U : UFam} {p : U.Par} {K : ℕ} {st : EState U.R} (h : EInv (U.valid p) K st) :
    (eES U st).length ≤ 48 * (U.w p * (K + 1)) := by
  obtain ⟨⟨l0, l1, l2, l3⟩, v0, v1, v2, v3⟩ := h
  simp only [eES, length_encPair, encBool_apply, List.length_singleton]
  have e0 := (encL_le v0).trans (Nat.mul_le_mul_right (2 * U.w p + 1) l0)
  have e1 := (encL_le v1).trans (Nat.mul_le_mul_right (2 * U.w p + 1) l1)
  have e2 := (encL_le v2).trans (Nat.mul_le_mul_right (2 * U.w p + 1) l2)
  have e3 := (encL_le v3).trans (Nat.mul_le_mul_right (2 * U.w p + 1) l3)
  have hw := U.w_pos p
  have key : (2 * K + 1) * (2 * U.w p + 1) ≤ 6 * (U.w p * (K + 1)) := by nlinarith
  have hl : 1 ≤ U.w p * (K + 1) := by nlinarith
  omega
section Cert
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem unaryLin_pl {K : γ → ℕ} (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (a b : ℕ) (hb : ∀ x, K x ≤ sz x) :
    PL sz (fun x => a * K x + b) encIn encUnary := by
  have hl : LS (fun k : ℕ => a * k + b) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
    LS.add' (LS.mul' (LS.const a) LS.id) (LS.const b)
  exact PL.natToUnary.comp (PL.ls hl hK) ⟨a + b, fun x => by have := hb x; dsimp only; nlinarith⟩
theorem rEeaCont_pl {K : γ → ℕ} {r0 r1 t0 t1 : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (h0 : PL sz r0 encIn U.eL) (h1 : PL sz r1 encIn U.eL)
    (h2 : PL sz t0 encIn U.eL) (h3 : PL sz t1 encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (r0 x).length + (r1 x).length + (t0 x).length +
      (t1 x).length + 1) ≤ sz x) :
    PL sz (fun x => rEeaCont (U.ops (par x)) (K x) (r0 x) (r1 x) (t0 x) (t1 x)) encIn (eES U) := by
  have hK0 : ∀ x, K x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hDM := rDivMod_pl hpar h0 h1 fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have lq : ∀ x, (rDivMod (U.ops (par x)) (r0 x) (r1 x)).1.length ≤ (r0 x).length := fun x =>
    length_rDiv_le _ _ _
  have lr : ∀ x, (rDivMod (U.ops (par x)) (r0 x) (r1 x)).2.length ≤ max (r0 x).length (r1 x).length :=
    fun x => length_rMod_le _ _ _
  have hq := rTrim_pl hpar (PL.fst' hDM) fun x =>
    (Nat.mul_le_mul_left _ (by have := lq x; omega)).trans (hw x)
  have hr := rTrim_pl hpar (PL.snd' hDM) fun x =>
    (Nat.mul_le_mul_left _ (by have := lr x; omega)).trans (hw x)
  have lq' : ∀ x, (rTrim (U.ops (par x)) (rDivMod (U.ops (par x)) (r0 x) (r1 x)).1).length ≤
      (r0 x).length := fun x => (length_rTrim_le _ _).trans (lq x)
  have hm := rMul_pl hpar hq h3 fun x =>
    (Nat.mul_le_mul_left _ (by have := lq' x; omega)).trans (hw x)
  have lm : ∀ x, (rMul (U.ops (par x)) (rTrim (U.ops (par x)) (rDivMod (U.ops (par x)) (r0 x) (r1 x)).1)
      (t1 x)).length ≤ (r0 x).length + (t1 x).length := fun x =>
    (length_rMul_le _ _ _).trans (by have := lq' x; omega)
  have hs := rSub_pl hpar h2 hm fun x =>
    (Nat.mul_le_mul_left _ (by have := lm x; omega)).trans (hw x)
  have htr := rTrim_pl hpar hs fun x =>
    (Nat.mul_le_mul_left _ (by rw [length_rSub]; have := lm x; omega)).trans (hw x)
  have hcap := unaryLin_pl hK 2 1 hK0
  exact ((PL.const false).prod (h1.prod (hr.prod (h3.prod (PL.ls₂ LS.take htr hcap))))).congr
    fun x => rfl
abbrev eSIn (U : UFam) : ((U.Par × ℕ) × EState U.R) × Bool ↪ List Bool :=
  encPair (encPair (encPair U.encPar Turing.MultiTapeTM.encNat) (eES U)) encBool
def szStep (y : ((U.Par × ℕ) × EState U.R) × Bool) : ℕ :=
  U.w y.1.1.1 * (y.1.1.2 + y.1.2.2.1.length + y.1.2.2.2.1.length + y.1.2.2.2.2.1.length +
    y.1.2.2.2.2.2.length + 2)
theorem rEeaStep_pl : PL (szStep (U := U)) (fun y => rEeaStep (U.ops y.1.1.1) y.1.1.2 y.1.2 y.2)
    (eSIn U) (eES U) := by
  have hpp : PL (szStep (U := U)) (fun y => y.1.1.1) (eSIn U) U.encPar := PL.fst' (PL.fst' pl_fst)
  have hK : PL (szStep (U := U)) (fun y => y.1.1.2) (eSIn U) Turing.MultiTapeTM.encNat := PL.snd' (PL.fst' pl_fst)
  have hst : PL (szStep (U := U)) (fun y => y.1.2) (eSIn U) (eES U) := PL.snd' pl_fst
  have hd : PL (szStep (U := U)) (fun y => y.1.2.1) (eSIn U) encBool := PL.fst' hst
  have hs2 : PL (szStep (U := U)) (fun y => y.1.2.2) (eSIn U)
      (encPair U.eL (encPair U.eL (encPair U.eL U.eL))) := PL.snd' hst
  have hr0 : PL (szStep (U := U)) (fun y => y.1.2.2.1) (eSIn U) U.eL := PL.fst' hs2
  have hr1 : PL (szStep (U := U)) (fun y => y.1.2.2.2.1) (eSIn U) U.eL := PL.fst' (PL.snd' hs2)
  have ht0 : PL (szStep (U := U)) (fun y => y.1.2.2.2.2.1) (eSIn U) U.eL :=
    PL.fst' (PL.snd' (PL.snd' hs2))
  have ht1 : PL (szStep (U := U)) (fun y => y.1.2.2.2.2.2) (eSIn U) U.eL :=
    PL.snd' (PL.snd' (PL.snd' hs2))
  have hT := rTrim_pl hpp hr1 fun y => Nat.mul_le_mul_left _ (by omega)
  have hc := PL.ls₂ LS.natLe (PL.ls LS.lenN hT) hK
  have hstop : PL (szStep (U := U)) (fun y => ((true, y.1.2.2) : EState U.R)) (eSIn U) (eES U) :=
    (PL.const true).prod hs2
  have hcont := rEeaCont_pl hpp hK hr0 hr1 ht0 ht1 fun y => Nat.mul_le_mul_left _ (by omega)
  refine (PL.ite hd hst (PL.ite hc hstop hcont)).congr fun y => ?_
  unfold rEeaStep
  simp only [decide_eq_true_eq]
theorem rPadeFin_pl {K : γ → ℕ} {t : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (ht : PL sz t encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (t x).length + 1) ≤ sz x) :
    PL sz (fun x => rPadeFin (U.ops (par x)) (K x) (t x)) encIn (encOption U.eL) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hK0 : ∀ x, K x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hwt : ∀ x, U.w (par x) * ((t x).length + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have ha := getDzC (i := fun _ => 0) ht (PL.const 0) (zeroC hpar hw0)
  have hc1 := PL.ls LS.not (eqbC hpar ha (zeroC hpar hw0) hw0)
  have hT := rTrim_pl hpar ht hwt
  have hK1 : PL sz (fun x => K x + 1) encIn Turing.MultiTapeTM.encNat := PL.ls (LS.add' LS.id (LS.const 1)) hK
  have hc2 := PL.ls₂ LS.natLe (PL.ls LS.lenN hT) hK1
  have hsc := rScale_pl hpar (invC hpar ha hw0) ht hwt
  have hts := rTrim_pl hpar hsc fun x => by rw [length_rScale]; exact hwt x
  have hK1u : PL sz (fun x => 1 * K x + 1) encIn encUnary := unaryLin_pl hK 1 1 hK0
  have hsome := PL.ls FLOW.LS.someP (PL.ls₂ LS.take hts hK1u)
  refine (PL.ite (PL.ls₂ LS.and hc1 hc2) hsome (PL.const none)).congr fun x => ?_
  simp only [rPadeFin, one_mul]
theorem rPadeLam_pl' {K : γ → ℕ} {s : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL)
    (hw : ∀ x, U.w (par x) * (4 * K x + (s x).length + 4) ≤ sz x) :
    PL sz (fun x => rPadeLam (U.ops (par x)) (K x) (s x)) encIn (encOption U.eL) := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hwK : ∀ x, U.w (par x) * (K x + 1) ≤ sz x := fun x =>
    (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hK0 : ∀ x, 4 * K x + 4 ≤ sz x := fun x => by
    have := hw x; have := U.w_pos (par x); nlinarith
  have hKu2 := unaryLin_pl hK 2 0 fun x => by have := hK0 x; omega
  have hKu22 := unaryLin_pl hK 2 2 fun x => by have := hK0 x; omega
  have hz : PL (fun q : U.Par × U.R => U.w q.1) (fun q => (U.ops q.1).zero)
      (encPair U.encPar U.encR) U.encR := zeroC pl_fst fun _ => le_rfl
  have hrep := mapC (g := fun p _ => (U.ops p).zero) hz (fun p _ => (U.closed p).zero) hpar
    (PL.ls (LS.replicateU U.r0) hKu2) fun x => by
      simp only [List.length_replicate, Nat.add_zero]
      exact (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hmono : PL sz (fun x => monoR (U.ops (par x)) (2 * K x)) encIn U.eL :=
    (PL.ls₂ LS.snoc hrep (oneC hpar hw0)).congr fun x => by
      simp [monoR, List.map_replicate]
  have htr := rTrim_pl hpar (PL.ls₂ LS.take hs hKu2) fun x =>
    (Nat.mul_le_mul_left _ (by simp only [List.length_take]; omega)).trans (hw x)
  have hinit : PL sz (fun x => rEeaInit (U.ops (par x)) (K x) (s x)) encIn (eES U) :=
    ((PL.const false).prod (hmono.prod (htr.prod ((PL.const []).prod
      (PL.ls₂ LS.cons (oneC hpar hw0) (PL.const [])))))).congr fun x => by
        simp only [rEeaInit, Nat.add_zero]
  have hfold := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := eES U)
    (par := fun x : γ => (par x, K x))
    (list := fun x : γ => List.replicate (2 * K x + 2) true)
    (init := fun x : γ => rEeaInit (U.ops (par x)) (K x) (s x))
    (step := fun pp : U.Par × ℕ => rEeaStep (U.ops pp.1) pp.2)
    (hpar.prod hK) (PL.ls (f := fun n : ℕ => List.replicate n true) LS.unaryBits hKu22) hinit rEeaStep_pl
    ⟨48, fun x i _ => by
      have hv := foldl_take_inv (EInv (U.valid (par x)) (K x)) (rEeaStep (U.ops (par x)) (K x))
        (List.replicate (2 * K x + 2) true) (rEeaInit (U.ops (par x)) (K x) (s x))
        (rEeaInit_inv (U.closed _) _ _) (fun st b _ h => rEeaStep_inv (U.closed _) _ st b h) i
      have := eES_le hv
      have := hwK x
      dsimp only
      omega⟩
    ⟨3, fun x i _ => by
      have hv := foldl_take_inv (EInv (U.valid (par x)) (K x)) (rEeaStep (U.ops (par x)) (K x))
        (List.replicate (2 * K x + 2) true) (rEeaInit (U.ops (par x)) (K x) (s x))
        (rEeaInit_inv (U.closed _) _ _) (fun st b _ h => rEeaStep_inv (U.closed _) _ st b h) i
      obtain ⟨⟨l0, l1, l2, l3⟩, -⟩ := hv
      have h4 := hwK x
      simp only [szStep]
      calc U.w (par x) * (K x + _ + _ + _ + _ + 2)
          ≤ U.w (par x) * (9 * (K x + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * (U.w (par x) * (K x + 1)) := by ring
        _ ≤ 3 * (sz x + (encIn x).length + 1) := by
          have := hw x
          have : U.w (par x) * (4 * K x + 4) ≤ sz x :=
            (Nat.mul_le_mul_left _ (by omega)).trans this
          nlinarith⟩
  have ht1 := PL.snd' (PL.snd' (PL.snd' (PL.snd' hfold)))
  have hfin := rPadeFin_pl hpar hK ht1 fun x => by
    have hv : EInv (U.valid (par x)) (K x) (rEeaFold (U.ops (par x)) (K x) (s x)) :=
      rEeaFold_inv (U.closed _) _ _
    have l3 := hv.1.2.2.2
    exact (Nat.mul_le_mul_left _ (by unfold rEeaFold at l3; dsimp only at l3 ⊢; omega)).trans (hw x)
  exact (PL.ite (PL.fst' hfold) hfin (PL.const none)).congr fun x => rfl
theorem rPadeLam_pl {K : γ → ℕ} {s : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (s x).length + 1) ≤ sz x) :
    PL sz (fun x => rPadeLam (U.ops (par x)) (K x) (s x)) encIn (encOption U.eL) :=
  PL.scaleDown 4 (rPadeLam_pl' (hpar.scaleUp 4 (by omega)) (hK.scaleUp 4 (by omega))
    (hs.scaleUp 4 (by omega)) fun x => by
      calc U.w (par x) * (4 * K x + (s x).length + 4)
          ≤ U.w (par x) * (4 * (K x + (s x).length + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (U.w (par x) * (K x + (s x).length + 1)) := by ring
        _ ≤ 4 * sz x := Nat.mul_le_mul_left 4 (hw x))
theorem rPadeOmega_pl {K : γ → ℕ} {s lam : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL) (hlam : PL sz lam encIn U.eL)
    (hw : ∀ x, U.w (par x) * (K x + (s x).length + (lam x).length + 1) ≤ sz x) :
    PL sz (fun x => rPadeOmega (U.ops (par x)) (K x) (s x) (lam x)) encIn U.eL := by
  have hK0 : ∀ x, K x ≤ sz x := fun x => by have := hw x; have := U.w_pos (par x); nlinarith
  have hm := rMul_pl hpar hlam hs fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have hKu := unaryLin_pl hK 1 0 hK0
  exact (PL.ls₂ LS.take hm hKu).congr fun x => by simp [rPadeOmega]
theorem rPadeCoef_pl {K : γ → ℕ} {s lam : γ → List U.R} {xx : γ → U.R}
    (hpar : PL sz par encIn U.encPar) (hK : PL sz K encIn Turing.MultiTapeTM.encNat) (hs : PL sz s encIn U.eL)
    (hlam : PL sz lam encIn U.eL) (hxx : PL sz xx encIn U.encR)
    (hw : ∀ x, U.w (par x) * (K x + (s x).length + (lam x).length + 1) ≤ sz x) :
    PL sz (fun x => rPadeCoef (U.ops (par x)) (K x) (s x) (lam x) (xx x)) encIn U.encR := by
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by have := hw x; nlinarith
  have hxn := normC hpar hxx hw0
  have hix := invC hpar hxn hw0
  have hom := rPadeOmega_pl hpar hK hs hlam hw
  have lom : ∀ x, (rPadeOmega (U.ops (par x)) (K x) (s x) (lam x)).length ≤ K x := fun x => by
    simp only [rPadeOmega, List.length_take]; omega
  have he1 := rEval_pl hpar hom hix fun x =>
    (Nat.mul_le_mul_left _ (by have := lom x; omega)).trans (hw x)
  have hder := rDeriv_pl hpar hlam fun x => (Nat.mul_le_mul_left _ (by omega)).trans (hw x)
  have he2 := rEval_pl hpar hder hix fun x =>
    (Nat.mul_le_mul_left _ (by have := length_rDeriv_le (U.ops (par x)) (lam x); omega)).trans (hw x)
  exact (mulC hpar (mulC hpar (negC hpar hxn hw0) he1 hw0) (invC hpar he2 hw0) hw0).congr
    fun x => rfl
end Cert
section Canon
variable (U : UFam)
abbrev eLamIn : U.Par × ℕ × List U.R ↪ List Bool := encPair U.encPar (encPair Turing.MultiTapeTM.encNat U.eL)
def ΦLam (q : U.Par × ℕ × List U.R) : ℕ := U.w q.1 * (q.2.1 + q.2.2.length + 1)
abbrev eCoefIn : U.Par × ℕ × List U.R × List U.R × U.R ↪ List Bool :=
  encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair U.eL (encPair U.eL U.encR)))
def ΦCoef (q : U.Par × ℕ × List U.R × List U.R × U.R) : ℕ :=
  U.w q.1 * (q.2.1 + q.2.2.1.length + q.2.2.2.1.length + 1)
variable {U}
theorem padeLam_inO : PL (ΦLam U) (fun q => rPadeLam (U.ops q.1) q.2.1 q.2.2) (eLamIn U)
    (encOption U.eL) :=
  rPadeLam_pl (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) fun _ => le_rfl
theorem padeOmega_inO : PL (ΦCoef U) (fun q => rPadeOmega (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2.1)
    (eCoefIn U) U.eL :=
  rPadeOmega_pl (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) fun _ => le_rfl
theorem padeCoef_inO :
    PL (ΦCoef U) (fun q => rPadeCoef (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (eCoefIn U)
      U.encR :=
  rPadeCoef_pl (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl
end Canon
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL UFam FOps
section Facts
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rGcd_valid' (a b : List R) : ∀ e ∈ rGcd O a b, P e := by
  unfold rGcd rMonic
  split_ifs
  · simp
  · exact rScale_valid hc _ _
theorem rSplitOne_valid (D : ℕ) (b : R) (f : List R) :
    ∀ g ∈ rSplitOne O D b f, ∀ e ∈ g, P e := by
  have hH : ∀ e ∈ rSplitH O D b f, P e := rGcd_valid' hc _ _
  have hQ : ∀ e ∈ rSplitQ O D b f, P e := rTrim_valid hc _
  have hK : ∀ l, (∀ e ∈ l, P e) → ∀ g ∈ rKeep O l, ∀ e ∈ g, P e := by
    intro l hl g hg
    unfold rKeep at hg
    split_ifs at hg
    · simp at hg
    · rw [List.mem_singleton] at hg; subst hg; exact hl
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  exacts [hK _ hH g hg, hK _ hQ g hg]
end Facts
theorem tot_take_le {R : Type} (l : List (List R)) (i : ℕ) : tot (l.take i) ≤ tot l := by
  have := tot_append (l.take i) (l.drop i)
  rw [List.take_append_drop] at this; omega
theorem tot_sublist_le {R : Type} {l₁ l₂ : List (List R)} (h : l₁.Sublist l₂) : tot l₁ ≤ tot l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [tot_cons]; omega
  | cons_cons a _ ih => rw [tot_cons, tot_cons]; omega
theorem tot_le_encList {α : Type} (encE : α ↪ List Bool) (fs : List (List α)) :
    tot fs ≤ (encList (encList encE) fs).length := by
  induction fs with
  | nil => simp [tot]
  | cons f fs ih =>
    rw [tot_cons, HypRecov.IMPL.FLOW.length_encList' (encList encE) (f :: fs), List.map_cons,
      List.sum_cons, ← HypRecov.IMPL.FLOW.length_encList' (encList encE) fs]
    have := length_le_length_encList encE f
    omega
theorem encLL_le {U : UFam} {p : U.Par} {fs : List (List U.R)}
    (hv : ∀ f ∈ fs, ∀ e ∈ f, U.valid p e) :
    (encList U.eL fs).length ≤ 2 * (2 * U.w p + 1) * tot fs := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [HypRecov.IMPL.FLOW.length_encList' U.eL (f :: fs), List.map_cons, List.sum_cons,
      ← HypRecov.IMPL.FLOW.length_encList' U.eL fs, tot_cons]
    have h1 := encL_le (hv f (List.mem_cons_self ..))
    have h2 := ih (fun g hg => hv g (List.mem_cons_of_mem _ hg))
    nlinarith
theorem wlin {w a : ℕ} (hw : 1 ≤ w) : (a + 2) * (2 * w + 1) ≤ 6 * (w * (a + 1)) := by nlinarith
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
abbrev eTr (U : UFam) := encPair (encPair (encPair U.encPar U.eL) (encPair U.eL U.eL)) encBool
theorem rTrStep_pl : PL (fun y : ((U.Par × List U.R) × (List U.R × List U.R)) × Bool =>
      U.w y.1.1.1 * (y.1.1.2.length + 2 * (y.1.2.1.length + y.1.2.2.length) + 1))
    (fun y => rTrStep (U.ops y.1.1.1) y.1.1.2 y.1.2) (eTr U) (encPair U.eL U.eL) := by
  let S := fun y : ((U.Par × List U.R) × (List U.R × List U.R)) × Bool =>
      U.w y.1.1.1 * (y.1.1.2.length + 2 * (y.1.2.1.length + y.1.2.2.length) + 1)
  have hp : PL S (fun y => y.1.1.1) (eTr U) U.encPar := PL.fst' (PL.fst' pl_fst)
  have hf : PL S (fun y => y.1.1.2) (eTr U) U.eL := PL.snd' (PL.fst' pl_fst)
  have h1 : PL S (fun y => y.1.2.1) (eTr U) U.eL := PL.fst' (PL.snd' pl_fst)
  have h2 : PL S (fun y => y.1.2.2) (eTr U) U.eL := PL.snd' (PL.snd' pl_fst)
  have hA := rAdd_pl hp h1 h2 fun y => Nat.mul_le_mul_left _ (by omega)
  have hT := rTrim_pl hp hf fun y => Nat.mul_le_mul_left _ (by omega)
  have hM := rMul_pl hp h2 h2 fun y => Nat.mul_le_mul_left _ (by omega)
  have hR := rMod_pl hp hM hf fun y => Nat.mul_le_mul_left _ (by
    have := length_rMul_le (U.ops y.1.1.1) y.1.2.2 y.1.2.2; omega)
  exact (hA.prod (PL.ite (PL.ls LS.isEmpty hT) (PL.const []) hR)).congr fun y => rfl
theorem rTrMod_pl {D : γ → ℕ} {f : γ → List U.R} {b : γ → U.R} (hpar : PL sz par encIn U.encPar)
    (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn U.encR) (hf : PL sz f encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + 1) + D x ≤ sz x) :
    PL sz (fun x => rTrMod (U.ops (par x)) (D x) (f x) (b x)) encIn U.eL := by
  apply PL.scaleDown 3
  have hp := hpar.scaleUp 3 (by omega)
  have hD3 := hD.scaleUp 3 (by omega)
  have hb3 := hb.scaleUp 3 (by omega)
  have hf3 := hf.scaleUp 3 (by omega)
  have hw0 : ∀ x, U.w (par x) ≤ 3 * sz x := fun x => by
    have := hw x; have := U.w_pos (par x); nlinarith
  have hlist : PL (fun x => 3 * sz x) (fun x => List.replicate (D x) true) encIn Turing.MultiTapeTM.encBits :=
    PL.ls LS.unaryBits (PL.natToUnary.comp_le hD3 fun x => by have := hw x; omega)
  have hinit : PL (fun x => 3 * sz x)
      (fun x => (([] : List U.R), rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))) encIn
      (encPair U.eL U.eL) :=
    (PL.const []).prod (rMod_pl hp (PL.ls₂ LS.cons (zeroC hp hw0) (PL.ls₂ LS.cons hb3 (PL.const [])))
      hf3 fun x => by
        simp only [List.length_cons, List.length_nil]
        have := hw x
        have := Nat.mul_le_mul_left (U.w (par x)) (show 0 + 1 + 1 + (f x).length + 1 ≤ 3 * ((f x).length + 1) by omega)
        rw [Nat.mul_left_comm] at this
        omega)
  have hfold := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encPair U.eL U.eL)
    (par := fun x : γ => (par x, f x)) (list := fun x : γ => List.replicate (D x) true)
    (init := fun x : γ => (([] : List U.R), rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x)))
    (step := fun (q : U.Par × List U.R) (st : List U.R × List U.R) (_ : Bool) =>
      rTrStep (U.ops q.1) q.2 st)
    (hp.prod hf3) hlist hinit rTrStep_pl
    ⟨20, fun x i _ => by
      have hlen := rTrMod_fold_len (U.ops (par x)) (f x) ((List.replicate (D x) true).take i)
        ([], rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))
        (by simp only [List.length_nil]; omega) (length_rMod_init _ _ _)
      have hv := foldl_take_inv (fun st : List U.R × List U.R =>
          (∀ e ∈ st.1, U.valid (par x) e) ∧ (∀ e ∈ st.2, U.valid (par x) e))
        (fun st _ => rTrStep (U.ops (par x)) (f x) st) (List.replicate (D x) true)
        ([], rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))
        ⟨by simp, rMod_valid (U.closed _) _ _⟩ (fun s _ _ hs => by
          refine ⟨rAdd_valid (U.closed _) _ _, ?_⟩
          unfold rTrStep; dsimp only; split_ifs
          · simp
          · exact rMod_valid (U.closed _) _ _) i
      have e1 := (encL_le hv.1).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hlen.1)
      have e2 := (encL_le hv.2).trans (Nat.mul_le_mul_right (2 * U.w (par x) + 1) hlen.2)
      have key := wlin (a := (f x).length) (U.w_pos (par x))
      have := hw x
      dsimp only
      rw [length_encPair]
      omega⟩
    ⟨9, fun x i _ => by
      have hlen := rTrMod_fold_len (U.ops (par x)) (f x) ((List.replicate (D x) true).take i)
        ([], rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))
        (by simp only [List.length_nil]; omega) (length_rMod_init _ _ _)
      have := Nat.mul_le_mul_left (U.w (par x))
        (show (f x).length + 2 * ((List.foldl (fun st _ => rTrStep (U.ops (par x)) (f x) st)
          ([], rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))
          (List.take i (List.replicate (D x) true))).1.length +
          (List.foldl (fun st _ => rTrStep (U.ops (par x)) (f x) st)
          ([], rMod (U.ops (par x)) [(U.ops (par x)).zero, b x] (f x))
          (List.take i (List.replicate (D x) true))).2.length) + 1 ≤ 9 * ((f x).length + 1) by
          omega)
      rw [Nat.mul_left_comm] at this
      have := hw x
      dsimp only
      omega⟩
  exact (PL.fst' hfold).congr fun x => rfl
theorem rKeep_pl {l : γ → List U.R} (hpar : PL sz par encIn U.encPar) (hl : PL sz l encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((l x).length + 1) ≤ sz x) :
    PL sz (fun x => rKeep (U.ops (par x)) (l x)) encIn (encList U.eL) :=
  (PL.ite (PL.ls₂ LS.natEq (rDeg_pl hpar hl hw) (PL.const 0)) (PL.const [])
    (PL.ls₂ LS.cons hl (PL.const []))).congr fun x => by simp [rKeep]
theorem PL.append' {α : Type} {enc : α ↪ List Bool} {g₁ g₂ : γ → List α}
    (h₁ : PL sz g₁ encIn (encList enc)) (h₂ : PL sz g₂ encIn (encList enc)) :
    PL sz (fun x => g₁ x ++ g₂ x) encIn (encList enc) :=
  PL.ls₂ HypRecov.IMPL.LS.append h₁ h₂
theorem rSplitOne_eq {R : Type} (O : FOps R) (D : ℕ) (b : R) (f : List R) :
    rSplitOne O D b f = rKeep O (rSplitH O D b f) ++ rKeep O (rSplitQ O D b f) := rfl
theorem rSplitOne_pl {D : γ → ℕ} {b : γ → U.R} {f : γ → List U.R} (hpar : PL sz par encIn U.encPar)
    (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn U.encR) (hf : PL sz f encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((f x).length + 1) + D x ≤ sz x) :
    PL sz (fun x => rSplitOne (U.ops (par x)) (D x) (b x) (f x)) encIn (encList U.eL) := by
  refine PL.scaleDown 3 ?_
  have hp : PL (fun x => 3 * sz x) par encIn U.encPar := hpar.scaleUp 3 (by omega)
  have hD3 : PL (fun x => 3 * sz x) D encIn Turing.MultiTapeTM.encNat := hD.scaleUp 3 (by omega)
  have hb3 : PL (fun x => 3 * sz x) b encIn U.encR := hb.scaleUp 3 (by omega)
  have hf3 : PL (fun x => 3 * sz x) f encIn U.eL := hf.scaleUp 3 (by omega)
  have h3 : ∀ x m, m ≤ 3 * ((f x).length + 1) → U.w (par x) * m ≤ 3 * sz x := fun x m hm => by
    have := Nat.mul_le_mul_left (U.w (par x)) hm
    rw [Nat.mul_left_comm] at this
    have := hw x
    omega
  have hT : PL (fun x => 3 * sz x) (fun x => rTrMod (U.ops (par x)) (D x) (f x) (b x)) encIn U.eL :=
    rTrMod_pl hp hD3 hb3 hf3 fun x => by have := hw x; omega
  have hH : PL (fun x => 3 * sz x) (fun x => rSplitH (U.ops (par x)) (D x) (b x) (f x)) encIn U.eL :=
    rGcd_pl hp hf3 hT fun x => h3 x _ (by
      have := length_rTrMod_le (U.ops (par x)) (D x) (f x) (b x); omega)
  have hDv : PL (fun x => 3 * sz x)
      (fun x => rDiv (U.ops (par x)) (f x) (rSplitH (U.ops (par x)) (D x) (b x) (f x))) encIn U.eL :=
    rDiv_pl hp hf3 hH fun x => h3 x _ (by
      have := length_rSplitH_le (U.ops (par x)) (D x) (b x) (f x); omega)
  have hQ : PL (fun x => 3 * sz x) (fun x => rSplitQ (U.ops (par x)) (D x) (b x) (f x)) encIn U.eL :=
    rTrim_pl hp hDv fun x => h3 x _ (by
      have := length_rDiv_le (U.ops (par x)) (f x) (rSplitH (U.ops (par x)) (D x) (b x) (f x)); omega)
  have hK1 : PL (fun x => 3 * sz x)
      (fun x => rKeep (U.ops (par x)) (rSplitH (U.ops (par x)) (D x) (b x) (f x))) encIn
      (encList U.eL) :=
    rKeep_pl hp hH fun x => h3 x _ (by
      have := length_rSplitH_le (U.ops (par x)) (D x) (b x) (f x); omega)
  have hK2 : PL (fun x => 3 * sz x)
      (fun x => rKeep (U.ops (par x)) (rSplitQ (U.ops (par x)) (D x) (b x) (f x))) encIn
      (encList U.eL) :=
    rKeep_pl hp hQ fun x => h3 x _ (by
      have := length_rSplitQ_le (U.ops (par x)) (D x) (b x) (f x); omega)
  exact (PL.append' hK1 hK2).congr fun x => (rSplitOne_eq (U.ops (par x)) (D x) (b x) (f x)).symm
abbrev eFS (U : UFam) :=
  encPair (encPair (encPair U.encPar (encPair Turing.MultiTapeTM.encNat U.encR)) (encList U.eL)) U.eL
theorem rFlatStep_pl : PL (fun y : ((U.Par × (ℕ × U.R)) × List (List U.R)) × List U.R =>
      U.w y.1.1.1 * (y.2.length + 1) + y.1.1.2.1)
    (fun y => y.1.2 ++ rSplitOne (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.2) (eFS U) (encList U.eL) := by
  let S := fun y : ((U.Par × (ℕ × U.R)) × List (List U.R)) × List U.R =>
      U.w y.1.1.1 * (y.2.length + 1) + y.1.1.2.1
  have hp : PL S (fun y => y.1.1.1) (eFS U) U.encPar := PL.fst' (PL.fst' pl_fst)
  have hD : PL S (fun y => y.1.1.2.1) (eFS U) Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' (PL.fst' pl_fst))
  have hb : PL S (fun y => y.1.1.2.2) (eFS U) U.encR := PL.snd' (PL.snd' (PL.fst' pl_fst))
  have hacc : PL S (fun y => y.1.2) (eFS U) (encList U.eL) := PL.snd' pl_fst
  have hf : PL S (fun y => y.2) (eFS U) U.eL := pl_snd
  have hs : PL S (fun y => rSplitOne (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.2) (eFS U)
      (encList U.eL) := rSplitOne_pl hp hD hb hf fun y => le_refl _
  exact PL.append' hacc hs
theorem rFlatSplit_pl {D : γ → ℕ} {b : γ → U.R} {fs : γ → List (List U.R)}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn U.encR)
    (hfs : PL sz fs encIn (encList U.eL))
    (hw : ∀ x, U.w (par x) * (tot (fs x) + 1) + D x ≤ sz x) :
    PL sz (fun x => rFlatSplit (U.ops (par x)) (D x) (b x) (fs x)) encIn (encList U.eL) := by
  have hfold := PL.foldlWith (encA := U.eL) (encL := encList U.eL) (encB := encList U.eL)
    (par := fun x : γ => (par x, (D x, b x))) (list := fs) (init := fun _ => ([] : List (List U.R)))
    (step := fun (q : U.Par × (ℕ × U.R)) (acc : List (List U.R)) (f : List U.R) =>
      acc ++ rSplitOne (U.ops q.1) q.2.1 q.2.2 f)
    (hpar.prod (hD.prod hb)) hfs (PL.const []) rFlatStep_pl
    ⟨24, fun x i _ => by
      have hv := foldl_take_inv (fun acc : List (List U.R) => ∀ g ∈ acc, ∀ e ∈ g, U.valid (par x) e)
        (fun acc f => acc ++ rSplitOne (U.ops (par x)) (D x) (b x) f) (fs x) []
        (by simp) (fun s f _ hs g hg => by
          rcases List.mem_append.1 hg with hg | hg
          · exact hs g hg
          · exact rSplitOne_valid (U.closed _) _ _ _ g hg) i
      have ht := tot_rFlatSplit_fold (U.ops (par x)) (D x) (b x) ((fs x).take i) []
      rw [tot_nil] at ht
      have ht2 := tot_take_le (fs x) i
      have e := encLL_le hv
      have := hw x
      have := U.w_pos (par x)
      have h4 : 2 * (2 * U.w (par x) + 1) * tot (List.foldl
          (fun acc f => acc ++ rSplitOne (U.ops (par x)) (D x) (b x) f) [] (List.take i (fs x))) ≤
          24 * (U.w (par x) * (tot (fs x) + 1)) := by
        have := Nat.mul_le_mul_left (2 * (2 * U.w (par x) + 1)) (show tot (List.foldl
          (fun acc f => acc ++ rSplitOne (U.ops (par x)) (D x) (b x) f) [] (List.take i (fs x))) ≤
            4 * tot (fs x) by omega)
        nlinarith
      dsimp only
      omega⟩
    ⟨1, fun x i hi => by
      have := le_tot_of_mem (List.getElem_mem hi)
      have := Nat.mul_le_mul_left (U.w (par x)) (show (fs x)[i].length + 1 ≤ tot (fs x) + 1 by omega)
      have := hw x
      dsimp only
      omega⟩
  exact hfold.congr fun x => rfl
theorem rCapStep_pl {α : Type} {encE : α ↪ List Bool} :
    PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α => rCapStep y.1.1 y.1.2 y.2)
      (encPair (encPair Turing.MultiTapeTM.encNat (encPair (encList (encList encE)) Turing.MultiTapeTM.encNat)) (encList encE))
      (encPair (encList (encList encE)) Turing.MultiTapeTM.encNat) := by
  let E := encPair (encPair Turing.MultiTapeTM.encNat (encPair (encList (encList encE)) Turing.MultiTapeTM.encNat)) (encList encE)
  have hB : PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α => y.1.1) E Turing.MultiTapeTM.encNat :=
    PL.fst' pl_fst
  have hacc : PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α => y.1.2.1) E
      (encList (encList encE)) := PL.fst' (PL.snd' pl_fst)
  have hn : PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α => y.1.2.2) E Turing.MultiTapeTM.encNat :=
    PL.snd' (PL.snd' pl_fst)
  have hf : PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α => y.2) E
      (encList encE) := pl_snd
  have hm : PL (fun _ => 0) (fun y : (ℕ × (List (List α) × ℕ)) × List α =>
      y.1.2.2 + (y.2.length + 1)) E Turing.MultiTapeTM.encNat :=
    PL.ls₂ LS.natAdd hn (PL.ls₂ LS.natAdd (PL.ls HypRecov.IMPL.LS.lenN hf)
      (PL.const 1))
  have hc := PL.ls₂ LS.natLe hm hB
  exact (PL.ite hc ((PL.ls₂ HypRecov.IMPL.LS.snoc hacc hf).prod hm) (PL.snd' pl_fst)).congr
    fun y => by simp [rCapStep]
theorem rCap_pl {α : Type} {encE : α ↪ List Bool} {B : γ → ℕ} {fs : γ → List (List α)}
    (hB : PL sz B encIn Turing.MultiTapeTM.encNat) (hfs : PL sz fs encIn (encList (encList encE))) :
    PL sz (fun x => rCap (B x) (fs x)) encIn (encList (encList encE)) := by
  obtain ⟨c, hc⟩ := hfs.length_le
  have hfold := PL.foldlWith (encA := encList encE) (encL := encList (encList encE))
    (encB := encPair (encList (encList encE)) Turing.MultiTapeTM.encNat)
    (par := B) (list := fs) (init := fun _ => (([] : List (List α)), 0))
    (step := fun (B' : ℕ) (s : List (List α) × ℕ) (f : List α) => rCapStep B' s f)
    hB hfs (PL.const ([], 0)) rCapStep_pl
    ⟨3 * c + 2, fun x i _ => by
      obtain ⟨t, ht, hsub⟩ := rCap_fold_sublist (B x) ((fs x).take i) ([], 0)
      have hinv := rCap_fold_inv (B x) ((fs x).take i) ([], 0) rfl (Nat.zero_le _)
      have hsub' : t.Sublist (fs x) := hsub.trans (List.take_sublist _ _)
      rw [List.nil_append] at ht
      have h1 := length_encList_sublist (encList encE) hsub'
      have h2 := tot_sublist_le hsub'
      have h3 := tot_le_encList encE (fs x)
      have h4 := hc x
      have h5 := HypRecov.IMPL.FLOW.length_bits_le_self
        (List.foldl (rCapStep (B x)) ([], 0) (List.take i (fs x))).2
      rw [length_encPair, encNat_apply, hinv.1, ht]
      rw [hinv.1, ht] at h5
      nlinarith⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (PL.fst' hfold).congr fun x => rfl
end HypRecov.IMPL.SYN

end


