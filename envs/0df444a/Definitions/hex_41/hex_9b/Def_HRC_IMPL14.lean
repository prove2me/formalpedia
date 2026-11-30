-- Prove2me | Definitions.hex_41.hex_9b.Def_HRC_IMPL14
-- name    : HRC_IMPL14
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:19.134913+00:00
-- url     : https://prove2.me/theorems/419b5be8-4f08-5bbd-a531-fce7f75d81bd
-- title:
--   Hypergraph recovery library, part IMPL14 (IMPL)
-- statement:
--   Part `HRC_IMPL14` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.SYN.MeasE`: IMPL-SYN / MeasE — vertex-filtered, length-guarded functionals with input-independent measure
--
--   - `Solutions.IMPL.SYN.MeasVO1`: IMPL-SYN / MeasVO1 — `VO.GOddCert` (compositional certificate of VO's raw `gOddN`)
--
--   - `Solutions.IMPL.SYN.MeasVO2`: IMPL-SYN / MeasVO2 — `VO.SynGCert` from `VO.FcvCert`
--
--   - `Solutions.IMPL.FRAG.Guard`: IMPL-FRAG / Guard — length guard `|A| = q` turns an additive certificate into FC's `CertG` shape
--
--   It builds on the parts `HRC_IMPL11`, `HRC_IMPL9`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_3e.hex_44.Def_HRC_IMPL11
import Definitions.hex_25.hex_5a.Def_HRC_IMPL9

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.MEAS HypRecov.ORC
def liftValF (n r q : ℕ) (bit : List ℕ → Bool) (A : List ℕ) : ℕ :=
  if (A.filter (· < n)).length ≤ q then liftValN r q bit (A.filter (· < n)) else 0
def oddValF (p n r q : ℕ) (fv : List ℕ → ℕ) (A : List ℕ) : ℕ :=
  if (A.filter (· < n)).length ≤ q then oddValN p r q fv (A.filter (· < n)) else 0
def ΦF (n r q : ℕ) : ℕ := Φq r q + 2 ^ q * ((q + 1) * (2 * n.bits.length + 3) + r.bits.length + 3)
def ΦOF (p n r q : ℕ) : ℕ :=
  Φq r q + 2 ^ q * ((q + 1) * (2 * n.bits.length + 3) + p.bits.length + 3)
theorem encNL_filter_le (n : ℕ) (A : List ℕ) :
    (encNL (A.filter (· < n))).length ≤ (A.filter (· < n)).length * (2 * n.bits.length + 1) :=
  length_encList_le Turing.MultiTapeTM.encNat _ fun a ha => by
    rw [encNat_apply]
    have := List.of_mem_filter ha
    simp only [decide_eq_true_eq] at this
    exact bits_mono this.le
section Gen
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem filterLt_pl {n : Y → ℕ} {A : Y → List ℕ} (hn : PL sz n encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY encNL) : PL sz (fun y => (A y).filter (· < n y)) encY encNL :=
  (PL.filterW (t := fun y a => decide (a < n y)) hA
    (PL.natLt' pl2 (hn.comp_le (g := fun z : Y × ℕ => z.1) pl1 fun _ => Nat.le_refl _))).congr
    fun _ => rfl
theorem guardF_pl {n q : Y → ℕ} {A : Y → List ℕ} (hn : PL sz n encY Turing.MultiTapeTM.encNat)
    (hq : PL sz q encY Turing.MultiTapeTM.encNat) (hA : PL sz A encY encNL) :
    PL sz (fun y => decide (((A y).filter (· < n y)).length ≤ q y)) encY encBool ∧
    PL sz (fun y => if decide (((A y).filter (· < n y)).length ≤ q y) then (A y).filter (· < n y)
      else []) encY encNL := by
  have hf := filterLt_pl hn hA
  have hc := PL.natLe' (PL.length' hf) hq
  exact ⟨hc, PL.ite hc hf (PL.const [])⟩
theorem guard_bound (n q : ℕ) (A : List ℕ) (c : ℕ) :
    let A' := if decide ((A.filter (· < n)).length ≤ q) then A.filter (· < n) else []
    2 ^ A'.length * ((encNL A').length + c + 3) ≤
      2 ^ q * ((q + 1) * (2 * n.bits.length + 3) + c + 3) := by
  intro A'
  by_cases h : (A.filter (· < n)).length ≤ q
  · have e : A' = A.filter (· < n) := by simp [A', h]
    rw [e]
    have h1 := encNL_filter_le n A
    have h2 : (A.filter (· < n)).length * (2 * n.bits.length + 1) ≤
        (q + 1) * (2 * n.bits.length + 3) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (by omega)
  · have e : A' = [] := by simp [A', h]
    rw [e]
    have : (encNL []).length = 0 := rfl
    simp only [List.length_nil, pow_zero, one_mul, this]
    calc 0 + c + 3 ≤ (q + 1) * (2 * n.bits.length + 3) + c + 3 := by omega
      _ ≤ 2 ^ q * ((q + 1) * (2 * n.bits.length + 3) + c + 3) :=
        Nat.le_mul_of_pos_left _ (by positivity)
theorem liftValF_pl {n r q : Y → ℕ} {A : Y → List ℕ} {bit : Y → List ℕ → Bool}
    (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY encNL)
    (hbit : PL (fun z : Y × List ℕ => sz z.1) (fun z => bit z.1 z.2) (encPair encY encNL) encBool)
    (hsz : ∀ y, ΦF (n y) (r y) (q y) ≤ sz y) :
    PL sz (fun y => liftValF (n y) (r y) (q y) (bit y) (A y)) encY Turing.MultiTapeTM.encNat := by
  obtain ⟨hc, hA'⟩ := guardF_pl hn hq hA
  have h := liftValN_pl (bit := bit) hr hq hA' hbit fun y => by
    refine le_trans ?_ (hsz y)
    have := guard_bound (n y) (q y) (A y) (r y).bits.length
    unfold ΦL ΦF
    exact Nat.add_le_add_left this _
  refine (PL.ite hc h (PL.const 0)).congr fun y => ?_
  unfold liftValF
  by_cases hh : ((A y).filter (· < n y)).length ≤ q y <;> simp [hh]
theorem oddValF_pl {p n r q : Y → ℕ} {A : Y → List ℕ} {fv : Y → List ℕ → ℕ}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat)
    (hq : PL sz q encY Turing.MultiTapeTM.encNat) (hA : PL sz A encY encNL)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hsz : ∀ y, ΦOF (p y) (n y) (r y) (q y) ≤ sz y) :
    PL sz (fun y => oddValF (p y) (n y) (r y) (q y) (fv y) (A y)) encY Turing.MultiTapeTM.encNat := by
  obtain ⟨hc, hA'⟩ := guardF_pl hn hq hA
  have h := oddValN_pl (fv := fv) hp hr hq hA' hfv fun y => by
    refine le_trans ?_ (hsz y)
    have := guard_bound (n y) (q y) (A y) (p y).bits.length
    unfold ΦO ΦOF
    exact Nat.add_le_add_left this _
  refine (PL.ite hc h (PL.const 0)).congr fun y => ?_
  unfold oddValF
  by_cases hh : ((A y).filter (· < n y)).length ≤ q y <;> simp [hh]
end Gen
theorem qv_le (r k : ℕ) : qv r k ≤ Nat.clog 2 k + 1 := by
  unfold qv VER.qOf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.sub_add_cancel hk]; omega
theorem two_pow_clog_le (k : ℕ) : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < k)
    rw [Nat.pred_eq_sub_one] at this
    have hc : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
    calc 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hc]
      _ ≤ 2 * k + 1 := by omega
theorem two_pow_qv_le (r k : ℕ) : 2 ^ qv r k ≤ 4 * k + 2 := by
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (qv_le r k)
  have h2 := two_pow_clog_le k
  rw [pow_succ] at h1
  omega
theorem ΦF_qv_le (n r k : ℕ) :
    ΦF n r (qv r k) ≤ (Nat.clog 2 k + 2) * (Nat.clog 2 k + r.bits.length + 3) +
      (4 * k + 2) * ((Nat.clog 2 k + 2) * (2 * n.bits.length + 3) + r.bits.length + 3) := by
  unfold ΦF Φq
  have h1 := qv_le r k
  have h2 := two_pow_qv_le r k
  have h3 := FLOW.length_bits_le_self (qv r k)
  have e1 : (qv r k + 1) * ((qv r k).bits.length + r.bits.length + 2) ≤
      (Nat.clog 2 k + 2) * (Nat.clog 2 k + r.bits.length + 3) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : 2 ^ qv r k * ((qv r k + 1) * (2 * n.bits.length + 3) + r.bits.length + 3) ≤
      (4 * k + 2) * ((Nat.clog 2 k + 2) * (2 * n.bits.length + 3) + r.bits.length + 3) :=
    Nat.mul_le_mul h2 (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (show qv r k + 1 ≤ Nat.clog 2 k + 2 by omega)) _) _)
  exact Nat.add_le_add e1 e2
theorem ΦOF_qv_le (p n r k : ℕ) :
    ΦOF p n r (qv r k) ≤ (Nat.clog 2 k + 2) * (Nat.clog 2 k + r.bits.length + 3) +
      (4 * k + 2) * ((Nat.clog 2 k + 2) * (2 * n.bits.length + 3) + p.bits.length + 3) := by
  unfold ΦOF Φq
  have h1 := qv_le r k
  have h2 := two_pow_qv_le r k
  have h3 := FLOW.length_bits_le_self (qv r k)
  have e1 : (qv r k + 1) * ((qv r k).bits.length + r.bits.length + 2) ≤
      (Nat.clog 2 k + 2) * (Nat.clog 2 k + r.bits.length + 3) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : 2 ^ qv r k * ((qv r k + 1) * (2 * n.bits.length + 3) + p.bits.length + 3) ≤
      (4 * k + 2) * ((Nat.clog 2 k + 2) * (2 * n.bits.length + 3) + p.bits.length + 3) :=
    Nat.mul_le_mul h2 (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (show qv r k + 1 ≤ Nat.clog 2 k + 2 by omega)) _) _)
  exact Nat.add_le_add e1 e2
theorem synG_eq_F (n r k v j t : ℕ) (A : List ℕ) (hA : (A.filter (· < n)).length ≤ qv r k) :
    synG n r k v j t A = if t < Fd n r then liftValF n r (qv r k) (synBit n r v j t) A else 0 := by
  rw [synG_eq, liftValF, if_pos hA]
theorem verGP_eq_F (p : ℕ) [Fact p.Prime] (n r k Tq : ℕ) (ρ : List Bool) (v : ℕ) (A : List ℕ)
    (hA : (A.filter (· < n)).length ≤ qv r k) :
    verGP p n r k Tq ρ v A = oddValF p n r (qv r k) (verVal p n r k Tq ρ v) A := by
  rw [verGP_eq, oddValF, if_pos hA]
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.MEAS
def chU (s : ℕ × ℕ × ℕ) (_ : Bool) : ℕ × ℕ × ℕ := (s.1, chooseStep s.1 s.2.1 s.2.2, s.2.2 + 1)
theorem foldl_chU (m t : ℕ) :
    (List.replicate t true).foldl chU (m, 1, 0) = (m, m.choose t, t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    have h := foldl_chooseStep m (t + 1)
    rw [List.range_succ, List.foldl_append, foldl_chooseStep] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    simp only [List.foldl_cons, List.foldl_nil, chU, h]
theorem chU_ls : LS (fun p : (ℕ × ℕ × ℕ) × Bool => chU p.1 p.2)
    (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) :=
  ((LS.fst.comp LS.fst).prod ((chooseStep_ls.comp (((LS.fst.comp LS.fst).prod
    (LS.fst.comp (LS.snd.comp LS.fst))).prod (LS.snd.comp (LS.snd.comp LS.fst)))).prod
    (LS.add' (LS.snd.comp (LS.snd.comp LS.fst)) (LS.const 1)))).congr fun _ => rfl
theorem bits_le_self (m : ℕ) : m.bits.length ≤ m := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 Nat.lt_two_pow_self
theorem choose_bits_le' (m i : ℕ) : (m.choose i).bits.length ≤ m + 1 := by
  have h := bits_mono (Nat.choose_le_two_pow m i)
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_pow] at *
  exact h
theorem chooseU_pl : PL (fun x : ℕ × ℕ => x.1 + x.2) (fun x => x.1.choose x.2)
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hl : PL (fun x : ℕ × ℕ => x.1 + x.2) (fun x => List.replicate x.2 true)
      (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits :=
    PL.ls LS.unaryBits (PL.natToUnary.comp_le (g := fun x : ℕ × ℕ => x.2) (PL.of_LS LS.snd)
      fun x => Nat.le_add_left _ _)
  have hf := PL.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (encB := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) (szs := fun _ => 0)
    (list := fun x : ℕ × ℕ => List.replicate x.2 true) (init := fun x => (x.1, 1, 0))
    (step := chU) hl (PL.of_LS (LS.fst.prod ((LS.const 1).prod (LS.const 0)))) (PL.of_LS chU_ls)
    ⟨5, fun x i hi => by
      rw [List.take_replicate, foldl_chU]
      simp only [length_encPair, encNat_apply]
      have := bits_le_self x.1
      have := choose_bits_le' x.1 (min i x.2)
      have := bits_le_self (min i x.2)
      have : min i x.2 ≤ x.2 := min_le_right _ _
      omega⟩ ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact (PL.ls (LS.fst.comp LS.snd) hf).congr fun x => by rw [foldl_chU]
theorem cinvU_pl : PL (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 + x.2.2.1)
    (fun x => cinvN x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat := by
  have hc : PL (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 + x.2.2.1)
      (fun x => (x.2.1 - x.2.2.2).choose (x.2.2.1 - x.2.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat :=
    chooseU_pl.comp_le (g := fun x : ℕ × ℕ × ℕ × ℕ => (x.2.1 - x.2.2.2, x.2.2.1 - x.2.2.2))
      ((PL.ls₂ LS.natSub (PL.snd' (PL.snd' (PL.snd' PL.id))) (PL.fst' (PL.snd' PL.id))).prod
        (PL.ls₂ LS.natSub (PL.snd' (PL.snd' (PL.snd' PL.id))) (PL.fst' (PL.snd' (PL.snd' PL.id)))))
      fun x => by dsimp only; omega
  exact (PL.ls ls_zInv ((PL.fst' PL.id).prod hc)).congr fun x => by
    unfold cinvN; rw [chooseF_eq]
section Odd
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem oddTermU_pl {p r q : Y → ℕ} {fv : Y → List ℕ → ℕ} (hp : PL sz p encY Turing.MultiTapeTM.encNat)
    (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hpar : ∀ y, r y + q y ≤ sz y) :
    PL (szO sz p) (fun z : Y × List ℕ => oddTerm (p z.1) (r z.1) (q z.1) (fv z.1) z.2)
      (encPair encY encNL) Turing.MultiTapeTM.encNat := by
  have hle : ∀ z : Y × List ℕ, sz z.1 ≤ szO sz p z := fun z => Nat.le_add_right _ _
  have hc : PL (szO sz p) (fun z : Y × List ℕ => cinvN (p z.1) (r z.1) (q z.1) z.2.length)
      (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    cinvU_pl.comp_le (g := fun z : Y × List ℕ => (p z.1, r z.1, q z.1, z.2.length))
      ((hp.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod
        ((hr.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod
          ((hq.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod (PL.length' pl2))))
      fun z => (hpar z.1).trans (hle z)
  exact (PL.natMul' (mobN_pl hp hfv) hc).congr fun z => rfl
def oddValM (p r q : ℕ) (fv : List ℕ → ℕ) (A : List ℕ) : ℕ :=
  ((A.sublists').map (oddTerm p r q fv)).sum % pm p
theorem oddValM_pl {p r q : Y → ℕ} {A : Y → List ℕ} {fv : Y → List ℕ → ℕ}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY encNL)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hsz : ∀ y, r y + q y + 2 ^ (A y).length * ((encNL (A y)).length + (p y).bits.length + 3)
      ≤ sz y) :
    PL sz (fun y => oddValM (p y) (r y) (q y) (fv y) (A y)) encY Turing.MultiTapeTM.encNat := by
  have hpar : ∀ y, r y + q y ≤ sz y := fun y => by have := hsz y; omega
  have h2A : ∀ y, 2 ^ (A y).length * ((encNL (A y)).length + (p y).bits.length + 3) ≤ sz y :=
    fun y => by have := hsz y; omega
  have hl : PL sz (fun y => (A y).sublists') encY (encList encNL) :=
    subs_pl.comp_le hA fun y => by have := h2A y; nlinarith
  have hmap := PL.mapWith (szf := szO sz p) (par := fun y => y)
    (f := fun z : Y × List ℕ => oddTerm (p z.1) (r z.1) (q z.1) (fv z.1) z.2)
    (oddTermU_pl hp hr hq hfv hpar) PL.id hl
    ⟨2, fun y B hB => by
      have hs := List.mem_sublists'.1 hB
      have e1 : (encNL B).length ≤ (encNL (A y)).length := length_encList_sublist Turing.MultiTapeTM.encNat hs
      have e2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hs.length_le
      have e3 : 2 ^ B.length * ((encNL B).length + (p y).bits.length + 3) ≤
          2 ^ (A y).length * ((encNL (A y)).length + (p y).bits.length + 3) :=
        Nat.mul_le_mul e2 (by omega)
      have := h2A y
      simp only [szO]
      omega⟩
    ⟨4, fun y => by
      have h1 := length_encList_le Turing.MultiTapeTM.encNat (((A y).sublists').map fun B =>
        oddTerm (p y) (r y) (q y) (fv y) B) (b := 2 * (p y).bits.length + 2) fun t ht => by
          obtain ⟨B, -, rfl⟩ := List.mem_map.1 ht
          rw [encNat_apply]
          unfold oddTerm
          have := FLOW.length_bits_mul_le (mobN (p y) (fv y) B) (cinvN (p y) (r y) (q y) B.length)
          have := bits_lt_pm (mobN_lt (p y) (fv y) B)
          have := bits_lt_pm (cinvN_lt (p y) (r y) (q y) B.length)
          omega
      rw [List.length_map, List.length_sublists'] at h1
      have := h2A y
      dsimp only
      nlinarith⟩
  exact (PL.ls₂ (LS.mod' LS.fst LS.snd) (PL.ls FLOW.LS.sumNat hmap) (PL.ls ls_pm hp)).congr
    fun y => rfl
end Odd
theorem foldl_addmod {α : Type} (m : ℕ) (g : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc x => (acc + g x) % m) (a % m) = (a + (l.map g).sum) % m := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, Nat.mod_add_mod, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
theorem sum_mod_congr {α : Type} (m : ℕ) (g h : α → ℕ) (l : List α)
    (hgh : ∀ x ∈ l, g x % m = h x % m) : (l.map g).sum % m = (l.map h).sum % m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mod,
      hgh x (by simp), ih (fun y hy => hgh y (by simp [hy])), ← Nat.add_mod]
theorem vo_mobN_eq (p : ℕ) (f : List ℕ → ℕ) (B : List ℕ) : VO.mobN p f B = mobN p f B := by
  have e : VO.mobN p f B = (B.sublists').foldl (fun acc C => (acc +
      (if (B.length - C.length) % 2 = 0 then f C else pm p - f C % pm p)) % pm p) (0 % pm p) := by
    rw [Nat.zero_mod]
    unfold VO.mobN
    refine congrArg (fun F => List.foldl F 0 B.sublists') (funext fun acc => funext fun C => ?_)
    unfold VO.mA VO.mS
    split_ifs <;> rfl
  rw [e, foldl_addmod, zero_add]
  unfold mobN
  refine sum_mod_congr _ _ _ _ fun C _ => ?_
  unfold sgnN
  split_ifs <;> simp
theorem gOddN_eq (p r q : ℕ) (f : List ℕ → ℕ) (A : List ℕ) :
    VO.gOddN p r q f A = oddValM p r q f A := by
  have e : VO.gOddN p r q f A = (A.sublists').foldl (fun acc B =>
      (acc + (mobN p f B * cinvN p r q B.length) % pm p) % pm p) (0 % pm p) := by
    rw [Nat.zero_mod]
    unfold VO.gOddN
    refine congrArg (fun F => List.foldl F 0 A.sublists') (funext fun acc => funext fun B => ?_)
    unfold VO.mA VO.mM VO.zinv cinvN
    rw [vo_mobN_eq, chooseF_eq]
  rw [e, foldl_addmod, zero_add]
  unfold oddValM
  exact sum_mod_congr _ _ _ _ fun B _ => by unfold oddTerm; rw [Nat.mod_mod]
theorem pl_mul4 {Y β : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encB : β ↪ List Bool}
    {f : Y → β} (h : PL sz f encY encB) : PL (fun y => 4 * sz y) f encY encB :=
  h.mono_sz ⟨1, fun y => by dsimp only; omega⟩
theorem pl_div4 {Y β : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encB : β ↪ List Bool}
    {f : Y → β} (h : PL (fun y => 4 * sz y) f encY encB) : PL sz f encY encB :=
  h.mono_sz ⟨4, fun y => by dsimp only; omega⟩
theorem gOddCert : VO.GOddCert := by
  intro Y sz encY pf rf qf Af f hp hr hq hA hf hb
  have h := oddValM_pl (sz := fun y => 4 * sz y) (pl_mul4 hp) (pl_mul4 hr) (pl_mul4 hq)
    (pl_mul4 hA) (pl_mul4 (sz := fun z : Y × List ℕ => sz z.1) hf) (fun y => by
      show rf y + qf y + 2 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + 3)
        ≤ 4 * sz y
      have hb' := hb y
      have hT : 2 ^ (Af y).length ≤ 4 ^ (Af y).length :=
        Nat.pow_le_pow_left (by norm_num) _
      have hF : 1 ≤ 4 ^ (Af y).length := Nat.one_le_pow _ _ (by norm_num)
      set F := 4 ^ (Af y).length
      set X := (encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length
      have e1 : 2 ^ (Af y).length * (X + 3) ≤ F * (X + rf y + qf y + 1) + F * 2 := by
        calc 2 ^ (Af y).length * (X + 3) ≤ F * (X + 3) := Nat.mul_le_mul_right _ hT
          _ ≤ F * (X + rf y + qf y + 1 + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = F * (X + rf y + qf y + 1) + F * 2 := by ring
      have e2 : X + rf y + qf y + 1 ≤ F * (X + rf y + qf y + 1) := Nat.le_mul_of_pos_left _ hF
      have e3 : F ≤ F * (X + rf y + qf y + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e4 : 2 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + 3) =
          2 ^ (Af y).length * (X + 3) := by simp only [X]
      have hb'' : F * (X + rf y + qf y + 1) ≤ sz y := by
        simp only [F, X]; convert hb' using 2
      omega)
  exact pl_div4 (h.congr fun y => (gOddN_eq _ _ _ _ _).symm)
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.MEAS HypRecov.ORC
theorem liftValN_false {α : Type} (r q : ℕ) (bit : List α → Bool) (hb : ∀ C, bit C = false)
    (A : List α) : liftValN r q bit A = 0 := by
  have aux : ∀ (l : List (List α)) (b : Bool), l.foldl (fun b C => xor b (bit C)) b = b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons C l ih => intro b; rw [List.foldl_cons, hb, Bool.xor_false, ih]
  unfold liftValN liftTerm xorL
  simp [aux]
theorem synBit_eq_false (n r v j t : ℕ) (ht : Fd n r ≤ t) (C : List ℕ) :
    synBit n r v j t C = false := by
  unfold synBit
  have h : ((HypRecov.SYN.gLD n r).fcValL r v j C).1.length = Fd n r :=
    ((HypRecov.SYN.gLD n r).fcValL r v j C).2
  exact List.getD_eq_default _ _ (by omega)
theorem synG_eq_lift (n r k v j t : ℕ) (A : List ℕ) :
    synG n r k v j t A = liftValN r (qv r k) (synBit n r v j t) (A.filter (· < n)) := by
  rw [synG_eq]
  split_ifs with ht
  · rfl
  · exact (liftValN_false _ _ _ (synBit_eq_false n r v j t (by omega)) _).symm
theorem getD_min (l : List Bool) (t : ℕ) : l.getD (min t l.length) false = l.getD t false := by
  rcases le_total t l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ h]
theorem ψ_mono {C C' c c' x x' : ℕ} (hC : C ≤ C') (hc : c ≤ c') (hx : x ≤ x') :
    VO.ψ C c x ≤ VO.ψ C' c' x' := by
  unfold VO.ψ
  have h1 : Nat.size x + 1 ≤ Nat.size x' + 1 := Nat.add_le_add_right (Nat.size_le_size hx) 1
  have h2 : (Nat.size x + 1) ^ c ≤ (Nat.size x' + 1) ^ c' :=
    (Nat.pow_le_pow_left h1 c).trans (Nat.pow_le_pow_right (by omega) hc)
  exact Nat.mul_le_mul (Nat.mul_le_mul hC hx) h2
theorem size_le_m (n r k : ℕ) :
    Nat.size n ≤ Nat.size ((n + 1) * (r + 1) * (k + 1)) ∧
    Nat.size r ≤ Nat.size ((n + 1) * (r + 1) * (k + 1)) ∧
    Nat.size k ≤ Nat.size ((n + 1) * (r + 1) * (k + 1)) := by
  have h1 : n + 1 ≤ (n + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : r + 1 ≤ (n + 1) * (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (n + 1) * (r + 1) ≤ (n + 1) * (r + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : k + 1 ≤ (n + 1) * (r + 1) * (k + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  refine ⟨Nat.size_le_size ?_, Nat.size_le_size ?_, Nat.size_le_size ?_⟩ <;> omega
theorem synG_bound (C c n r k : ℕ) (A : List ℕ) :
    ΦL r (qv r k) (A.filter (· < n)) ≤
      VO.ψ (C + 16) (c + 2) ((n + 1) * (r + 1) * (k + 1)) * 4 ^ A.length := by
  obtain ⟨hsn, hsr, hsk⟩ := size_le_m n r k
  have hm1 : 1 ≤ (n + 1) * (r + 1) * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  generalize (n + 1) * (r + 1) * (k + 1) = m at hsn hsr hsk hm1 ⊢
  generalize hs : Nat.size m = s at hsn hsr hsk
  have hq : qv r k ≤ s + 1 := by
    have h1 := qv_le r k
    have h2 : Nat.clog 2 k ≤ Nat.size k := by
      rw [VO.vo_clog_two_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)
    omega
  have hqb : (qv r k).bits.length ≤ s + 1 := (bits_le_self _).trans hq
  have hrb : r.bits.length ≤ s := by rw [Nat.size_eq_bits_len]; exact hsr
  have hnb : n.bits.length ≤ s := by rw [Nat.size_eq_bits_len]; exact hsn
  have hΦq : Φq r (qv r k) ≤ 6 * (s + 1) ^ 2 := by
    unfold Φq
    calc (qv r k + 1) * ((qv r k).bits.length + r.bits.length + 2) ≤ (s + 2) * (2 * s + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 6 * (s + 1) ^ 2 := by nlinarith
  have hlen : (A.filter (· < n)).length ≤ A.length := List.length_filter_le _ _
  have hT : 2 ^ (A.filter (· < n)).length ≤ 2 ^ A.length := Nat.pow_le_pow_right (by norm_num) hlen
  have hAl : A.length ≤ 2 ^ A.length := Nat.lt_two_pow_self.le
  have hX : (encNL (A.filter (· < n))).length ≤ 2 ^ A.length * (2 * s + 1) :=
    (encNL_filter_le n A).trans (Nat.mul_le_mul (by omega) (by omega))
  have h4 : (4 : ℕ) ^ A.length = 2 ^ A.length * 2 ^ A.length := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have hsec : 2 ^ (A.filter (· < n)).length * ((encNL (A.filter (· < n))).length +
      r.bits.length + 3) ≤ 4 ^ A.length * (3 * s + 4) := by
    calc 2 ^ (A.filter (· < n)).length * ((encNL (A.filter (· < n))).length + r.bits.length + 3)
        ≤ 2 ^ A.length * (2 ^ A.length * (2 * s + 1) + 2 ^ A.length * (s + 3)) :=
          Nat.mul_le_mul hT (by
            have h5 : s + 3 ≤ 2 ^ A.length * (s + 3) :=
              Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
            omega)
      _ = 4 ^ A.length * (3 * s + 4) := by rw [h4]; ring
  have hF : 1 ≤ 4 ^ A.length := Nat.one_le_pow _ _ (by norm_num)
  have hpow : (s + 1) ^ 2 ≤ (s + 1) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hψ : 16 * (s + 1) ^ 2 ≤ VO.ψ (C + 16) (c + 2) m := by
    unfold VO.ψ
    rw [hs]
    exact Nat.mul_le_mul ((Nat.le_add_left 16 C).trans (Nat.le_mul_of_pos_right _ hm1)) hpow
  unfold ΦL
  generalize hG : (s + 1) ^ 2 * 4 ^ A.length = G
  have e1 : 6 * (s + 1) ^ 2 ≤ 6 * G := by
    rw [← hG]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hF)
  have e2 : 4 ^ A.length * (3 * s + 4) ≤ 4 * G := by
    rw [← hG]
    calc 4 ^ A.length * (3 * s + 4) ≤ 4 ^ A.length * (4 * (s + 1) ^ 2) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = 4 * ((s + 1) ^ 2 * 4 ^ A.length) := by ring
  have e3 : 16 * G ≤ VO.ψ (C + 16) (c + 2) m * 4 ^ A.length := by
    rw [← hG, ← mul_assoc]; exact Nat.mul_le_mul_right _ hψ
  omega
def MSG (C c : ℕ) (y : VO.SGIn) : ℕ :=
  VO.ψ (C + 16) (c + 2) ((y.1 + 1) * (y.2.1 + 1) * (y.2.2.1 + 1)) * 4 ^ y.2.2.2.2.2.2.length
theorem fcv_le_MSG (C c : ℕ) (y : VO.SGIn) : VO.ψ C c ((y.1 + 1) * (y.2.1 + 1)) ≤ MSG C c y :=
  (ψ_mono (Nat.le_add_right C 16) (Nat.le_add_right c 2)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
theorem fcvB_pl {C c : ℕ} (hF : VO.FcvCert C c) :
    PL (fun z : VO.SGIn × List ℕ => MSG C c z.1)
      (fun z => VO.fcvB z.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.2)
      (encPair VO.encSG encNL) (encList encBool) := by
  unfold VO.FcvCert at hF
  have hg : PL (fun z : VO.SGIn × List ℕ => MSG C c z.1)
      (fun z => ((z.1.1, z.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.2) : VO.FcvIn))
      (encPair VO.encSG encNL) VO.encFcv :=
    (PL.fst' pl1).prod ((PL.fst' (PL.snd' pl1)).prod ((PL.fst' (PL.snd' (PL.snd' (PL.snd' pl1)))).prod
      ((PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1))))).prod pl2)))
  exact hF.comp_le (g := fun z : VO.SGIn × List ℕ =>
    ((z.1.1, z.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.2) : VO.FcvIn)) hg fun z => fcv_le_MSG C c z.1
theorem synBit_pl {C c : ℕ} (hF : VO.FcvCert C c) :
    PL (fun z : VO.SGIn × List ℕ => MSG C c z.1)
      (fun z => synBit z.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.1.2.2.2.2.2.1 z.2)
      (encPair VO.encSG encNL) encBool := by
  have hL := fcvB_pl hF
  have ht : PL (fun z : VO.SGIn × List ℕ => MSG C c z.1) (fun z => z.1.2.2.2.2.2.1)
      (encPair VO.encSG encNL) Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1)))))
  have hmin := PL.ls₂ VO.ls_min ht (PL.length' hL)
  have hU := PL.natToUnary.comp hmin
    ((hL.length_le).mono fun z => (min_le_right _ _).trans (length_le_length_encList encBool _))
  refine (PL.ls (LS.getD false) (hL.prod hU)).congr fun z => ?_
  show (VO.fcvB _ _ _ _ _).getD (min _ (VO.fcvB _ _ _ _ _).length) false = _
  rw [getD_min]; rfl
theorem synGCert_of_fcv {C c : ℕ} (hF : VO.FcvCert C c) : VO.SynGCert (C + 16) (c + 2) := by
  unfold VO.SynGCert
  show PL (MSG C c) _ VO.encSG Turing.MultiTapeTM.encNat
  have hn : PL (MSG C c) (fun y : VO.SGIn => y.1) VO.encSG Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hr : PL (MSG C c) (fun y : VO.SGIn => y.2.1) VO.encSG Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' PL.id)
  have hk : PL (MSG C c) (fun y : VO.SGIn => y.2.2.1) VO.encSG Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' PL.id))
  have hA : PL (MSG C c) (fun y : VO.SGIn => y.2.2.2.2.2.2) VO.encSG encNL :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))))
  have hq : PL (MSG C c) (fun y : VO.SGIn => qv y.2.1 y.2.2.1) VO.encSG Turing.MultiTapeTM.encNat :=
    PL.ls VO.qv_ls (hr.prod hk)
  have h := liftValN_pl
    (bit := fun (y : VO.SGIn) (C : List ℕ) => synBit y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 C)
    hr hq (filterLt_pl hn hA) (synBit_pl hF)
    fun y => synG_bound C c y.1 y.2.1 y.2.2.1 y.2.2.2.2.2.2
  exact h.congr fun y => (synG_eq_lift _ _ _ _ _ _ _).symm
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FRAG
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
abbrev GIn : Type := ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ
theorem ls_qidF : LS (fun p : ℕ × ℕ => HypRecov.qid p.1 p.2) (encPair tNat tNat) tNat := by
  have h1 : LS (fun p : ℕ × ℕ => 1 + Nat.clog 2 p.2) (encPair tNat tNat) tNat :=
    LS.add' (LS.const 1) (HypRecov.IMPL.FC.LS.clog2.comp LS.snd)
  refine (LS.ite (LS.le' LS.fst h1) LS.fst h1).congr fun p => ?_
  unfold HypRecov.qid
  by_cases h : p.1 ≤ 1 + Nat.clog 2 p.2
  · simp [h]
  · simp [h]; omega
theorem qid_eq_qv' (r k : ℕ) : HypRecov.qid r k = ORC.qv r k := by
  unfold HypRecov.qid ORC.qv VER.qOf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.sub_add_cancel hk]
theorem qid_le (r k : ℕ) : HypRecov.qid r k ≤ 1 + Nat.clog 2 k := min_le_right _ _
theorem qid_le_r (r k : ℕ) : HypRecov.qid r k ≤ r := min_le_left _ _
theorem two_pow_clog_le' (k : ℕ) : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < k)
    rw [Nat.pred_eq_sub_one] at this
    have hc : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
    calc 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hc]
      _ ≤ 2 * k + 1 := by omega
theorem two_pow_qid_le (r k : ℕ) : 2 ^ HypRecov.qid r k ≤ 4 * k + 2 := by
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (qid_le r k)
  have h2 := two_pow_clog_le' k
  rw [pow_add] at h1
  omega
theorem clog_le_size (k : ℕ) : Nat.clog 2 k ≤ Nat.size k := by
  rw [HypRecov.IMPL.FC.clog_two_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)
theorem qid_le_lg (n r k : ℕ) : HypRecov.qid r k ≤ FC.lg n r k := by
  have h1 := qid_le r k
  have h2 := clog_le_size k
  have h3 : Nat.size k ≤ Nat.size (FC.Mn n r k) :=
    Nat.size_le_size (by have := FC.k_le_Mn n r k; omega)
  unfold FC.lg; omega
theorem Lg_qid : FC.Lg (fun _ r k => HypRecov.qid r k) :=
  ⟨1, 1, fun n r k => by simp only [one_mul, pow_one]; exact qid_le_lg n r k⟩
theorem Pl_two_pow_qid : FC.Pl (fun _ r k => 2 ^ HypRecov.qid r k) :=
  ⟨4, 0, fun n r k => by
    have h1 := two_pow_qid_le r k
    have h2 := FC.k_le_Mn n r k
    simp only [pow_zero, mul_one]; omega⟩
theorem Pl_guard_mul {g : ℕ → ℕ → ℕ → ℕ} (hg : FC.Lg g) :
    FC.Pl (fun n r k => 2 ^ HypRecov.qid r k * g n r k) :=
  Pl_two_pow_qid.mul_Lg hg
theorem Pl_guard_mul_r {g : ℕ → ℕ → ℕ → ℕ} (hg : FC.Lg g) :
    FC.Pl (fun n r k => 2 ^ HypRecov.qid r k * r * g n r k) := by
  have h : FC.Pl (fun n r k => 2 ^ HypRecov.qid r k * r) :=
    ⟨4, 0, fun n r k => by
      have h1 := two_pow_qid_le r k
      have h2 : (r + 1) * (k + 1) ≤ FC.Mn n r k := by
        unfold FC.Mn
        calc (r + 1) * (k + 1) = 1 * (r + 1) * (k + 1) := by ring
          _ ≤ (n + 1) * (r + 1) * (k + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
      simp only [pow_zero, mul_one]
      calc 2 ^ HypRecov.qid r k * r ≤ (4 * k + 2) * r := Nat.mul_le_mul_right _ h1
        _ ≤ 4 * ((r + 1) * (k + 1)) := by nlinarith
        _ ≤ 4 * FC.Mn n r k := Nat.mul_le_mul_left _ h2⟩
  exact (h.mul_Lg hg).mono fun _ _ _ => le_rfl
theorem guard_pl {Y β : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encB : β ↪ List Bool}
    {q : Y → ℕ} {A : Y → List ℕ} {szF : Y × List ℕ → ℕ} {F : Y → List ℕ → β} (d : β)
    (hq : PL sz q encY tNat) (hA : PL sz A encY (encList tNat))
    (hF : PL szF (fun z : Y × List ℕ => F z.1 z.2) (encPair encY (encList tNat)) encB)
    (hb : ∀ y, (A y).length = q y → szF (y, A y) ≤ sz y) (h0 : ∀ y, szF (y, []) ≤ sz y) :
    PL sz (fun y => if (A y).length = q y then F y (A y) else d) encY encB := by
  have hc : PL sz (fun y => decide ((A y).length = q y)) encY encBool :=
    PL.natEq' (PL.length' hA) hq
  have hA' : PL sz (fun y => if decide ((A y).length = q y) then A y else []) encY (encList tNat) :=
    PL.ite hc hA (PL.const [])
  have hg : PL sz (fun y => (y, if decide ((A y).length = q y) then A y else []))
      encY (encPair encY (encList tNat)) := PL.id.prod hA'
  have h1 : PL sz (fun y => F y (if decide ((A y).length = q y) then A y else [])) encY encB :=
    hF.comp_le (g := fun y => (y, if decide ((A y).length = q y) then A y else [])) hg fun y => by
      by_cases h : (A y).length = q y
      · rw [if_pos (decide_eq_true h)]; exact hb y h
      · rw [if_neg (fun h' => h (of_decide_eq_true h'))]; exact h0 y
  refine (PL.ite hc h1 (PL.const d)).congr fun y => ?_
  by_cases h : (A y).length = q y
  · rw [if_pos (decide_eq_true h), if_pos (decide_eq_true h), if_pos h]
  · rw [if_neg (fun h' => h (of_decide_eq_true h')), if_neg h]
def rk (z : GIn × List ℕ) : GIn := (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.2)
theorem rk_pl {s : GIn × List ℕ → ℕ} :
    PL s rk (encPair TOPC.encGI (encList tNat)) TOPC.encGI :=
  ((PL.fst' pl1).prod ((PL.fst' (PL.snd' pl1)).prod ((PL.fst' (PL.snd' (PL.snd' pl1))).prod
    ((PL.fst' (PL.snd' (PL.snd' (PL.snd' pl1)))).prod
      ((PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1))))).prod pl2))))).congr fun _ => rfl
theorem certG_guard {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} {szF : GIn → ℕ}
    (hF : PL szF (fun a : GIn => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
      TOPC.encGI tNat)
    (hb : ∃ C c : ℕ, ∀ a : GIn, a.2.2.2.2.2.length ≤ HypRecov.qid a.2.1 a.2.2.1 →
      szF a ≤ TOPC.ΦS C c a.1 a.2.1 a.2.2.1) :
    FC.CertG (fun n r k ρ i A => if A.length = HypRecov.qid r k then f n r k ρ i A else 0) := by
  obtain ⟨C, c, hC⟩ := hb
  have hF' : PL (fun z : GIn × List ℕ => szF (rk z))
      (fun z : GIn × List ℕ => f z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.2)
      (encPair TOPC.encGI (encList tNat)) tNat :=
    hF.comp_le (g := rk) rk_pl fun _ => le_rfl
  have hq : PL (fun a : GIn => TOPC.ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a : GIn => HypRecov.qid a.2.1 a.2.2.1) TOPC.encGI tNat :=
    PL.ls ls_qidF ((PL.fst' (PL.snd' PL.id)).prod (PL.fst' (PL.snd' (PL.snd' PL.id))))
  have hA : PL (fun a : GIn => TOPC.ΦS C c a.1 a.2.1 a.2.2.1) (fun a : GIn => a.2.2.2.2.2)
      TOPC.encGI (encList tNat) :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
  have h := guard_pl (F := fun (a : GIn) (B : List ℕ) =>
      f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 B) (szF := fun z => szF (rk z)) 0 hq hA hF'
    (fun a ha => hC a (le_of_eq ha))
    (fun a => hC (rk (a, [])) (by show 0 ≤ _; exact Nat.zero_le _))
  exact ⟨C, c, h⟩
theorem certG_guard_Pl {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} {szF : GIn → ℕ}
    {B : ℕ → ℕ → ℕ → ℕ} (hB : FC.Pl B)
    (hF : PL szF (fun a : GIn => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
      TOPC.encGI tNat)
    (hb : ∀ a : GIn, a.2.2.2.2.2.length ≤ HypRecov.qid a.2.1 a.2.2.1 → szF a ≤ B a.1 a.2.1 a.2.2.1) :
    FC.CertG (fun n r k ρ i A => if A.length = HypRecov.qid r k then f n r k ρ i A else 0) := by
  obtain ⟨C, c, hC⟩ := hB.toΦS
  exact certG_guard hF ⟨C, c, fun a ha => (hb a ha).trans (hC _ _ _)⟩
end HypRecov.IMPL.FRAG
namespace HypRecov.IMPL.FRAG
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
theorem certG_guard_of_certG {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} (hf : FC.CertG f) :
    FC.CertG (fun n r k ρ i A => if A.length = HypRecov.qid r k then f n r k ρ i A else 0) := by
  obtain ⟨C, c, h⟩ := hf
  have h' : PL (fun a : GIn => TOPC.ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a : GIn => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) TOPC.encGI tNat := h
  exact certG_guard h' ⟨C, c, fun _ _ => le_rfl⟩
def HCacheGG : Prop := FC.CertG fun n r k ρ i A =>
  if A.length = HypRecov.qid r k then (CORE.cacheComp n r k).g ρ i A else 0
end HypRecov.IMPL.FRAG

end


