-- Prove2me | Definitions.hex_3e.hex_44.Def_HRC_IMPL11
-- name    : HRC_IMPL11
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:50.775561+00:00
-- url     : https://prove2.me/theorems/3e44175f-cac3-46a3-b4ad-a1743fc2f0f5
-- title:
--   Hypergraph recovery library, part IMPL11 (IMPL)
-- statement:
--   Part `HRC_IMPL11` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FC.CoinsP`: IMPL-FC / CoinsP — compositional certificates of all layout parameters (FIN and K2 blocks)
--
--   - `Solutions.IMPL.FC.OutA`: IMPL-FC / OutA — measure `ΦO`, bit-list helpers, certificates of `rng`, `encSetL`, `hatHL`
--
--   - `Solutions.IMPL.FC.Out`: IMPL-FC / Out — **machine certificate of `FIN.finalOut`**
--
--   - `Solutions.IMPL.SYN.MeasB`: IMPL-SYN / MeasB — certificates for the lifting parameters
--
--   - `Solutions.IMPL.SYN.MeasC`: IMPL-SYN / MeasC — certificates for `sublists'` and the char-2 lifted functional
--
--   - `Solutions.IMPL.SYN.MeasD`: IMPL-SYN / MeasD — certificates for the odd-prime functional
--
--   - `Solutions.IMPL.VO.Hyp`: IMPL-VO / Hyp — the SYN-dependent certificates taken as hypotheses (fork IMPL-SYN)
--
--   - `Solutions.IMPL.VO.Calc`: IMPL-VO / Calc — calculus additions and the first-order table reader
--
--   - `Solutions.IMPL.VO.CertV1`: IMPL-VO / CertV1 — certificates for the verifier polynomial (`sR`, `affR`, `prodAffR`, `PvR`, `QR`)
--
--   - `Solutions.IMPL.VO.CertV2`: IMPL-VO / CertV2 — well-formedness tests of the verifier (`wfS`, `wfEdge`, `wfProp`)
--
--   - `Solutions.IMPL.VO.CertG`: IMPL-VO / CertG — the syndrome side of the query: `canonS`, `decGB`, `synRB`, `TsB`
--
--   - `Solutions.IMPL.VO.CertV3`: IMPL-VO / CertV3 — register subtraction, register sums, the verifier, direct registers
--
--   - `Solutions.IMPL.VO.CertP`: IMPL-VO / CertP — the oracle prime `orcPrime`, the parameters and the verifier context
--
--   - `Solutions.IMPL.VO.CertO`: IMPL-VO / CertO — the oracle query `orcQuery n r k (T n k) ρ vals D S`
--
--   - `Solutions.IMPL.VO.Shape`: IMPL-VO / Shape — Φ-shape bounds
--
--   It builds on the parts `HRC_CORE2`, `HRC_IMPL6`, `HRC_IMPL7`, `HRC_IMPL8`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_3a.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Division
import Definitions.hex_a3.hex_e4.Def_HRC_CORE2
import Definitions.hex_55.hex_3a.Def_HRC_IMPL6
import Definitions.hex_83.hex_52.Def_HRC_IMPL7
import Definitions.hex_79.hex_75.Def_HRC_IMPL8

section
set_option linter.dupNamespace false
set_option linter.unusedVariables false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.AGM HypRecov.CORE
def Ψ (n r k : ℕ) : ℕ :=
  (n + 1) * (r + 1) * (k + 1) + (Nat.log 2 (4 * (n * n)) + 1) + wG (agmLevel n) +
    FIN.finE (finP0 n r) n (k * (n - 1)) + FIN.finE (K2.k2P0 n r) n 0 +
    FIN.finE (K2.k2P0F n r) n (n - 1) + Nat.clog 2 (r + 1)
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k : Y → ℕ}
  (hn : PL sz n encY tNat) (hr : PL sz r encY tNat) (hk : PL sz k encY tNat)
  (hΨ : ∀ y, Ψ (n y) (r y) (k y) ≤ sz y)
include hn hr hk hΨ
theorem E1_w : PL sz (fun y => Nat.log 2 (4 * (n y * n y)) + 1) encY tNat :=
  (PL.ls (PR.logc_ls 4 : LS (fun P : ℕ => Nat.log 2 (4 * P) + 1) tNat tNat) (PL.natMul' hn hn)).congr fun _ => rfl
theorem agmL_w : PL sz (fun y => agmL (n y)) encY tNat :=
  (PL.natAdd' (PL.ls LS.log2 hn) (PL.const 1)).congr fun _ => rfl
theorem agmLevel_w : PL sz (fun y => agmLevel (n y)) encY tNat :=
  SYN.gfLevel_pl.comp_le (E1_w hn hr hk hΨ) fun y => by have := hΨ y; unfold Ψ at this; omega
theorem dl_w : PL sz (fun y => d (agmLevel (n y))) encY tNat :=
  (PL.ls LS.natOfUnary (PL.dU.comp_le (agmLevel_w hn hr hk hΨ) fun y => by
    have := hΨ y; unfold Ψ at this; omega)).congr fun _ => rfl
theorem finB_w : PL sz (fun y => finB (n y)) encY tNat :=
  (PL.natAdd' (PL.natMul' (PL.const 8) (agmL_w hn hr hk hΨ)) (PL.const 28)).congr fun _ => rfl
theorem finD1_w : PL sz (fun y => finD1 (n y)) encY tNat :=
  (PL.natAdd' (dl_w hn hr hk hΨ) (PL.const 1)).congr fun _ => rfl
theorem finX0_w {F : Y → ℕ} (hF : PL sz F encY tNat) :
    PL sz (fun y => FIN.finX0 (n y) (F y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' hn hn) (PL.natAdd' hF (PL.const 1)))
    (PL.natAdd' (PL.natAdd' hn hF) (PL.const 1))).congr fun _ => rfl
theorem finE_w {P0 F : Y → ℕ} (hP0 : PL sz P0 encY tNat) (hF : PL sz F encY tNat) :
    PL sz (fun y => FIN.finE (P0 y) (n y) (F y)) encY tNat :=
  (PL.natAdd' (PL.natMul' (PL.const 2) (PL.ls LS.log2 (PL.natAdd' hP0 (finX0_w hn hr hk hΨ hF))))
    (PL.const 42)).congr fun _ => rfl
theorem finP_w {P0 F : Y → ℕ} (hP0 : PL sz P0 encY tNat) (hF : PL sz F encY tNat)
    (hb : ∀ y, FIN.finE (P0 y) (n y) (F y) ≤ sz y) :
    PL sz (fun y => FIN.finP (P0 y) (n y) (F y)) encY tNat :=
  PL.pow_w 2 (finE_w hn hr hk hΨ hP0 hF) hb
theorem finP0_w : PL sz (fun y => finP0 (n y) (r y)) encY tNat :=
  PL.natAdd' (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul'
    (PL.const 256) (agmL_w hn hr hk hΨ)) (PL.natMul' (PL.natMul' hn hn) hn))
    (finB_w hn hr hk hΨ)) (finD1_w hn hr hk hΨ)) (PL.natMul' hn hn)) hr) (PL.const 1)
  |>.congr fun y => by simp only [finP0, pow_succ, pow_zero, one_mul]
theorem finPP_w : PL sz (fun y => finPP (n y) (r y) (k y)) encY tNat :=
  finP_w hn hr hk hΨ (finP0_w hn hr hk hΨ) (PL.natMul' hk (PL.natSub' hn (PL.const 1)))
    fun y => by have := hΨ y; unfold Ψ at this; omega
theorem finT_w : PL sz (fun y => finT (n y) (r y) (k y)) encY tNat :=
  (PL.ls PR.primeTrials_ls ((finPP_w hn hr hk hΨ).prod (PL.const 7))).congr fun _ => rfl
theorem finBits_w : PL sz (fun y => finBits (n y) (r y) (k y)) encY tNat :=
  (PL.ls PR.primeBits_ls (finPP_w hn hr hk hΨ)).congr fun _ => rfl
theorem finSL_w : PL sz (fun y => finSL (n y) (r y) (k y)) encY tNat :=
  (PL.natAdd' (PL.natAdd' (dl_w hn hr hk hΨ) (dl_w hn hr hk hΨ)) (PL.ls PR.lenP_ls (finPP_w hn hr hk hΨ))).congr fun _ => rfl
theorem finNS_w : PL sz (fun y => finNS (n y) (r y) (k y)) encY tNat :=
  (PL.natMul' (agmL_w hn hr hk hΨ) (PL.natMul' (finB_w hn hr hk hΨ) (finSL_w hn hr hk hΨ))).congr fun _ => rfl
theorem finTB_w : PL sz (fun y => finT (n y) (r y) (k y) * finBits (n y) (r y) (k y)) encY tNat :=
  (PL.natMul' (finT_w hn hr hk hΨ) (finBits_w hn hr hk hΨ)).congr fun _ => rfl
theorem finN_w : PL sz (fun y => finN (n y) (r y) (k y)) encY tNat :=
  (PL.natAdd' (finTB_w hn hr hk hΨ) (finNS_w hn hr hk hΨ)).congr fun _ => rfl
theorem finNR_w : PL sz (fun y => finNR (n y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' hn (agmL_w hn hr hk hΨ)) (finB_w hn hr hk hΨ))
    (finD1_w hn hr hk hΨ)) (PL.const 3)).congr fun _ => rfl
theorem k2c_w : PL sz (fun y => k2c (r y)) encY tNat :=
  (PL.ls LS.clog2 (PL.natAdd' hr (PL.const 1))).congr fun _ => rfl
theorem k2h_w : PL sz (fun y => K2.k2h (r y)) encY tNat :=
  PL.pow_w 2 (k2c_w hn hr hk hΨ) fun y => by have := hΨ y; unfold Ψ at this; omega
theorem k2L_w : PL sz (fun y => K2.k2L (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.const 72) (k2h_w hn hr hk hΨ))
    (PL.natAdd' (PL.ls LS.log2 (PL.natAdd' hn (PL.const 128))) (PL.const 1))).congr fun _ => rfl
theorem k2M_w : PL sz (fun y => K2.k2M (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (k2L_w hn hr hk hΨ) (k2h_w hn hr hk hΨ)) (agmL_w hn hr hk hΨ)) hn).congr fun _ => rfl
theorem k2B_w : PL sz (fun y => K2.k2B (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.const 4) (PL.natAdd' (PL.ls LS.log2 (k2M_w hn hr hk hΨ)) (PL.const 9))).congr fun _ => rfl
theorem k2P0_w : PL sz (fun y => K2.k2P0 (n y) (r y)) encY tNat :=
  (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.const 512)
    (k2M_w hn hr hk hΨ)) (k2B_w hn hr hk hΨ)) (PL.natAdd' (dl_w hn hr hk hΨ) (PL.const 1)))
    (PL.natMul' hn hn)) (PL.natMul' hn hn)) hr).congr fun _ => rfl
theorem k2P_w : PL sz (fun y => K2.k2P (n y) (r y)) encY tNat :=
  finP_w hn hr hk hΨ (k2P0_w hn hr hk hΨ) (PL.const 0)
    fun y => by have := hΨ y; unfold Ψ at this; omega
theorem k2S_w {P : Y → ℕ} (hP : PL sz P encY tNat) : PL sz (fun y => K2.k2S (n y) (P y)) encY tNat :=
  (PL.natAdd' (PL.natAdd' (dl_w hn hr hk hΨ) (dl_w hn hr hk hΨ))
    (PL.natAdd' (PL.ls LS.log2 (PL.natMul' (PL.const 4) hP)) (PL.const 1))).congr fun _ => rfl
theorem k2m_w {B P : Y → ℕ} (hB : PL sz B encY tNat) (hP : PL sz P encY tNat) :
    PL sz (fun y => K2.k2m (n y) (B y) (P y)) encY tNat :=
  (PL.natMul' (agmL_w hn hr hk hΨ) (PL.natMul' hB (k2S_w hn hr hk hΨ hP))).congr fun _ => rfl
theorem k2MF_w : PL sz (fun y => K2.k2MF (n y)) encY tNat :=
  (PL.natMul' (agmL_w hn hr hk hΨ) hn).congr fun _ => rfl
theorem k2BF_w : PL sz (fun y => K2.k2BF (n y)) encY tNat :=
  (PL.natMul' (PL.const 4) (PL.natAdd' (PL.ls LS.log2 (k2MF_w hn hr hk hΨ)) (PL.const 9))).congr fun _ => rfl
theorem k2P0F_w : PL sz (fun y => K2.k2P0F (n y) (r y)) encY tNat :=
  (PL.natAdd' (PL.natAdd' (PL.natAdd' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.const 512)
    (k2MF_w hn hr hk hΨ)) (k2BF_w hn hr hk hΨ)) (PL.natAdd' (dl_w hn hr hk hΨ) (PL.const 1)))
    (PL.natMul' hn hn)) (PL.natMul' hn hn)) hr) (PL.const 1)).congr fun _ => rfl
theorem k2PF_w : PL sz (fun y => K2.k2PF (n y) (r y)) encY tNat :=
  finP_w hn hr hk hΨ (k2P0F_w hn hr hk hΨ) (PL.natSub' hn (PL.const 1))
    fun y => by have := hΨ y; unfold Ψ at this; omega
theorem nCol_w : PL sz (fun y => nCol (n y) (r y)) encY tNat :=
  (PL.natMul' (k2L_w hn hr hk hΨ) (PL.natMul' hn (k2c_w hn hr hk hΨ))).congr fun _ => rfl
theorem nPK_w : PL sz (fun y => nPK (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.ls PR.primeTrials_ls ((k2P_w hn hr hk hΨ).prod (PL.const 7)))
    (PL.ls PR.primeBits_ls (k2P_w hn hr hk hΨ))).congr fun _ => rfl
theorem nSd_w : PL sz (fun y => nSd (n y) (r y)) encY tNat :=
  (PL.natMul' (k2L_w hn hr hk hΨ) (PL.natMul' (k2h_w hn hr hk hΨ)
    (k2m_w hn hr hk hΨ (k2B_w hn hr hk hΨ) (k2P_w hn hr hk hΨ)))).congr fun _ => rfl
theorem nPF_w : PL sz (fun y => nPF (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.ls PR.primeTrials_ls ((k2PF_w hn hr hk hΨ).prod (PL.const 7)))
    (PL.ls PR.primeBits_ls (k2PF_w hn hr hk hΨ))).congr fun _ => rfl
theorem nSF_w : PL sz (fun y => nSF (n y) (r y)) encY tNat :=
  (k2m_w hn hr hk hΨ (k2BF_w hn hr hk hΨ) (k2PF_w hn hr hk hΨ)).congr fun _ => rfl
theorem k2N_w : PL sz (fun y => k2N (n y) (r y)) encY tNat :=
  (PL.natAdd' (nCol_w hn hr hk hΨ) (PL.natAdd' (nPK_w hn hr hk hΨ) (PL.natAdd' (nSd_w hn hr hk hΨ)
    (PL.natAdd' (nPF_w hn hr hk hΨ) (nSF_w hn hr hk hΨ))))).congr fun _ => rfl
theorem nRK_w : PL sz (fun y => nRK (n y) (r y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' (k2L_w hn hr hk hΨ) hn)
    (agmL_w hn hr hk hΨ)) (k2B_w hn hr hk hΨ)) (finD1_w hn hr hk hΨ)) (PL.const 3)).congr fun _ => rfl
theorem nRF_w : PL sz (fun y => nRF (n y)) encY tNat :=
  (PL.natMul' (PL.natMul' (PL.natMul' (PL.natMul' hn (agmL_w hn hr hk hΨ)) (k2BF_w hn hr hk hΨ))
    (finD1_w hn hr hk hΨ)) (PL.const 3)).congr fun _ => rfl
end
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnit frame length_encPair encList_cons
  encList_nil length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FLOW
abbrev FO := ℕ × ℕ × List (List ℕ) × List ℕ
abbrev encFO : ℕ × ℕ × List (List ℕ) × List ℕ ↪ List Bool :=
  encPair tNat (encPair tNat (encPair (encList (encList tNat)) (encList tNat)))
def SOut (x : FO) : ℕ := x.1 + x.2.1 + 1 + (x.2.2.1.map (fun e => e.length + 1)).sum
def ΦO (x : FO) : ℕ := 8 * SOut x * ((8 * SOut x).bits.length + 1)
theorem o_sum_succ (D : List (List ℕ)) :
    (D.map (fun e => e.length + 1)).sum = (D.map List.length).sum + D.length := by
  induction D with
  | nil => rfl
  | cons e D ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
theorem o_SOut_ge (x : FO) :
    x.1 + x.2.1 + 1 + (x.2.2.1.map List.length).sum + x.2.2.1.length ≤ SOut x := by
  unfold SOut; rw [o_sum_succ]; omega
theorem o_bits_le (x : FO) {a : ℕ} (h : a ≤ 8 * SOut x) :
    a.bits.length ≤ (8 * SOut x).bits.length := length_bits_le_of_le' h
theorem o_n_bound (x : FO) : (x.1 + 1) * (x.1.bits.length + 1) ≤ ΦO x := by
  have h1 := o_SOut_ge x
  have h2 := o_bits_le x (a := x.1) (by omega)
  unfold ΦO
  exact Nat.mul_le_mul (by omega) (by omega)
theorem o_ls_bcons : LS (fun p : Bool × List Bool => p.1 :: p.2) (encPair encBool tBits) tBits :=
  (HypRecov.LS.LS.append (HypRecov.LS.LS.singleton.comp LS.fst) LS.snd).congr fun _ => rfl
theorem o_ls_bapp : LS (fun p : List Bool × List Bool => p.1 ++ p.2) (encPair tBits tBits) tBits :=
  HypRecov.LS.LS.append LS.fst LS.snd
theorem o_encNat_frame (v : ℕ) : HypRecov.encNat v = frame v.bits := rfl
theorem o_length_encNat (v : ℕ) : (HypRecov.encNat v).length = 2 * v.bits.length + 1 := by
  rw [o_encNat_frame, length_frame]
theorem o_ls_encNat : LS (fun v : ℕ => HypRecov.encNat v) tNat tBits :=
  LS.of_enc_eq (encMid := encPair tNat encUnit) (LS.prod LS.id (LS.const ())) fun v => by
    rw [Turing.MultiTapeTM.encPair_apply]
    simp [o_encNat_frame, Turing.MultiTapeTM.encNat_apply, Turing.MultiTapeTM.encBits_apply]
theorem o_foldl_app {A : Type} (g : A → List Bool) : ∀ (l : List A) (acc : List Bool),
    l.foldl (fun acc a => acc ++ g a) acc = acc ++ l.flatMap g
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, o_foldl_app g l]; simp
theorem o_flatMapW {Y A : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encA : A ↪ List Bool}
    {list : Y → List A} {g : Y → A → List Bool}
    (hlist : PL sz list encY (encList encA))
    (hg : PL (fun q : Y × A => sz q.1) (fun q => g q.1 q.2) (encPair encY encA) tBits)
    (hout : ∃ c, ∀ y, ((list y).flatMap (g y)).length ≤ c * (sz y + (encY y).length + 1)) :
    PL sz (fun y => (list y).flatMap (g y)) encY tBits := by
  obtain ⟨c, hc⟩ := hout
  have h := PL.foldW (encS := tBits) (step := fun y acc a => acc ++ g y a) (init := fun _ => [])
    hlist (PL.const []) (PL.ls₂ o_ls_bapp (PL.snd' pl1) (lift_t hg))
    ⟨c, fun y i _ => by
      rw [o_foldl_app, List.nil_append, Turing.MultiTapeTM.encBits_apply]
      have h1 : (((list y).take i).flatMap (g y)).length ≤ ((list y).flatMap (g y)).length := by
        conv_rhs => rw [← List.take_append_drop i (list y)]
        rw [List.flatMap_append, List.length_append]; omega
      exact h1.trans (hc y)⟩
  exact h.congr fun y => by rw [o_foldl_app, List.nil_append]
theorem o_length_flatMap_le {A : Type} (enc : A ↪ List Bool) (g : A → List Bool) (a b : ℕ) :
    ∀ l : List A, (∀ e ∈ l, (g e).length ≤ a * (2 * (enc e).length + 1) + b) →
      (l.flatMap g).length ≤ a * (encList enc l).length + l.length * b
  | [], _ => by simp
  | e :: l, h => by
    have h1 := h e List.mem_cons_self
    have h2 := o_length_flatMap_le enc g a b l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.length_append, encList_cons, List.length_append, length_frame,
      List.length_cons]
    nlinarith
theorem o_encList_map_le {A B : Type} (enc : A ↪ List Bool) (enc' : B ↪ List Bool) (f : A → B)
    (c : ℕ) : ∀ l : List A, (∀ a ∈ l, (enc' (f a)).length ≤ c * (2 * (enc a).length + 1)) →
      (encList enc' (l.map f)).length ≤ (2 * c + 1) * (encList enc l).length
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := o_encList_map_le enc enc' f c l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, encList_cons, encList_cons, List.length_append, List.length_append,
      length_frame, length_frame]
    nlinarith
theorem o_mem_rng {n : ℕ} {e : List ℕ} {v : ℕ} : v ∈ rng n e ↔ v < n ∧ v ∈ e := by
  simp [rng]
theorem o_rng_nodup (n : ℕ) (e : List ℕ) : (rng n e).Nodup := List.nodup_range.filter _
theorem o_rng_subset (n : ℕ) (e : List ℕ) : rng n e ⊆ e := fun _ hv => (o_mem_rng.1 hv).2
theorem o_length_rng (n : ℕ) (e : List ℕ) : (rng n e).length ≤ e.length :=
  ((o_rng_nodup n e).subperm (o_rng_subset n e)).length_le
theorem o_length_rng_n (n : ℕ) (e : List ℕ) : (rng n e).length ≤ n := by
  have := (List.filter_sublist (p := fun v => e.contains v) (l := List.range n)).length_le
  simpa [rng] using this
theorem o_encNL_rng (n : ℕ) (e : List ℕ) :
    (encList tNat (rng n e)).length ≤ (encList tNat e).length :=
  length_encList_le_of_nodup_subset _ (o_rng_nodup n e) (o_rng_subset n e)
theorem o_encNL_rng_n (n : ℕ) (e : List ℕ) :
    (encList tNat (rng n e)).length ≤ (rng n e).length * (2 * n.bits.length + 1) :=
  length_encList_le_unif _ _ _ fun v hv => by
    rw [Turing.MultiTapeTM.encNat_apply]
    exact length_bits_le_of_le' (o_mem_rng.1 hv).1.le
theorem o_rng_w {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n : Y → ℕ} {e : Y → List ℕ}
    (hn : PL sz n encY tNat) (he : PL sz e encY (encList tNat))
    (h : ∀ y, (n y + 1) * ((n y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => rng (n y) (e y)) encY (encList tNat) :=
  (PL.filterW (t := fun y v => (e y).contains v) (PL.range' hn h)
    (PL.contains' (pull pl1 he) pl2)).congr fun _ => rfl
theorem o_length_encSetL (n : ℕ) (l : List ℕ) :
    (encSetL n l).length ≤ 2 * (encList tNat l).length + 1 := by
  unfold encSetL
  have h1 := o_length_flatMap_le tNat (fun v => true :: HypRecov.encNat v) 1 1 (rng n l) fun v _ => by
    rw [List.length_cons, o_length_encNat, Turing.MultiTapeTM.encNat_apply]; omega
  have h2 := Turing.MultiTapeTM.length_le_length_encList tNat (rng n l)
  have h3 := o_encNL_rng n l
  rw [List.length_append, List.length_singleton]
  omega
theorem o_encSetL_w {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n : Y → ℕ} {e : Y → List ℕ}
    (hn : PL sz n encY tNat) (he : PL sz e encY (encList tNat))
    (h : ∀ y, (n y + 1) * ((n y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => encSetL (n y) (e y)) encY tBits := by
  obtain ⟨c, hc⟩ := he.length_le
  have hg : PL (fun q : Y × ℕ => sz q.1) (fun q => true :: HypRecov.encNat q.2) (encPair encY tNat)
      tBits := PL.of_LS (o_ls_bcons.comp ((LS.const true).prod (o_ls_encNat.comp LS.snd)))
  have hf := o_flatMapW (g := fun _ v => true :: HypRecov.encNat v) (o_rng_w hn he h) hg
    ⟨2 * c, fun y => by
      have h1 := o_length_flatMap_le tNat (fun v => true :: HypRecov.encNat v) 1 1 (rng (n y) (e y))
        fun v _ => by rw [List.length_cons, o_length_encNat, Turing.MultiTapeTM.encNat_apply]; omega
      have h2 := Turing.MultiTapeTM.length_le_length_encList tNat (rng (n y) (e y))
      have h3 := o_encNL_rng (n y) (e y)
      have h4 := hc y
      dsimp only at h4 ⊢
      nlinarith⟩
  exact (PL.ls₂ o_ls_bapp hf (PL.const [false])).congr fun _ => rfl
theorem o_length_hatHL (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) :
    (hatHL n k D labels).length ≤ D.length + n := by
  unfold hatHL
  rw [List.length_append, List.length_map, List.length_map]
  have := (List.filter_sublist (p := starV n labels) (l := List.range n)).length_le
  simp only [List.length_range] at this
  omega
theorem o_sum_hatHL (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) :
    ((hatHL n k D labels).map fun p => p.1.length).sum ≤ (D.map List.length).sum + 2 * n := by
  unfold hatHL
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((D.map ((fun p : List ℕ × ℕ => p.1.length) ∘ fun e => (rng n e, 1))).sum) ≤
      (D.map List.length).sum := by
    apply List.sum_le_sum
    intro e _
    exact o_length_rng n e
  have h2 : ((((List.range n).filter (starV n labels)).map
      ((fun p : List ℕ × ℕ => p.1.length) ∘ fun v => (rng n [labels.getD v 0, v], k))).sum) ≤
      ((List.range n).filter (starV n labels)).length * 2 := by
    have := List.sum_le_card_nsmul (((List.range n).filter (starV n labels)).map
      ((fun p : List ℕ × ℕ => p.1.length) ∘ fun v => (rng n [labels.getD v 0, v], k))) 2
      (fun a ha => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
        exact (o_length_rng n _).trans (by simp))
    simpa [smul_eq_mul, List.length_map] using this
  have h3 := (List.filter_sublist (p := starV n labels) (l := List.range n)).length_le
  simp only [List.length_range] at h3
  omega
theorem o_ΦF_le (x : FO) (u v : ℕ) (hu : u ≤ x.1) (hv : v ≤ x.1) :
    ΦF (x.1, hatHL x.1 x.2.1 x.2.2.1 x.2.2.2, u, v, x.2.1) ≤ ΦO x := by
  have h1 := o_length_hatHL x.1 x.2.1 x.2.2.1 x.2.2.2
  have h2 := o_sum_hatHL x.1 x.2.1 x.2.2.1 x.2.2.2
  have h3 := o_SOut_ge x
  unfold ΦF LI BI NI AI ΦO
  dsimp only
  have h4 : (x.1 + 2 * (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2).length + x.2.1 + u + v + 1).bits.length ≤
      (8 * SOut x).bits.length := o_bits_le x (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)
theorem o_len_D (x : FO) : (encList (encList tNat) x.2.2.1).length ≤ (encFO x).length := by
  simp only [length_encPair]; omega
theorem hatHL_pl : PL ΦO (fun x : FO => hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) encFO encH := by
  have hn : PL ΦO (fun x : FO => x.1) encFO tNat := PL.fst' PL.id
  have hk : PL ΦO (fun x : FO => x.2.1) encFO tNat := PL.fst' (PL.snd' PL.id)
  have hD : PL ΦO (fun x : FO => x.2.2.1) encFO (encList (encList tNat)) :=
    PL.fst' (PL.snd' (PL.snd' PL.id))
  have hlab : PL ΦO (fun x : FO => x.2.2.2) encFO (encList tNat) := PL.snd' (PL.snd' (PL.snd' PL.id))
  have hf1 : PL (fun q : FO × List ℕ => ΦO q.1) (fun q => (rng q.1.1 q.2, 1))
      (encPair encFO (encList tNat)) (encPair (encList tNat) tNat) :=
    (o_rng_w (pull pl1 hn) pl2 (fun q => o_n_bound q.1)).prod (PL.const 1)
  have hP1 := PL.mapW (f := fun (x : FO) (e : List ℕ) => (rng x.1 e, 1)) hD hf1
    ⟨5, fun x => by
      have h1 := o_encList_map_le (encList tNat) (encPair (encList tNat) tNat)
        (fun e => (rng x.1 e, 1)) 2 x.2.2.1 fun e _ => by
          rw [length_encPair]
          have := o_encNL_rng x.1 e
          simp only [Turing.MultiTapeTM.encNat_apply]
          have : (Nat.bits 1).length = 1 := by decide
          omega
      have h2 := o_len_D x
      omega⟩
  have hg : PL (fun q : FO × ℕ => ΦO q.1) (fun q => q.1.2.2.2.getD q.2 0) (encPair encFO tNat) tNat :=
    PL.ls (HypRecov.IMPL.K2.getD_ls 0) ((pull pl1 hlab).prod pl2)
  have ht : PL (fun q : FO × ℕ => ΦO q.1) (fun q => starV q.1.1 q.1.2.2.2 q.2) (encPair encFO tNat)
      encBool :=
    (PL.and' (PL.natLt' hg (pull pl1 hn)) (PL.not' (PL.natEq' hg pl2))).congr fun _ => rfl
  have hlist := PL.filterW (t := fun (x : FO) v => starV x.1 x.2.2.2 v) (PL.range' hn o_n_bound) ht
  have he : PL (fun q : FO × ℕ => ΦO q.1) (fun q => [q.1.2.2.2.getD q.2 0, q.2]) (encPair encFO tNat)
      (encList tNat) :=
    PL.ls₂ FLOW.LS.cons hg (PL.ls₂ FLOW.LS.cons pl2 (PL.const []))
  have hf2 : PL (fun q : FO × ℕ => ΦO q.1) (fun q => (rng q.1.1 [q.1.2.2.2.getD q.2 0, q.2], q.1.2.1))
      (encPair encFO tNat) (encPair (encList tNat) tNat) :=
    (o_rng_w (pull pl1 hn) he (fun q => o_n_bound q.1)).prod (pull pl1 hk)
  have hP2 := PL.mapW (f := fun (x : FO) v => (rng x.1 [x.2.2.2.getD v 0, v], x.2.1)) hlist hf2
    ⟨3, fun x => by
      set L := (8 * SOut x).bits.length
      have hS := o_SOut_ge x
      have hnL : x.1.bits.length ≤ L := o_bits_le x (by omega)
      have hkL : x.2.1.bits.length ≤ L := o_bits_le x (by omega)
      have h1 := length_encList_le_unif (encPair (encList tNat) tNat)
        ((((List.range x.1).filter (starV x.1 x.2.2.2)).map
          fun v => (rng x.1 [x.2.2.2.getD v 0, v], x.2.1))) (9 * L + 5) fun p hp => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
          rw [length_encPair, Turing.MultiTapeTM.encNat_apply]
          have := o_encNL_rng_n x.1 [x.2.2.2.getD v 0, v]
          have := o_length_rng x.1 [x.2.2.2.getD v 0, v]
          simp only [List.length_cons, List.length_nil] at *
          nlinarith
      have h2 := (List.filter_sublist (p := starV x.1 x.2.2.2) (l := List.range x.1)).length_le
      simp only [List.length_map, List.length_range] at h1 h2
      have h3 : ((List.filter (starV x.1 x.2.2.2) (List.range x.1)).length) * (2 * (9 * L + 5) + 1)
          ≤ SOut x * (19 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      unfold ΦO
      nlinarith⟩
  exact (PL.append' hP1 hP2).congr fun _ => rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnit frame length_encPair encList_cons
  encList_nil length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.FLOW HypRecov.FLOW
def crispBC (n k : ℕ) (H : List (List ℕ × ℕ)) (e : List ℕ) : Bool :=
  (List.range n).any fun u => e.contains u && (List.range n).any fun v =>
    e.contains v && !decide (u = v) && decide ((capFlowL n H (min u n) (min v n) k).1 < k)
theorem o_any_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) →
    l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
      o_any_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem crispBC_eq (n k : ℕ) (H : List (List ℕ × ℕ)) (e : List ℕ) :
    crispBC n k H e = crispBL n k H e := by
  unfold crispBC crispBL
  refine o_any_congr fun u hu => ?_
  congr 1
  refine o_any_congr fun v hv => ?_
  rw [min_eq_left (List.mem_range.1 hu).le, min_eq_left (List.mem_range.1 hv).le]
theorem o_min_pl {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {a b : Y → ℕ}
    (ha : PL sz a encY tNat) (hb : PL sz b encY tNat) : PL sz (fun y => min (a y) (b y)) encY tNat :=
  (PL.ite (PL.natLe' ha hb) ha hb).congr fun y => by
    by_cases h : a y ≤ b y
    · simp [h]
    · simp [h, min_eq_right (Nat.le_of_not_le h)]
theorem o_PL_of_CS {α β : Type} {Φ : α → ℕ} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : CS Φ f encIn encOut) : PL Φ f encIn encOut := by
  obtain ⟨d, h⟩ := h; exact ⟨d, h⟩
theorem o_CS_of_PL {α β : Type} {Φ : α → ℕ} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : PL Φ f encIn encOut) : CS Φ f encIn encOut := by
  obtain ⟨d, h⟩ := h; exact ⟨d, h⟩
section Certs
abbrev Y1 := FO × List ℕ
abbrev Y2 := Y1 × ℕ
abbrev Y3 := Y2 × ℕ
theorem o_hn : PL ΦO (fun x : FO => x.1) encFO tNat := PL.fst' PL.id
theorem o_hk : PL ΦO (fun x : FO => x.2.1) encFO tNat := PL.fst' (PL.snd' PL.id)
theorem o_hD : PL ΦO (fun x : FO => x.2.2.1) encFO (encList (encList tNat)) :=
  PL.fst' (PL.snd' (PL.snd' PL.id))
theorem o_test3 : PL (fun q : Y3 => ΦO q.1.1.1)
    (fun q => q.1.1.2.contains q.2 && !decide (q.1.2 = q.2) &&
      decide ((capFlowL q.1.1.1.1 (hatHL q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2)
        (min q.1.2 q.1.1.1.1) (min q.2 q.1.1.1.1) q.1.1.1.2.1).1 < q.1.1.1.2.1))
    (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) encBool := by
  have gx : PL (fun q : Y3 => ΦO q.1.1.1) (fun q => q.1.1.1)
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) encFO :=
    PL.fst' (PL.fst' (PL.fst' PL.id))
  have he : PL (fun q : Y3 => ΦO q.1.1.1) (fun q => q.1.1.2)
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) (encList tNat) :=
    PL.snd' (PL.fst' (PL.fst' PL.id))
  have hu : PL (fun q : Y3 => ΦO q.1.1.1) (fun q => q.1.2)
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) tNat := PL.snd' (PL.fst' PL.id)
  have hv : PL (fun q : Y3 => ΦO q.1.1.1) (fun q => q.2)
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) tNat := PL.snd' PL.id
  have hn := pull gx o_hn
  have hk := pull gx o_hk
  have hH := pull gx hatHL_pl
  have hg : PL (fun q : Y3 => ΦO q.1.1.1)
      (fun q => (q.1.1.1.1, hatHL q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2,
        min q.1.2 q.1.1.1.1, min q.2 q.1.1.1.1, q.1.1.1.2.1))
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) encFI :=
    hn.prod (hH.prod ((o_min_pl hu hn).prod ((o_min_pl hv hn).prod hk)))
  have hcap : PL (fun q : Y3 => ΦO q.1.1.1)
      (fun q => capFlowL q.1.1.1.1 (hatHL q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2)
        (min q.1.2 q.1.1.1.1) (min q.2 q.1.1.1.1) q.1.1.1.2.1)
      (encPair (encPair (encPair encFO (encList tNat)) tNat) tNat) (encPair tNat encNL) := by
    have hc : PL ΦF (fun x : FI => capFlowL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encFI
        (encPair tNat encNL) := o_PL_of_CS capFlowL_cs
    have h := PL.comp_le (sz' := ΦF) (f := fun x : FI => capFlowL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      hc hg fun q => o_ΦF_le q.1.1.1 (min q.1.2 q.1.1.1.1) (min q.2 q.1.1.1.1) (min_le_right _ _)
        (min_le_right _ _)
    exact h
  exact PL.and' (PL.and' (PL.contains' he hv) (PL.not' (PL.natEq' hu hv))) (PL.natLt' (PL.fst' hcap) hk)
theorem o_test2 : PL (fun q : Y2 => ΦO q.1.1)
    (fun q => q.1.2.contains q.2 && (List.range q.1.1.1).any fun v =>
      q.1.2.contains v && !decide (q.2 = v) &&
      decide ((capFlowL q.1.1.1 (hatHL q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2)
        (min q.2 q.1.1.1) (min v q.1.1.1) q.1.1.2.1).1 < q.1.1.2.1))
    (encPair (encPair encFO (encList tNat)) tNat) encBool := by
  have gx : PL (fun q : Y2 => ΦO q.1.1) (fun q => q.1.1)
      (encPair (encPair encFO (encList tNat)) tNat) encFO := PL.fst' (PL.fst' PL.id)
  have he : PL (fun q : Y2 => ΦO q.1.1) (fun q => q.1.2)
      (encPair (encPair encFO (encList tNat)) tNat) (encList tNat) := PL.snd' (PL.fst' PL.id)
  have hu : PL (fun q : Y2 => ΦO q.1.1) (fun q => q.2)
      (encPair (encPair encFO (encList tNat)) tNat) tNat := PL.snd' PL.id
  have hn := pull gx o_hn
  have hany := PL.anyW (sz := fun q : Y2 => ΦO q.1.1) (list := fun q : Y2 => List.range q.1.1.1)
    (t := fun (q : Y2) (v : ℕ) => q.1.2.contains v && !decide (q.2 = v) &&
      decide ((capFlowL q.1.1.1 (hatHL q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2)
        (min q.2 q.1.1.1) (min v q.1.1.1) q.1.1.2.1).1 < q.1.1.2.1))
    (PL.range' hn fun q => o_n_bound q.1.1) o_test3
  exact PL.and' (PL.contains' he hu) hany
theorem o_test1 : PL (fun q : Y1 => ΦO q.1)
    (fun q => crispBC q.1.1 q.1.2.1 (hatHL q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) q.2)
    (encPair encFO (encList tNat)) encBool := by
  have gx : PL (fun q : Y1 => ΦO q.1) (fun q => q.1) (encPair encFO (encList tNat)) encFO :=
    PL.fst' PL.id
  have hn := pull gx o_hn
  exact (PL.anyW (sz := fun q : Y1 => ΦO q.1) (list := fun q : Y1 => List.range q.1.1)
    (t := fun (q : Y1) (u : ℕ) => q.2.contains u && (List.range q.1.1).any fun v =>
      q.2.contains v && !decide (u = v) &&
      decide ((capFlowL q.1.1 (hatHL q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)
        (min u q.1.1) (min v q.1.1) q.1.2.1).1 < q.1.2.1))
    (PL.range' hn fun q => o_n_bound q.1) o_test2).congr fun _ => rfl
theorem o_Ls : PL ΦO (fun x : FO => (x.2.2.1.filter
      (crispBL x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2))).insertionSort (· ≤ ·))
    encFO (encList (encList tNat)) := by
  have h := PL.filterW (t := fun (x : FO) e => crispBC x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) e)
    o_hD o_test1
  refine (PL.ls HypRecov.IMPL.K2.insertionSort_ls h).congr fun x => ?_
  congr 1
  exact List.filter_congr fun e _ => crispBC_eq _ _ _ _
theorem o_Cls : PL ΦO (fun x : FO => bigClassesKL x.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.1)
    encFO (encList (encList tNat)) := by
  have hb : PL Φcl (fun c : CI => bigClassesKL c.1 c.2.1 c.2.2) encCI (encList encNL) :=
    o_PL_of_CS bigClassesKL_cs
  have hg : PL ΦO (fun x : FO => ((x.1, hatHL x.1 x.2.1 x.2.2.1 x.2.2.2, x.2.1) : CI)) encFO encCI :=
    o_hn.prod (hatHL_pl.prod o_hk)
  have h := PL.comp_le (sz' := Φcl) (f := fun c : CI => bigClassesKL c.1 c.2.1 c.2.2) hb hg
    fun x => show ΦF (x.1, hatHL x.1 x.2.1 x.2.2.1 x.2.2.2, x.1, x.1, x.2.1) ≤ ΦO x from
      o_ΦF_le x x.1 x.1 le_rfl le_rfl
  exact h
theorem o_length_bigClassesKL (n : ℕ) (H : List (List ℕ × ℕ)) (k : ℕ) :
    (bigClassesKL n H k).length ≤ n := by
  unfold bigClassesKL
  refine (List.filter_sublist).length_le.trans ?_
  rw [classesKL_alt, List.length_map]
  exact (List.filter_sublist).length_le.trans (by simp)
end Certs
theorem o_gA : PL (fun q : FO × List ℕ => ΦO q.1) (fun q => true :: encSetL q.1.1 q.2)
    (encPair encFO (encList tNat)) tBits :=
  PL.ls₂ o_ls_bcons (PL.const true) (o_encSetL_w (pull pl1 o_hn) pl2 fun q => o_n_bound q.1)
theorem o_gB : PL (fun q : FO × List ℕ => ΦO q.1)
    (fun q => true :: (encSetL q.1.1 q.2 ++ HypRecov.encNat 1)) (encPair encFO (encList tNat)) tBits :=
  PL.ls₂ o_ls_bcons (PL.const true) (PL.ls₂ o_ls_bapp
    (o_encSetL_w (pull pl1 o_hn) pl2 fun q => o_n_bound q.1) (PL.const _))
theorem o_gC : PL (fun q : FO × List ℕ => ΦO q.1)
    (fun q => true :: (encSetL q.1.1 q.2 ++ HypRecov.encNat q.1.2.1))
    (encPair encFO (encList tNat)) tBits :=
  PL.ls₂ o_ls_bcons (PL.const true) (PL.ls₂ o_ls_bapp
    (o_encSetL_w (pull pl1 o_hn) pl2 fun q => o_n_bound q.1) (PL.ls o_ls_encNat (pull pl1 o_hk)))
theorem o_encNat_one : (HypRecov.encNat 1).length = 3 := by
  rw [o_length_encNat]; decide
theorem o_finalOutL_pl : PL ΦO (fun x : FO => finalOutL x.1 x.2.1 x.2.2.1 x.2.2.2) encFO tBits := by
  obtain ⟨c, hc⟩ := o_Ls.length_le
  obtain ⟨c', hc'⟩ := o_Cls.length_le
  have hA := o_flatMapW (g := fun (x : FO) e => true :: encSetL x.1 e) o_Ls o_gA
    ⟨2 * c, fun x => by
      have h1 := o_length_flatMap_le (encList tNat) (fun e => true :: encSetL x.1 e) 1 1
        ((x.2.2.1.filter (crispBL x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2))).insertionSort (· ≤ ·))
        fun e _ => by rw [List.length_cons]; have := o_length_encSetL x.1 e; omega
      have h2 := Turing.MultiTapeTM.length_le_length_encList (encList tNat)
        ((x.2.2.1.filter (crispBL x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2))).insertionSort (· ≤ ·))
      have h3 := hc x
      dsimp only at h3 ⊢
      nlinarith⟩
  have hB := o_flatMapW (g := fun (x : FO) e => true :: (encSetL x.1 e ++ HypRecov.encNat 1)) o_Ls o_gB
    ⟨5 * c, fun x => by
      have h1 := o_length_flatMap_le (encList tNat)
        (fun e => true :: (encSetL x.1 e ++ HypRecov.encNat 1)) 1 4
        ((x.2.2.1.filter (crispBL x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2))).insertionSort (· ≤ ·))
        fun e _ => by
          rw [List.length_cons, List.length_append, o_encNat_one]
          have := o_length_encSetL x.1 e; omega
      have h2 := Turing.MultiTapeTM.length_le_length_encList (encList tNat)
        ((x.2.2.1.filter (crispBL x.1 x.2.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2))).insertionSort (· ≤ ·))
      have h3 := hc x
      dsimp only at h3 ⊢
      nlinarith⟩
  have hC := o_flatMapW (g := fun (x : FO) C => true :: (encSetL x.1 C ++ HypRecov.encNat x.2.1))
    o_Cls o_gC
    ⟨c' + 1, fun x => by
      have h1 := o_length_flatMap_le (encList tNat)
        (fun C => true :: (encSetL x.1 C ++ HypRecov.encNat x.2.1)) 1 (2 * x.2.1.bits.length + 2)
        (bigClassesKL x.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.1)
        fun C _ => by
          rw [List.length_cons, List.length_append, o_length_encNat]
          have := o_length_encSetL x.1 C; omega
      have h2 := o_length_bigClassesKL x.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.1
      have h3 := hc' x
      have hS := o_SOut_ge x
      have hkL : x.2.1.bits.length ≤ (8 * SOut x).bits.length := o_bits_le x (by omega)
      have h4 : (bigClassesKL x.1 (hatHL x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.1).length *
          (2 * x.2.1.bits.length + 2) ≤ ΦO x := by
        calc _ ≤ (4 * SOut x) * (2 * ((8 * SOut x).bits.length + 1)) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = ΦO x := by unfold ΦO; ring
      beta_reduce at h3 ⊢
      nlinarith⟩
  have h := PL.ls₂ o_ls_bapp (PL.ls₂ o_ls_bapp hA (PL.const [false]))
    (PL.ls₂ o_ls_bapp (PL.ls₂ o_ls_bapp hB hC) (PL.const [false]))
  exact h.congr fun _ => rfl
theorem finalOut_cs : CS ΦO (fun x : ℕ × ℕ × List (List ℕ) × List ℕ =>
    FIN.finalOut x.1 x.2.1 x.2.2.1 x.2.2.2) encFO tBits :=
  o_CS_of_PL <| o_finalOutL_pl.congr fun x => (finalOut_eq x.1 x.2.1 x.2.2.1 x.2.2.2).symm
theorem o_bits8 (S : ℕ) : (8 * S).bits.length ≤ Nat.size S + 3 := by
  have e : (8 * S).bits.length = Nat.size (8 * S) := by rw [Nat.size_eq_bits_len]
  rw [e, Nat.size_le]
  have h1 := Nat.lt_size_self S
  have h2 : 2 ^ (Nat.size S + 3) = 8 * 2 ^ Nat.size S := by ring
  omega
theorem ΦO_le (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) :
    ΦO (n, k, D, labels) ≤ 32 * (n + k + 1 + (D.map (fun e => e.length + 1)).sum) *
      (Nat.size (n + k + 1 + (D.map (fun e => e.length + 1)).sum) + 1) ^ 1 := by
  have h := o_bits8 (n + k + 1 + (D.map (fun e => e.length + 1)).sum)
  unfold ΦO SOut
  dsimp only
  rw [pow_one]
  calc 8 * (n + k + 1 + (D.map (fun e => e.length + 1)).sum) *
        ((8 * (n + k + 1 + (D.map (fun e => e.length + 1)).sum)).bits.length + 1)
      ≤ 8 * (n + k + 1 + (D.map (fun e => e.length + 1)).sum) *
        (4 * (Nat.size (n + k + 1 + (D.map (fun e => e.length + 1)).sum) + 1)) :=
        Nat.mul_le_mul le_rfl (by omega)
    _ = _ := by ring
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.MEAS
theorem LS.divStep : LS (fun s : (ℕ × (ℕ × ℕ)) × Bool =>
      (s.1.1, BinaryDiv.divModStep s.1.1 s.1.2 s.2))
    (encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := by
  let E := encPair (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) encBool
  have hb : LS (fun s : (ℕ × (ℕ × ℕ)) × Bool => s.1.1) E Turing.MultiTapeTM.encNat := LS.fst.comp LS.fst
  have hq : LS (fun s : (ℕ × (ℕ × ℕ)) × Bool => s.1.2.1) E Turing.MultiTapeTM.encNat :=
    LS.fst.comp (LS.snd.comp LS.fst)
  have hr : LS (fun s : (ℕ × (ℕ × ℕ)) × Bool => s.1.2.2) E Turing.MultiTapeTM.encNat :=
    LS.snd.comp (LS.snd.comp LS.fst)
  have hr' : LS (fun s : (ℕ × (ℕ × ℕ)) × Bool => 2 * s.1.2.2 + if s.2 then 1 else 0) E Turing.MultiTapeTM.encNat :=
    LS.add' (LS.mul' (LS.const 2) hr) (LS.ite LS.snd (LS.const 1) (LS.const 0))
  have h := hb.prod (LS.ite (LS.eq' hb (LS.const 0)) ((LS.const 0).prod hr')
    (LS.ite (LS.le' hb hr') ((LS.add' (LS.mul' (LS.const 2) hq) (LS.const 1)).prod (LS.sub' hr' hb))
      ((LS.mul' (LS.const 2) hq).prod hr')))
  refine h.congr fun s => ?_
  simp only [BinaryDiv.divModStep, decide_eq_true_eq]
theorem LS.natDiv : LS (fun p : ℕ × ℕ => p.1 / p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (list := fun p : ℕ × ℕ => p.1.bits.reverse) (init := fun p : ℕ × ℕ => (p.2, (0, 0)))
    (step := fun s b => (s.1, BinaryDiv.divModStep s.1 s.2 b))
    (LS.bitsReverse.comp (LS.bits.comp LS.fst)) (LS.snd.prod (LS.const (0, 0))) LS.divStep
    ⟨4, fun p i _ => by
      rw [foldl_pairStep BinaryDiv.divModStep]
      have h1 := BinaryDiv.length_encPair_foldl_divModStep_le p.2 (p.1.bits.reverse.take i)
      have h2 : (p.1.bits.reverse.take i).length ≤ p.1.bits.length := by simp
      simp only [length_encPair, encNat_apply] at h1 ⊢
      omega⟩
  refine (LS.fst.comp (LS.snd.comp h)).congr fun p => ?_
  rw [foldl_pairStep BinaryDiv.divModStep]
  show (p.1.bits.reverse.foldl (BinaryDiv.divModStep p.2) (0, 0)).1 = _
  rw [BinaryDiv.divMod_eq]
theorem LS.div' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ} (hf : LS f encIn Turing.MultiTapeTM.encNat)
    (hg : LS g encIn Turing.MultiTapeTM.encNat) : LS (fun x => f x / g x) encIn Turing.MultiTapeTM.encNat := LS.natDiv.comp (hf.prod hg)
def Φq (r q : ℕ) : ℕ := (q + 1) * (q.bits.length + r.bits.length + 2)
theorem length_bits_pow_le (m i : ℕ) : (m ^ i).bits.length ≤ i * m.bits.length + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    have := FLOW.length_bits_mul_le (m ^ i) m
    nlinarith
theorem bits_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length :=
  FLOW.length_bits_le_of_le' h
theorem choose_bits_le (m i : ℕ) : (m.choose i).bits.length ≤ i * m.bits.length + 1 :=
  (bits_mono (Nat.choose_le_pow m i)).trans (length_bits_pow_le m i)
theorem chooseStep_ls : LS (fun y : (ℕ × ℕ) × ℕ => chooseStep y.1.1 y.1.2 y.2)
    (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  (LS.div' (LS.mul' (LS.snd.comp LS.fst) (LS.sub' (LS.fst.comp LS.fst) LS.snd))
    (LS.add' LS.snd (LS.const 1))).congr fun _ => rfl
theorem foldl_chooseStep (m i : ℕ) : ((List.range i).foldl (chooseStep m) 1) = m.choose i := by
  rw [← chooseF_eq]; rfl
theorem chooseF_pl : PL (fun x : ℕ × ℕ => Φq x.1 x.2) (fun x => chooseF x.1 x.2)
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hr := FLOW.CS.range (Φ := fun x : ℕ × ℕ => Φq x.1 x.2) (encIn := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (m := fun x => x.2) (PL.snd' PL.id) ⟨1, fun x => by
      dsimp only [Φq]; nlinarith⟩
  have h := PL.foldlWith (encP := Turing.MultiTapeTM.encNat) (encA := Turing.MultiTapeTM.encNat) (encL := encList Turing.MultiTapeTM.encNat) (encB := Turing.MultiTapeTM.encNat)
    (szs := fun _ => 0) (par := fun x : ℕ × ℕ => x.1) (list := fun x => List.range x.2)
    (init := fun _ => 1) (step := chooseStep) (PL.fst' PL.id) hr (PL.const 1)
    (PL.of_LS chooseStep_ls)
    ⟨1, fun x i hi => by
      have e : (List.range x.2).take i = List.range i := by
        rw [List.take_range, Nat.min_eq_left (by simpa using hi)]
      rw [e, foldl_chooseStep, encNat_apply]
      have h1 := choose_bits_le x.1 i
      have h2 : i ≤ x.2 := by simpa using hi
      have h3 : i * x.1.bits.length ≤ (x.2 + 1) * (x.2.bits.length + x.1.bits.length + 2) := by
        nlinarith
      dsimp only [Φq]
      omega⟩
    ⟨0, fun _ _ _ => Nat.zero_le _⟩
  exact h.congr fun x => rfl
theorem v2Step_ls : LS v2Step (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) := by
  have hc : LS (fun s : ℕ × ℕ => decide (s.1 ≠ 0 ∧ s.1 % 2 = 0)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool :=
    (FLOW.LS.and' (FLOW.LS.not' (LS.eq' LS.fst (LS.const 0))) (LS.eq' (LS.mod' LS.fst (LS.const 2))
      (LS.const 0))).congr fun s => by simp [Bool.and_eq_true, decide_eq_true_eq]
  refine (LS.ite hc ((LS.div' LS.fst (LS.const 2)).prod (LS.add' LS.snd (LS.const 1))) LS.id).congr
    fun s => ?_
  unfold v2Step
  by_cases h : s.1 ≠ 0 ∧ s.1 % 2 = 0
  · simp [h]
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
theorem v2Step_fst_le (s : ℕ × ℕ) : (v2Step s).1 ≤ s.1 := by
  unfold v2Step; split_ifs <;> simp; omega
theorem v2Step_snd_le (s : ℕ × ℕ) : (v2Step s).2 ≤ s.2 + 1 := by
  unfold v2Step; split_ifs <;> simp
theorem v2F_ls : LS v2F Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) := by
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (list := fun m : ℕ => m.bits) (init := fun m => (m, 0)) (step := fun s _ => v2Step s)
    LS.bits (LS.id.prod (LS.const 0)) (v2Step_ls.comp LS.fst)
    ⟨4, fun m i _ => by
      rw [foldl_const_iterate]
      have hlen : (m.bits.take i).length ≤ i := List.length_take_le _ _
      have key : ∀ j, (v2Step^[j] (m, 0)).1 ≤ m ∧ (v2Step^[j] (m, 0)).2 ≤ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨(v2Step_fst_le _).trans ih.1, (v2Step_snd_le _).trans (by omega)⟩
      obtain ⟨k1, k2⟩ := key (m.bits.take i).length
      have e1 := bits_mono k1
      have e2 := bits_mono (k2.trans hlen)
      have e3 := FLOW.length_bits_le_self i
      have e4 : (m.bits.take i).length ≤ m.bits.length := by simp
      simp only [length_encPair, encNat_apply]
      omega⟩
  exact h.congr fun m => rfl
theorem aSN_pl : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => aSN x.1 x.2.1 x.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat := by
  have hc : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => chooseF (x.1 - x.2.2) (x.2.1 - x.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    chooseF_pl.comp_le (PL.ls₂ LS.natSub (PL.snd' (PL.snd' PL.id)) (PL.fst' PL.id) |>.prod
      (PL.ls₂ LS.natSub (PL.snd' (PL.snd' PL.id)) (PL.fst' (PL.snd' PL.id)))) fun x => by
        dsimp only [Φq]
        have := bits_mono (Nat.sub_le x.1 x.2.2)
        have := bits_mono (Nat.sub_le x.2.1 x.2.2)
        have : x.2.1 - x.2.2 + 1 ≤ x.2.1 + 1 := by omega
        nlinarith
  exact (PL.ls (LS.snd.comp v2F_ls) hc).congr fun x => rfl
theorem uSN_pl : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => uSN x.1 x.2.1 x.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat := by
  have hc : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => chooseF (x.1 - x.2.2) (x.2.1 - x.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    chooseF_pl.comp_le (PL.ls₂ LS.natSub (PL.snd' (PL.snd' PL.id)) (PL.fst' PL.id) |>.prod
      (PL.ls₂ LS.natSub (PL.snd' (PL.snd' PL.id)) (PL.fst' (PL.snd' PL.id)))) fun x => by
        dsimp only [Φq]
        have := bits_mono (Nat.sub_le x.1 x.2.2)
        have := bits_mono (Nat.sub_le x.2.1 x.2.2)
        have : x.2.1 - x.2.2 + 1 ≤ x.2.1 + 1 := by omega
        nlinarith
  exact (PL.ls (LS.fst.comp v2F_ls) hc).congr fun x => rfl
theorem log_le_bits (r : ℕ) : Nat.log 2 r ≤ r.bits.length := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have : Nat.log 2 r < r.bits.length := by
      rw [Nat.size_eq_bits_len]
      exact Nat.lt_size.2 (Nat.pow_log_le_self 2 hr.ne')
    omega
theorem aS_le_bits (r q s : ℕ) : aS r q s ≤ r.bits.length := (aS_le_log r q s).trans (log_le_bits r)
theorem liftA_bits_le (r q : ℕ) : liftA r q ≤ r.bits.length :=
  (liftA_le_log' r q).trans (log_le_bits r)
theorem foldl_liftAN_take (r q i : ℕ) :
    ((List.range (q + 1)).take i).foldl (fun m s => max m (aSN r q s)) 0 ≤ r.bits.length := by
  apply foldl_inv (fun m => m ≤ r.bits.length)
  · exact Nat.zero_le _
  · intro m s _ hm
    rw [aSN_eq]
    exact max_le hm (aS_le_bits r q s)
theorem liftAN_pl : PL (fun x : ℕ × ℕ => Φq x.1 x.2) (fun x => liftAN x.1 x.2)
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have hr := FLOW.CS.range (Φ := fun x : ℕ × ℕ => Φq x.1 x.2) (encIn := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    (m := fun x => x.2 + 1) (PL.ls₂ LS.natAdd (PL.snd' PL.id) (PL.const 1)) ⟨4, fun x => by
      dsimp only [Φq]
      have := FLOW.length_bits_add_le' x.2 1
      have := FLOW.length_bits_le_self 1
      nlinarith⟩
  have hstep : PL (fun y : ((ℕ × ℕ) × ℕ) × ℕ => Φq y.1.1.1 y.1.1.2)
      (fun y => max y.1.2 (aSN y.1.1.1 y.1.1.2 y.2))
      (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
    have ha : PL (fun y : ((ℕ × ℕ) × ℕ) × ℕ => Φq y.1.1.1 y.1.1.2) (fun y => aSN y.1.1.1 y.1.1.2 y.2)
        (encPair (encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
      aSN_pl.comp_le (g := fun y : ((ℕ × ℕ) × ℕ) × ℕ => (y.1.1.1, y.1.1.2, y.2))
        ((PL.fst' (PL.fst' (PL.fst' PL.id))).prod
        ((PL.snd' (PL.fst' (PL.fst' PL.id))).prod (PL.snd' PL.id))) fun y => Nat.le_refl _
    exact (PL.ite (PL.ls₂ LS.natLe ha (PL.snd' (PL.fst' PL.id))) (PL.snd' (PL.fst' PL.id)) ha).congr
      fun y => by
        dsimp only
        split_ifs with h
        · simp only [decide_eq_true_eq] at h; exact (max_eq_left h).symm
        · simp only [decide_eq_true_eq, not_le] at h; exact (max_eq_right h.le).symm
  have h := PL.foldlWith (encP := encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) (encA := Turing.MultiTapeTM.encNat) (encL := encList Turing.MultiTapeTM.encNat)
    (encB := Turing.MultiTapeTM.encNat) (par := fun x : ℕ × ℕ => x) (list := fun x => List.range (x.2 + 1))
    (init := fun _ : ℕ × ℕ => 0) (step := fun (x : ℕ × ℕ) (m s : ℕ) => max m (aSN x.1 x.2 s))
    PL.id hr (PL.const 0) hstep
    ⟨1, fun x i _ => by
      have := bits_mono (foldl_liftAN_take x.1 x.2 i)
      have := FLOW.length_bits_le_self x.1.bits.length
      simp only [encNat_apply, Φq] at *
      nlinarith⟩
    ⟨1, fun x _ _ => by dsimp only; omega⟩
  exact h.congr fun x => rfl
theorem pow2_pl : PL (fun a : ℕ => a) (fun a => 2 ^ a) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  PL.ls (HypRecov.IMPL.LS.powU 2) PL.natToUnary
theorem invN_pl : PL (fun x : ℕ × ℕ => x.1) (fun x => invN x.1 x.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
    Turing.MultiTapeTM.encNat := by
  have hp : PL (fun x : ℕ × ℕ => x.1) (fun x => 2 ^ x.1) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    pow2_pl.comp_le (PL.fst' PL.id) fun _ => le_rfl
  have hp1 : PL (fun x : ℕ × ℕ => x.1) (fun x => 2 ^ (x.1 + 1)) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    (PL.ls₂ LS.natMul hp (PL.const 2)).congr fun x => by rw [pow_succ]
  refine (PL.ite (PL.ls₂ LS.natEq (PL.snd' PL.id) (PL.const 0)) (PL.const 0)
    (PL.ls ls_powMod ((PL.snd' PL.id).prod ((PL.ls₂ LS.natSub (PL.const 1) hp).prod hp1)))).congr
    fun x => by
      unfold invN
      by_cases h : x.2 = 0 <;> simp [h]
theorem liftAN_bits (r q : ℕ) : liftAN r q + 1 ≤ Φq r q := by
  have := liftA_bits_le r q
  rw [← liftAN_eq] at this
  simp only [Φq]; nlinarith
theorem wN_pl : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => wN x.1 x.2.1 x.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat := by
  have hA : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => liftAN x.1 x.2.1)
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    liftAN_pl.comp_le (g := fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      ((PL.fst' PL.id).prod (PL.fst' (PL.snd' PL.id))) fun _ => Nat.le_refl _
  have hM : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1) (fun x => 2 ^ (liftAN x.1 x.2.1 + 1))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    pow2_pl.comp_le (g := fun x : ℕ × ℕ × ℕ => liftAN x.1 x.2.1 + 1)
      (PL.ls₂ LS.natAdd hA (PL.const 1)) fun x => liftAN_bits x.1 x.2.1
  have hd : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1)
      (fun x => 2 ^ (liftAN x.1 x.2.1 - aSN x.1 x.2.1 x.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    pow2_pl.comp_le (g := fun x : ℕ × ℕ × ℕ => liftAN x.1 x.2.1 - aSN x.1 x.2.1 x.2.2)
      (PL.ls₂ LS.natSub aSN_pl hA) fun x => by
      have := liftAN_bits x.1 x.2.1; (try dsimp only); omega
  have hinv : PL (fun x : ℕ × ℕ × ℕ => Φq x.1 x.2.1)
      (fun x => invN (liftAN x.1 x.2.1) (uSN x.1 x.2.1 x.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat :=
    invN_pl.comp_le (g := fun x : ℕ × ℕ × ℕ => (liftAN x.1 x.2.1, uSN x.1 x.2.1 x.2.2))
      (hA.prod uSN_pl) fun x => by
      have := liftAN_bits x.1 x.2.1; (try dsimp only); omega
  exact (PL.ls₂ (LS.mod' LS.fst LS.snd) (PL.ls₂ LS.natMul hd hinv) hM).congr fun x => rfl
theorem liftMod_pl : PL (fun x : ℕ × ℕ => Φq x.1 x.2) (fun x => 2 ^ (liftAN x.1 x.2 + 1))
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  pow2_pl.comp_le (g := fun x : ℕ × ℕ => liftAN x.1 x.2 + 1)
    (PL.ls₂ LS.natAdd liftAN_pl (PL.const 1)) fun x => liftAN_bits x.1 x.2
theorem wN_bits_le (r q s : ℕ) : (wN r q s).bits.length ≤ r.bits.length + 2 := by
  have h1 := wN_lt r q s
  rw [liftAN_eq] at h1
  have h2 := liftA_bits_le r q
  have := bits_mono h1.le
  have h3 : (2 ^ (liftA r q + 1)).bits.length = liftA r q + 2 := by
    rw [Nat.size_eq_bits_len, Nat.size_pow]
  omega
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.MEAS
section Subs
variable {α : Type} {enc : α ↪ List Bool}
def subsStep (acc : List (List α)) (a : α) : List (List α) := acc ++ acc.map (List.cons a)
theorem sublists'_foldl (l : List α) : l.reverse.foldl subsStep [[]] = l.sublists' := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, subsStep, List.sublists'_cons]
theorem length_enc_sublists' (l : List α) :
    (encList (encList enc) l.sublists').length ≤ 2 ^ l.length * (2 * (encList enc l).length + 1) := by
  have h := length_encList_le (encList enc) (l.sublists') (b := (encList enc l).length)
    fun C hC => length_encList_sublist enc (List.mem_sublists'.1 hC)
  rwa [List.length_sublists'] at h
theorem subsStep_pl : PL (fun p : List (List α) × α => (p.1.length + 1) * ((enc p.2).length + 1))
    (fun p => subsStep p.1 p.2) (encPair (encList (encList enc)) enc) (encList (encList enc)) := by
  have hm : PL (fun p : List (List α) × α => (p.1.length + 1) * ((enc p.2).length + 1))
      (fun p => p.1.map fun C => (fun z : α × List α => z.1 :: z.2) (p.2, C))
      (encPair (encList (encList enc)) enc) (encList (encList enc)) := by
    refine PL.mapWith (szf := fun _ => 0) (PL.of_LS FLOW.LS.cons) (PL.snd' PL.id) (PL.fst' PL.id)
      ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨5, fun p => ?_⟩
    have e : ∀ l : List (List α), (encList (encList enc) (l.map (List.cons p.2))).length =
        (encList (encList enc) l).length + l.length * (4 * (enc p.2).length + 2) := by
      intro l
      induction l with
      | nil => simp
      | cons C l ih =>
        simp only [List.map_cons, encList_cons, List.length_append, length_frame,
          List.length_cons] at ih ⊢
        rw [ih]; ring
    show (encList (encList enc) (p.1.map (List.cons p.2))).length ≤ _
    rw [e]
    dsimp only
    rw [length_encPair]
    have := length_le_length_encList (encList enc) p.1
    nlinarith
  exact (PL.ls₂ LS.append (PL.fst' PL.id) hm).congr fun p => rfl
theorem subs_pl : PL (fun l : List α => 2 ^ l.length * ((encList enc l).length + 1))
    (fun l => l.sublists') (encList enc) (encList (encList enc)) := by
  have hstate : ∀ (l : List α) (i : ℕ), (l.reverse.take i).foldl subsStep [[]] =
      ((l.reverse.take i).reverse).sublists' := fun l i => by
    rw [← sublists'_foldl, List.reverse_reverse]
  have hsub : ∀ (l : List α) (i : ℕ), ((l.reverse.take i).reverse).Sublist l := fun l i => by
    have := ((List.take_sublist i l.reverse).reverse)
    rwa [List.reverse_reverse] at this
  have h := PL.foldl (encA := enc) (encL := encList enc) (encB := encList (encList enc))
    (sz := fun l : List α => 2 ^ l.length * ((encList enc l).length + 1))
    (szs := fun p : List (List α) × α => (p.1.length + 1) * ((enc p.2).length + 1))
    (list := fun l => l.reverse) (init := fun _ => [[]]) (step := subsStep)
    (PL.ls LS.reverse PL.id) (PL.const [[]]) subsStep_pl
    ⟨2, fun l i _ => by
      rw [hstate]
      have h1 := length_enc_sublists' (enc := enc) ((l.reverse.take i).reverse)
      have h2 := length_encList_sublist enc (hsub l i)
      have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hsub l i).length_le
      have h4 : 2 ^ ((l.reverse.take i).reverse).length * (2 * (encList enc
          ((l.reverse.take i).reverse)).length + 1) ≤ 2 ^ l.length * (2 * (encList enc l).length + 1) :=
        Nat.mul_le_mul h3 (by omega)
      nlinarith⟩
    ⟨2, fun l i hi => by
      rw [hstate, List.length_sublists']
      have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hsub l i).length_le
      have h5 : (enc (l.reverse[i])).length ≤ (encList enc l).length := by
        have := length_le_encList_of_mem enc (List.getElem_mem hi)
        have h6 : (encList enc l.reverse).length = (encList enc l).length :=
          length_encList_reverse l
        omega
      have h7 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
      dsimp only
      nlinarith⟩
  exact h.congr fun l => sublists'_foldl l
end Subs
abbrev encNL : List ℕ ↪ List Bool := encList Turing.MultiTapeTM.encNat
theorem LS.xorB : LS (fun p : Bool × Bool => xor p.1 p.2) (encPair encBool encBool) encBool :=
  LS.of_finite _
section Lift
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem xorL_pl {B : Y → List ℕ} {bit : Y → List ℕ → Bool} (hB : PL sz B encY encNL)
    (hbit : PL (fun z : Y × List ℕ => sz z.1) (fun z => bit z.1 z.2) (encPair encY encNL) encBool)
    (hsz : ∀ y, 2 ^ (B y).length * ((encNL (B y)).length + 1) ≤ sz y) :
    PL sz (fun y => xorL (bit y) (B y)) encY encBool := by
  have hl : PL sz (fun y => (B y).sublists') encY (encList encNL) := subs_pl.comp_le hB hsz
  have h := PL.foldW (encS := encBool) (step := fun y b C => xor b (bit y C))
    (init := fun _ => false) hl (PL.const false) (PL.ls₂ LS.xorB (PL.snd' pl1) (lift_t hbit))
    ⟨1, fun y i _ => by
      cases ((B y).sublists'.take i).foldl (fun b C => xor b (bit y C)) false <;> simp⟩
  exact h.congr fun y => rfl
def szT (sz : Y → ℕ) (z : Y × List ℕ) : ℕ := sz z.1 + 2 ^ z.2.length * ((encNL z.2).length + 1)
theorem liftTerm_pl {r q : Y → ℕ} {bit : Y → List ℕ → Bool} (hr : PL sz r encY Turing.MultiTapeTM.encNat)
    (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hbit : PL (fun z : Y × List ℕ => sz z.1) (fun z => bit z.1 z.2) (encPair encY encNL) encBool)
    (hpar : ∀ y, Φq (r y) (q y) ≤ sz y) :
    PL (szT sz) (fun z : Y × List ℕ => liftTerm (r z.1) (q z.1) (bit z.1) z.2)
      (encPair encY encNL) Turing.MultiTapeTM.encNat := by
  have hle : ∀ z : Y × List ℕ, sz z.1 ≤ szT sz z := fun z => Nat.le_add_right _ _
  have hr' : PL (szT sz) (fun z : Y × List ℕ => r z.1) (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    hr.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle
  have hq' : PL (szT sz) (fun z : Y × List ℕ => q z.1) (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    hq.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle
  have hbit' : PL (fun w : (Y × List ℕ) × List ℕ => szT sz w.1) (fun w => bit w.1.1 w.2)
      (encPair (encPair encY encNL) encNL) encBool :=
    hbit.comp_le (g := fun w : (Y × List ℕ) × List ℕ => (w.1.1, w.2)) ((PL.fst' pl1).prod pl2)
      fun w => hle w.1
  have hx : PL (szT sz) (fun z : Y × List ℕ => xorL (bit z.1) z.2) (encPair encY encNL) encBool :=
    xorL_pl (B := fun z : Y × List ℕ => z.2) (bit := fun z C => bit z.1 C) pl2 hbit'
      fun z => Nat.le_add_left _ _
  have hw : PL (szT sz) (fun z : Y × List ℕ => wN (r z.1) (q z.1) z.2.length)
      (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    wN_pl.comp_le (g := fun z : Y × List ℕ => (r z.1, q z.1, z.2.length))
      (hr'.prod (hq'.prod (PL.length' pl2))) fun z => (hpar z.1).trans (hle z)
  exact (PL.natMul' hw (PL.ite hx (PL.const 1) (PL.const 0))).congr fun z => rfl
def ΦL (r q : ℕ) (A : List ℕ) : ℕ :=
  Φq r q + 2 ^ A.length * ((encNL A).length + r.bits.length + 3)
theorem liftValN_pl {r q : Y → ℕ} {A : Y → List ℕ} {bit : Y → List ℕ → Bool}
    (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat) (hA : PL sz A encY encNL)
    (hbit : PL (fun z : Y × List ℕ => sz z.1) (fun z => bit z.1 z.2) (encPair encY encNL) encBool)
    (hsz : ∀ y, ΦL (r y) (q y) (A y) ≤ sz y) :
    PL sz (fun y => liftValN (r y) (q y) (bit y) (A y)) encY Turing.MultiTapeTM.encNat := by
  have hpar : ∀ y, Φq (r y) (q y) ≤ sz y := fun y => (Nat.le_add_right _ _).trans (hsz y)
  have h2A : ∀ y, 2 ^ (A y).length * ((encNL (A y)).length + 1) ≤ sz y := fun y => by
    have := hsz y; unfold ΦL at this; nlinarith
  have hl : PL sz (fun y => (A y).sublists') encY (encList encNL) := subs_pl.comp_le hA h2A
  have hT := liftTerm_pl hr hq hbit hpar
  have hmap := PL.mapWith (szf := szT sz) (par := fun y => y)
    (f := fun z : Y × List ℕ => liftTerm (r z.1) (q z.1) (bit z.1) z.2) hT PL.id hl
    ⟨2, fun y B hB => by
      have hs := List.mem_sublists'.1 hB
      have e1 : (encNL B).length ≤ (encNL (A y)).length := length_encList_sublist Turing.MultiTapeTM.encNat hs
      have e2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hs.length_le
      have e3 : 2 ^ B.length * ((encNL B).length + 1) ≤
          2 ^ (A y).length * ((encNL (A y)).length + 1) := Nat.mul_le_mul e2 (by omega)
      have := h2A y
      simp only [szT]
      omega⟩
    ⟨2, fun y => by
      have h1 := length_encList_le Turing.MultiTapeTM.encNat (((A y).sublists').map fun B =>
        liftTerm (r y) (q y) (bit y) B) (b := (r y).bits.length + 2) fun t ht => by
          obtain ⟨B, -, rfl⟩ := List.mem_map.1 ht
          rw [encNat_apply]
          refine (bits_mono ?_).trans (wN_bits_le (r y) (q y) B.length)
          unfold liftTerm; split_ifs <;> simp
      rw [List.length_map, List.length_sublists'] at h1
      have := hsz y
      unfold ΦL at this
      dsimp only
      nlinarith⟩
  have hsum := PL.ls FLOW.LS.sumNat hmap
  have hM : PL sz (fun y => 2 ^ (liftAN (r y) (q y) + 1)) encY Turing.MultiTapeTM.encNat :=
    liftMod_pl.comp_le (g := fun y => (r y, q y)) (hr.prod hq) hpar
  exact (PL.ls₂ (LS.mod' LS.fst LS.snd) hsum hM).congr fun y => rfl
def liftValG (r q : ℕ) (bit : List ℕ → Bool) (A : List ℕ) : ℕ :=
  if A.length ≤ q then liftValN r q bit A else 0
def ΦG (r q : ℕ) (A : List ℕ) : ℕ :=
  Φq r q + 2 ^ min A.length q * ((encNL A).length + r.bits.length + 3)
theorem liftValG_pl {r q : Y → ℕ} {A : Y → List ℕ} {bit : Y → List ℕ → Bool}
    (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat) (hA : PL sz A encY encNL)
    (hbit : PL (fun z : Y × List ℕ => sz z.1) (fun z => bit z.1 z.2) (encPair encY encNL) encBool)
    (hsz : ∀ y, ΦG (r y) (q y) (A y) ≤ sz y) :
    PL sz (fun y => liftValG (r y) (q y) (bit y) (A y)) encY Turing.MultiTapeTM.encNat := by
  have hc : PL sz (fun y => decide ((A y).length ≤ q y)) encY encBool :=
    PL.natLe' (PL.length' hA) hq
  have hA' : PL sz (fun y => if decide ((A y).length ≤ q y) then A y else []) encY encNL :=
    PL.ite hc hA (PL.const [])
  have h := liftValN_pl (bit := bit) hr hq hA' hbit fun y => by
    refine le_trans ?_ (hsz y)
    unfold ΦL ΦG
    by_cases h : (A y).length ≤ q y
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, List.length_nil, pow_zero, one_mul]
      have : 1 ≤ 2 ^ min (A y).length (q y) := Nat.one_le_two_pow
      have : (encNL []).length = 0 := rfl
      nlinarith
  refine (PL.ite hc h (PL.const 0)).congr fun y => ?_
  unfold liftValG
  by_cases hh : (A y).length ≤ q y <;> simp [hh]
theorem ΦG_le (r q : ℕ) (A : List ℕ) :
    ΦG r q A ≤ (q + 1) * (q + r + 2) + 2 ^ q * ((encNL A).length + r + 3) := by
  unfold ΦG Φq
  have h1 := FLOW.length_bits_le_self q
  have h2 := FLOW.length_bits_le_self r
  have h3 : 2 ^ min A.length q ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have h4 : (q + 1) * (q.bits.length + r.bits.length + 2) ≤ (q + 1) * (q + r + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 ^ min A.length q * ((encNL A).length + r.bits.length + 3) ≤
      2 ^ q * ((encNL A).length + r + 3) := Nat.mul_le_mul h3 (by omega)
  omega
end Lift
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.MEAS
theorem pm_bits_le (p : ℕ) : (pm p).bits.length ≤ p.bits.length + 1 := by
  unfold pm
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · rw [show max p 1 = p by omega]; omega
theorem bits_lt_pm {p x : ℕ} (h : x < pm p) : x.bits.length ≤ p.bits.length + 1 :=
  (bits_mono h.le).trans (pm_bits_le p)
theorem sgnN_lt (p k x : ℕ) : sgnN p k x < pm p := by
  unfold sgnN; split_ifs <;> exact Nat.mod_lt _ (pm_pos p)
theorem cinvN_lt (p r q s : ℕ) : cinvN p r q s < pm p := by
  show (if _ % pm p = 0 then 0 else powMod _ (p - 2) p) < pm p
  split_ifs
  · exact pm_pos p
  · exact powMod_lt _ _ _
theorem mobN_lt {α : Type} (p : ℕ) (fv : List α → ℕ) (B : List α) : mobN p fv B < pm p :=
  Nat.mod_lt _ (pm_pos p)
theorem Φq_sub (r q s : ℕ) : Φq (r - s) (q - s) ≤ Φq r q := by
  unfold Φq
  have := bits_mono (Nat.sub_le r s)
  have := bits_mono (Nat.sub_le q s)
  exact Nat.mul_le_mul (by omega) (by omega)
theorem cinvN_pl : PL (fun x : ℕ × ℕ × ℕ × ℕ => Φq x.2.1 x.2.2.1)
    (fun x => cinvN x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat := by
  have hc : PL (fun x : ℕ × ℕ × ℕ × ℕ => Φq x.2.1 x.2.2.1)
      (fun x => chooseF (x.2.1 - x.2.2.2) (x.2.2.1 - x.2.2.2))
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) Turing.MultiTapeTM.encNat :=
    chooseF_pl.comp_le (g := fun x : ℕ × ℕ × ℕ × ℕ => (x.2.1 - x.2.2.2, x.2.2.1 - x.2.2.2))
      ((PL.ls₂ LS.natSub (PL.snd' (PL.snd' (PL.snd' PL.id))) (PL.fst' (PL.snd' PL.id))).prod
        (PL.ls₂ LS.natSub (PL.snd' (PL.snd' (PL.snd' PL.id))) (PL.fst' (PL.snd' (PL.snd' PL.id)))))
      fun x => Φq_sub _ _ _
  exact (PL.ls ls_zInv ((PL.fst' PL.id).prod hc)).congr fun x => rfl
section Odd
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
def szO (sz : Y → ℕ) (p : Y → ℕ) (z : Y × List ℕ) : ℕ :=
  sz z.1 + 2 ^ z.2.length * ((encNL z.2).length + (p z.1).bits.length + 3)
theorem sgn_pl {S : Type} {szS : S → ℕ} {encS : S ↪ List Bool} {p k x : S → ℕ}
    (hp : PL szS p encS Turing.MultiTapeTM.encNat) (hk : PL szS k encS Turing.MultiTapeTM.encNat) (hx : PL szS x encS Turing.MultiTapeTM.encNat) :
    PL szS (fun s => sgnN (p s) (k s) (x s)) encS Turing.MultiTapeTM.encNat := by
  have hm : PL szS (fun s => pm (p s)) encS Turing.MultiTapeTM.encNat := PL.ls ls_pm hp
  have hxm : PL szS (fun s => x s % pm (p s)) encS Turing.MultiTapeTM.encNat := PL.ls₂ (LS.mod' LS.fst LS.snd) hx hm
  refine (PL.ite (PL.natEq' (PL.ls₂ (LS.mod' LS.fst LS.snd) hk (PL.const 2)) (PL.const 0)) hxm
    (PL.ls₂ (LS.mod' LS.fst LS.snd) (PL.natSub' hm hxm) hm)).congr fun s => ?_
  unfold sgnN
  by_cases h : k s % 2 = 0 <;> simp [h]
theorem mobN_pl {p : Y → ℕ} {fv : Y → List ℕ → ℕ} (hp : PL sz p encY Turing.MultiTapeTM.encNat)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat) :
    PL (szO sz p) (fun z : Y × List ℕ => mobN (p z.1) (fv z.1) z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat := by
  have hle : ∀ z : Y × List ℕ, sz z.1 ≤ szO sz p z := fun z => Nat.le_add_right _ _
  have hp' : PL (szO sz p) (fun z : Y × List ℕ => p z.1) (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    hp.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle
  have hl : PL (szO sz p) (fun z : Y × List ℕ => z.2.sublists') (encPair encY encNL)
      (encList encNL) :=
    subs_pl.comp_le (g := fun z : Y × List ℕ => z.2) pl2 fun z => by
      show 2 ^ z.2.length * ((encNL z.2).length + 1) ≤ szO sz p z
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
  have hfv' : PL (fun w : (Y × List ℕ) × List ℕ => szO sz p w.1) (fun w => fv w.1.1 w.2)
      (encPair (encPair encY encNL) encNL) Turing.MultiTapeTM.encNat :=
    hfv.comp_le (g := fun w : (Y × List ℕ) × List ℕ => (w.1.1, w.2)) ((PL.fst' pl1).prod pl2)
      fun w => hle w.1
  have hf : PL (fun w : (Y × List ℕ) × List ℕ => szO sz p w.1)
      (fun w => sgnN (p w.1.1) (w.1.2.length - w.2.length) (fv w.1.1 w.2))
      (encPair (encPair encY encNL) encNL) Turing.MultiTapeTM.encNat :=
    sgn_pl (hp.comp_le (g := fun w : (Y × List ℕ) × List ℕ => w.1.1) (PL.fst' pl1) fun w => hle w.1)
      (PL.natSub' (PL.length' (PL.snd' pl1)) (PL.length' pl2)) hfv'
  have hm := PL.mapW (f := fun (z : Y × List ℕ) (C : List ℕ) =>
      sgnN (p z.1) (z.2.length - C.length) (fv z.1 C)) hl hf
    ⟨2, fun z => by
      have h1 := length_encList_le Turing.MultiTapeTM.encNat ((z.2.sublists').map fun C =>
        sgnN (p z.1) (z.2.length - C.length) (fv z.1 C)) (b := (p z.1).bits.length + 1)
        fun t ht => by
          obtain ⟨C, -, rfl⟩ := List.mem_map.1 ht
          rw [encNat_apply]; exact bits_lt_pm (sgnN_lt _ _ _)
      rw [List.length_map, List.length_sublists'] at h1
      simp only [szO]
      nlinarith⟩
  have hpm : PL (szO sz p) (fun z : Y × List ℕ => pm (p z.1)) (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    PL.ls ls_pm hp'
  exact (PL.ls₂ (LS.mod' LS.fst LS.snd) (PL.ls FLOW.LS.sumNat hm) hpm).congr fun z => rfl
theorem oddTerm_pl {p r q : Y → ℕ} {fv : Y → List ℕ → ℕ} (hp : PL sz p encY Turing.MultiTapeTM.encNat)
    (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hpar : ∀ y, Φq (r y) (q y) ≤ sz y) :
    PL (szO sz p) (fun z : Y × List ℕ => oddTerm (p z.1) (r z.1) (q z.1) (fv z.1) z.2)
      (encPair encY encNL) Turing.MultiTapeTM.encNat := by
  have hle : ∀ z : Y × List ℕ, sz z.1 ≤ szO sz p z := fun z => Nat.le_add_right _ _
  have hc : PL (szO sz p) (fun z : Y × List ℕ => cinvN (p z.1) (r z.1) (q z.1) z.2.length)
      (encPair encY encNL) Turing.MultiTapeTM.encNat :=
    cinvN_pl.comp_le (g := fun z : Y × List ℕ => (p z.1, r z.1, q z.1, z.2.length))
      ((hp.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod
        ((hr.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod
          ((hq.comp_le (g := fun z : Y × List ℕ => z.1) pl1 hle).prod (PL.length' pl2))))
      fun z => (hpar z.1).trans (hle z)
  exact (PL.natMul' (mobN_pl hp hfv) hc).congr fun z => rfl
def ΦO (p r q : ℕ) (A : List ℕ) : ℕ :=
  Φq r q + 2 ^ A.length * ((encNL A).length + p.bits.length + 3)
theorem oddValN_pl {p r q : Y → ℕ} {A : Y → List ℕ} {fv : Y → List ℕ → ℕ}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY encNL)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hsz : ∀ y, ΦO (p y) (r y) (q y) (A y) ≤ sz y) :
    PL sz (fun y => oddValN (p y) (r y) (q y) (fv y) (A y)) encY Turing.MultiTapeTM.encNat := by
  have hpar : ∀ y, Φq (r y) (q y) ≤ sz y := fun y => (Nat.le_add_right _ _).trans (hsz y)
  have h2A : ∀ y, 2 ^ (A y).length * ((encNL (A y)).length + (p y).bits.length + 3) ≤ sz y :=
    fun y => by have := hsz y; unfold ΦO at this; omega
  have hl : PL sz (fun y => (A y).sublists') encY (encList encNL) :=
    subs_pl.comp_le hA fun y => by have := h2A y; nlinarith
  have hmap := PL.mapWith (szf := szO sz p) (par := fun y => y)
    (f := fun z : Y × List ℕ => oddTerm (p z.1) (r z.1) (q z.1) (fv z.1) z.2)
    (oddTerm_pl hp hr hq hfv hpar) PL.id hl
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
  exact (PL.ls₂ (LS.mod' LS.fst LS.snd) (PL.ls FLOW.LS.sumNat hmap) hp).congr fun y => rfl
def oddValG (p r q : ℕ) (fv : List ℕ → ℕ) (A : List ℕ) : ℕ :=
  if A.length ≤ q then oddValN p r q fv A else 0
def ΦOG (p r q : ℕ) (A : List ℕ) : ℕ :=
  Φq r q + 2 ^ min A.length q * ((encNL A).length + p.bits.length + 3)
theorem oddValG_pl {p r q : Y → ℕ} {A : Y → List ℕ} {fv : Y → List ℕ → ℕ}
    (hp : PL sz p encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hq : PL sz q encY Turing.MultiTapeTM.encNat)
    (hA : PL sz A encY encNL)
    (hfv : PL (fun z : Y × List ℕ => sz z.1) (fun z => fv z.1 z.2) (encPair encY encNL) Turing.MultiTapeTM.encNat)
    (hsz : ∀ y, ΦOG (p y) (r y) (q y) (A y) ≤ sz y) :
    PL sz (fun y => oddValG (p y) (r y) (q y) (fv y) (A y)) encY Turing.MultiTapeTM.encNat := by
  have hc : PL sz (fun y => decide ((A y).length ≤ q y)) encY encBool :=
    PL.natLe' (PL.length' hA) hq
  have hA' : PL sz (fun y => if decide ((A y).length ≤ q y) then A y else []) encY encNL :=
    PL.ite hc hA (PL.const [])
  have h := oddValN_pl (fv := fv) hp hr hq hA' hfv fun y => by
    refine le_trans ?_ (hsz y)
    unfold ΦO ΦOG
    by_cases h : (A y).length ≤ q y
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, List.length_nil, pow_zero, one_mul]
      have : 1 ≤ 2 ^ min (A y).length (q y) := Nat.one_le_two_pow
      have : (encNL []).length = 0 := rfl
      nlinarith
  refine (PL.ite hc h (PL.const 0)).congr fun y => ?_
  unfold oddValG
  by_cases hh : (A y).length ≤ q y <;> simp [hh]
theorem ΦOG_le (p r q : ℕ) (A : List ℕ) :
    ΦOG p r q A ≤ (q + 1) * (q + r + 2) + 2 ^ q * ((encNL A).length + p + 3) := by
  unfold ΦOG Φq
  have h1 := FLOW.length_bits_le_self q
  have h2 := FLOW.length_bits_le_self r
  have h2' := FLOW.length_bits_le_self p
  have h3 : 2 ^ min A.length q ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have h4 : (q + 1) * (q.bits.length + r.bits.length + 2) ≤ (q + 1) * (q + r + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 ^ min A.length q * ((encNL A).length + p.bits.length + 3) ≤
      2 ^ q * ((encNL A).length + p + 3) := Nat.mul_le_mul h3 (by omega)
  omega
end Odd
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.ORC
def ψ (C c m : ℕ) : ℕ := C * m * (Nat.size m + 1) ^ c
abbrev FcvIn : Type := ℕ × ℕ × ℕ × ℕ × List ℕ
abbrev encFcv : FcvIn ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))))
def FcvCert (C c : ℕ) : Prop :=
  PL (fun y : FcvIn => ψ C c ((y.1 + 1) * (y.2.1 + 1)))
    (fun y : FcvIn => fcvB y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) encFcv eB
abbrev encFcd : FcdIn ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair (encList eB) (encList Turing.MultiTapeTM.encNat))))
def FcdCert (C c : ℕ) : Prop :=
  PL (fun x : FcdIn => ψ C c ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1))) fcdB encFcd
    (encOption (encList (encList Turing.MultiTapeTM.encNat)))
abbrev SGIn : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ
abbrev encSG : SGIn ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
  (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encList Turing.MultiTapeTM.encNat))))))
def SynGCert (C c : ℕ) : Prop :=
  PL (fun y : SGIn => ψ C c ((y.1 + 1) * (y.2.1 + 1) * (y.2.2.1 + 1)) * 4 ^ y.2.2.2.2.2.2.length)
    (fun y : SGIn => synG y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2)
    encSG Turing.MultiTapeTM.encNat
def GOddCert : Prop :=
  ∀ {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {pf rf qf : Y → ℕ} {Af : Y → List ℕ}
    {f : Y → List ℕ → ℕ},
    PL sz pf encY Turing.MultiTapeTM.encNat → PL sz rf encY Turing.MultiTapeTM.encNat → PL sz qf encY Turing.MultiTapeTM.encNat →
    PL sz Af encY (encList Turing.MultiTapeTM.encNat) →
    PL (fun y : Y × List ℕ => sz y.1) (fun y => f y.1 y.2) (encPair encY (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat →
    (∀ y, 4 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + rf y + qf y + 1)
      ≤ sz y) →
    PL sz (fun y => gOddN (pf y) (rf y) (qf y) (f y) (Af y)) encY Turing.MultiTapeTM.encNat
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL
variable {α β γ δ : Type}
theorem PL.compTP {sz : α → ℕ} {encIn : α ↪ List Bool} {τ : β → ℕ} {f : β → γ} {g : α → β}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    (hf : IMPL.PR.TP τ f encMid encOut) (hg : PL sz g encIn encMid)
    (hτ : PolyBounded (fun a => sz a + (encIn a).length) (fun a => τ (g a))) :
    PL sz (fun a => f (g a)) encIn encOut := by
  have hl := hg.length_le
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  have hm : PolyBounded (fun a => sz a + (encIn a).length)
      (fun a => τ (g a) + (encMid (g a)).length + 1) :=
    (hτ.add hl.poly).add (PolyBounded.const 1)
  exact PL.of_poly (hf'.comp hg') ((pb_succ_pow d₁).add (hm.pow d₂))
    (linB_succ'.add (hl.add (LinB.const 1)))
theorem PL.iteC {sz szf szg : α → ℕ} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : PL sz c encIn encBool) (hf : PL szf f encIn encOut) (hg : PL szg g encIn encOut)
    (hf' : ∃ k, ∀ a, c a = true → szf a ≤ k * (sz a + (encIn a).length + 1))
    (hg' : ∃ k, ∀ a, c a = false → szg a ≤ k * (sz a + (encIn a).length + 1)) :
    PL sz (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨k₁, hk₁⟩ := hf'
  obtain ⟨k₂, hk₂⟩ := hg'
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₁, hf''⟩ := hf
  obtain ⟨d₂, hg''⟩ := hg
  have hb : ∀ a, (if c a then szf a else szg a) ≤ (k₁ + k₂) * (sz a + (encIn a).length + 1) := by
    intro a
    cases h : c a
    · simp only [Bool.false_eq_true, if_false]
      exact (hk₂ a h).trans (Nat.mul_le_mul_right _ (by omega))
    · simp only [if_true]
      exact (hk₁ a h).trans (Nat.mul_le_mul_right _ (by omega))
  have hL : LinB (fun a => sz a + (encIn a).length)
      (fun a => (k₁ + k₂ + 1) * (sz a + (encIn a).length + 1)) :=
    LinB.const_mul _ linB_succ'
  refine PL.of_poly (hc'.ite hf'' hg'') ?_ ?_
  · refine ((pb_succ_pow d₀).add ((hL.poly.pow d₁).add (hL.poly.pow d₂))).mono (fun a => ?_)
    have := hb a
    have e : sz a + (encIn a).length + 1 ≤ (k₁ + k₂ + 1) * (sz a + (encIn a).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    cases h : c a
    · simp only [h, Bool.false_eq_true, if_false] at this ⊢
      have : szg a + (encIn a).length + 1 ≤ (k₁ + k₂ + 1) * (sz a + (encIn a).length + 1) := by
        nlinarith
      have := Nat.pow_le_pow_left this d₂
      omega
    · simp only [h, if_true] at this ⊢
      have : szf a + (encIn a).length + 1 ≤ (k₁ + k₂ + 1) * (sz a + (encIn a).length + 1) := by
        nlinarith
      have := Nat.pow_le_pow_left this d₁
      omega
  · refine (linB_succ'.add hL).mono (fun a => ?_)
    have := hb a
    cases h : c a
    · simp only [h, Bool.false_eq_true, if_false] at this ⊢
      nlinarith
    · simp only [h, if_true] at this ⊢
      nlinarith
def dropStep (s : (ℕ × ℕ) × List Bool) (b : Bool) : (ℕ × ℕ) × List Bool :=
  ((s.1.1, s.1.2 + 1), if s.1.1 ≤ s.1.2 then s.2 ++ [b] else s.2)
def takeStep (s : (ℕ × ℕ) × List Bool) (b : Bool) : (ℕ × ℕ) × List Bool :=
  ((s.1.1, s.1.2 + 1), if s.1.2 < s.1.1 then s.2 ++ [b] else s.2)
theorem foldl_dropStep : ∀ (l : List Bool) (o i : ℕ) (acc : List Bool),
    l.foldl dropStep ((o, i), acc) = ((o, i + l.length), acc ++ l.drop (o - i))
  | [], o, i, acc => by simp
  | b :: l, o, i, acc => by
    rw [List.foldl_cons, show dropStep ((o, i), acc) b =
      ((o, i + 1), if o ≤ i then acc ++ [b] else acc) from rfl, foldl_dropStep l o (i + 1)]
    by_cases h : o ≤ i
    · rw [if_pos h, show o - (i + 1) = 0 by omega, show o - i = 0 by omega]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [if_neg h, show o - i = (o - (i + 1)) + 1 by omega, List.drop_succ_cons]
      simp [Nat.add_assoc, Nat.add_comm 1]
theorem foldl_takeStep : ∀ (l : List Bool) (B i : ℕ) (acc : List Bool),
    l.foldl takeStep ((B, i), acc) = ((B, i + l.length), acc ++ l.take (B - i))
  | [], B, i, acc => by simp
  | b :: l, B, i, acc => by
    rw [List.foldl_cons, show takeStep ((B, i), acc) b =
      ((B, i + 1), if i < B then acc ++ [b] else acc) from rfl, foldl_takeStep l B (i + 1)]
    by_cases h : i < B
    · rw [if_pos h, show B - i = (B - (i + 1)) + 1 by omega, List.take_succ_cons]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [if_neg h, show B - (i + 1) = 0 by omega, show B - i = 0 by omega]
      simp [Nat.add_assoc, Nat.add_comm 1]
abbrev encSt : (ℕ × ℕ) × List Bool ↪ List Bool := encPair (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits
theorem ls_stepGen (t : ℕ × ℕ → Bool) (ht : LS t (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBool) :
    LS (fun p : ((ℕ × ℕ) × List Bool) × Bool =>
      ((p.1.1.1, p.1.1.2 + 1), if t p.1.1 then p.1.2 ++ [p.2] else p.1.2))
      (encPair encSt encBool) encSt :=
  ((LS.fst.comp (LS.fst.comp LS.fst)).prod (LS.add' (LS.snd.comp (LS.fst.comp LS.fst))
    (LS.const 1))).prod (LS.ite (ht.comp (LS.fst.comp LS.fst))
      (HypRecov.LS.LS.append (LS.snd.comp LS.fst) (LS.singleton.comp LS.snd)) (LS.snd.comp LS.fst))
theorem len_st (o i : ℕ) (acc : List Bool) :
    (encSt ((o, i), acc)).length = 2 * (2 * o.bits.length + 1 + i.bits.length) + 1 + acc.length := by
  simp only [length_encPair, encNat_apply, encBits_apply]
theorem ls_drop : LS (fun x : List Bool × ℕ => x.1.drop x.2) (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits := by
  have hstep : LS (fun p : ((ℕ × ℕ) × List Bool) × Bool => dropStep p.1 p.2)
      (encPair encSt encBool) encSt :=
    (ls_stepGen (fun q => decide (q.1 ≤ q.2)) (LS.le' LS.fst LS.snd)).congr fun p => by
      unfold dropStep; simp only [decide_eq_true_eq]
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encSt)
    (list := fun x : List Bool × ℕ => x.1) (init := fun x => ((x.2, 0), [])) (step := dropStep)
    LS.fst ((LS.snd.prod (LS.const 0)).prod (LS.const [])) hstep ⟨8, fun x i hi => by
      rw [foldl_dropStep, len_st]
      have h1 := FLOW.length_bits_le_self (0 + (x.1.take i).length)
      have h2 : ((x.1.take i).drop (x.2 - 0)).length ≤ x.1.length := by simp <;> omega
      have h3 : (x.1.take i).length ≤ x.1.length := by simp
      simp only [length_encPair, encNat_apply, encBits_apply, List.nil_append]
      omega⟩
  exact (LS.snd.comp h).congr fun x => by rw [foldl_dropStep]; simp
theorem ls_take : LS (fun x : List Bool × ℕ => x.1.take x.2) (encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits := by
  have hstep : LS (fun p : ((ℕ × ℕ) × List Bool) × Bool => takeStep p.1 p.2)
      (encPair encSt encBool) encSt :=
    (ls_stepGen (fun q => decide (q.2 < q.1)) (LS.lt' LS.snd LS.fst)).congr fun p => by
      unfold takeStep; simp only [decide_eq_true_eq]
  have h := LS.foldl (encA := encBool) (encL := Turing.MultiTapeTM.encBits) (encB := encSt)
    (list := fun x : List Bool × ℕ => x.1) (init := fun x => ((x.2, 0), [])) (step := takeStep)
    LS.fst ((LS.snd.prod (LS.const 0)).prod (LS.const [])) hstep ⟨8, fun x i hi => by
      rw [foldl_takeStep, len_st]
      have h1 := FLOW.length_bits_le_self (0 + (x.1.take i).length)
      have h2 : ((x.1.take i).take (x.2 - 0)).length ≤ x.1.length := by simp <;> omega
      have h3 : (x.1.take i).length ≤ x.1.length := by simp
      simp only [length_encPair, encNat_apply, encBits_apply, List.nil_append]
      omega⟩
  exact (LS.snd.comp h).congr fun x => by rw [foldl_takeStep]; simp
theorem sliceB_ls : LS (fun x : List Bool × ℕ × ℕ => sliceB x.1 x.2.1 x.2.2)
    (encPair Turing.MultiTapeTM.encBits (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encBits :=
  ls_take.comp ((ls_drop.comp (LS.fst.prod (LS.fst.comp LS.snd))).prod (LS.snd.comp LS.snd))
abbrev enc3 : ℕ × ℕ × ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
theorem ls_mA : LS (fun x : ℕ × ℕ × ℕ => mA x.1 x.2.1 x.2.2) enc3 Turing.MultiTapeTM.encNat :=
  LS.mod' (LS.add' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd)) (ls_pm.comp LS.fst)
theorem ls_mM : LS (fun x : ℕ × ℕ × ℕ => mM x.1 x.2.1 x.2.2) enc3 Turing.MultiTapeTM.encNat :=
  LS.mod' (LS.mul' (LS.fst.comp LS.snd) (LS.snd.comp LS.snd)) (ls_pm.comp LS.fst)
theorem ls_mS : LS (fun x : ℕ × ℕ × ℕ => mS x.1 x.2.1 x.2.2) enc3 Turing.MultiTapeTM.encNat :=
  LS.mod' (LS.add' (LS.fst.comp LS.snd)
    (LS.sub' (ls_pm.comp LS.fst) (LS.mod' (LS.snd.comp LS.snd) (ls_pm.comp LS.fst))))
    (ls_pm.comp LS.fst)
section PLops
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {p a b : Y → ℕ}
theorem PL.mA' (hp : PL sz p encY Turing.MultiTapeTM.encNat) (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => mA (p y) (a y) (b y)) encY Turing.MultiTapeTM.encNat := PL.ls ls_mA (hp.prod (ha.prod hb))
theorem PL.mM' (hp : PL sz p encY Turing.MultiTapeTM.encNat) (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => mM (p y) (a y) (b y)) encY Turing.MultiTapeTM.encNat := PL.ls ls_mM (hp.prod (ha.prod hb))
theorem PL.mS' (hp : PL sz p encY Turing.MultiTapeTM.encNat) (ha : PL sz a encY Turing.MultiTapeTM.encNat) (hb : PL sz b encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => mS (p y) (a y) (b y)) encY Turing.MultiTapeTM.encNat := PL.ls ls_mS (hp.prod (ha.prod hb))
end PLops
abbrev encVC : VC ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits))))
theorem ls_cp : LS (fun c : VC => c.1) encVC Turing.MultiTapeTM.encNat := LS.fst
theorem ls_cn : LS (fun c : VC => c.2.1) encVC Turing.MultiTapeTM.encNat := LS.fst.comp LS.snd
theorem ls_cq : LS (fun c : VC => c.2.2.1) encVC Turing.MultiTapeTM.encNat := LS.fst.comp (LS.snd.comp LS.snd)
theorem ls_coff : LS (fun c : VC => c.2.2.2.1) encVC Turing.MultiTapeTM.encNat :=
  LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd))
theorem ls_cpb : LS (fun c : VC => c.2.2.2.2.1) encVC Turing.MultiTapeTM.encNat :=
  LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
theorem ls_crho : LS (fun c : VC => c.2.2.2.2.2) encVC Turing.MultiTapeTM.encBits :=
  LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
abbrev encT : VC × ℕ × ℕ ↪ List Bool := encPair encVC (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
theorem thIdx_ls : LS (fun x : VC × ℕ × ℕ => thIdx x.1 x.2.1 x.2.2) encT Turing.MultiTapeTM.encNat :=
  LS.add' (ls_coff.comp LS.fst) (LS.mul' (LS.add' (LS.mul' (LS.fst.comp LS.snd)
    (LS.add' (ls_cn.comp LS.fst) (LS.const 1))) (LS.snd.comp LS.snd)) (ls_cpb.comp LS.fst))
theorem thN_ls : LS (fun x : VC × ℕ × ℕ => thN x.1 x.2.1 x.2.2) encT Turing.MultiTapeTM.encNat := by
  have hc : LS (fun x : VC × ℕ × ℕ => decide (x.2.1 < x.1.2.2.1) && decide (x.2.2 < x.1.2.1 + 1))
      encT encBool :=
    FLOW.LS.and' (LS.lt' (LS.fst.comp LS.snd) (ls_cq.comp LS.fst))
      (LS.lt' (LS.snd.comp LS.snd) (LS.add' (ls_cn.comp LS.fst) (LS.const 1)))
  have hv : LS (fun x : VC × ℕ × ℕ =>
      PR.natOfBits (sliceB x.1.2.2.2.2.2 (thIdx x.1 x.2.1 x.2.2) x.1.2.2.2.2.1) % pm x.1.1) encT Turing.MultiTapeTM.encNat :=
    LS.mod' (IMPL.PR.natOfBits_ls.comp (sliceB_ls.comp ((ls_crho.comp LS.fst).prod
      (thIdx_ls.prod (ls_cpb.comp LS.fst))))) (ls_pm.comp (ls_cp.comp LS.fst))
  exact (LS.ite hc hv (LS.const 0)).congr fun x => by
    unfold thN
    simp only [Bool.and_eq_true, decide_eq_true_eq]
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
def ΦQ (c : VC) : ℕ := (c.2.2.1 + 1) * (c.2.2.1.bits.length + 1)
abbrev encNL : List ℕ ↪ List Bool := encList Turing.MultiTapeTM.encNat
abbrev encCTE : VC × ℕ × List ℕ ↪ List Bool := encPair encVC (encPair Turing.MultiTapeTM.encNat encNL)
abbrev encCE : VC × List ℕ ↪ List Bool := encPair encVC encNL
abbrev encCSE : VC × List ℕ × List ℕ ↪ List Bool := encPair encVC (encPair encNL encNL)
theorem bits_pm_le (p : ℕ) : (pm p).bits.length ≤ p.bits.length + 1 := by
  unfold pm
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · rw [show max p 1 = p by omega]; omega
theorem encNat_lt_pm {a : ℕ} {c : VC} (h : a < pm c.1) : (Turing.MultiTapeTM.encNat a).length ≤ (encVC c).length + 1 := by
  have h1 := FLOW.length_bits_le_of_le' h.le
  have h2 := bits_pm_le c.1
  simp only [length_encPair, encNat_apply] at h1 h2 ⊢
  omega
theorem len_encVC_le_pair {Z : Type} (e : Z ↪ List Bool) (p : VC × Z) :
    (encVC p.1).length ≤ (encPair encVC e p).length := length_le_encPair_left _ _ _
theorem sR_pl : PL (fun _ => 0) (fun x : VC × ℕ × List ℕ => sR x.1 x.2.1 x.2.2) encCTE Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × ℕ × List ℕ) × ℕ) × ℕ => (fun _ : VC × ℕ × List ℕ => 0) q.1.1)
      (fun q => mA q.1.1.1.1 q.1.2 (thN q.1.1.1 q.1.1.2.1 q.2))
      (encPair (encPair encCTE Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.of_LS (ls_mA.comp ((ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst))).prod
      ((LS.snd.comp LS.fst).prod (thN_ls.comp ((LS.fst.comp (LS.fst.comp LS.fst)).prod
        ((LS.fst.comp (LS.snd.comp (LS.fst.comp LS.fst))).prod LS.snd))))))
  have h := PL.foldW (sz := fun _ : VC × ℕ × List ℕ => 0) (encA := Turing.MultiTapeTM.encNat) (encS := Turing.MultiTapeTM.encNat)
    (list := fun x => x.2.2) (init := fun _ => 0)
    (step := fun y acc w => mA y.1.1 acc (thN y.1 y.2.1 w))
    (PL.of_LS (LS.snd.comp LS.snd)) (PL.const 0) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mA_lt y.1.1 (thN y.1 y.2.1) ((y.2.2).take i) 0 (pm_pos _))
      have := len_encVC_le_pair (encPair Turing.MultiTapeTM.encNat encNL) y
      simp only [encCTE, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
theorem affR_pl : PL (fun _ => 0) (fun x : VC × ℕ × List ℕ => affR x.1 x.2.1 x.2.2) encCTE Turing.MultiTapeTM.encNat :=
  PL.mA' (PL.of_LS (ls_cp.comp LS.fst))
    (PL.of_LS (thN_ls.comp (LS.fst.prod ((LS.add' (LS.fst.comp LS.snd) (LS.const 2)).prod
      (ls_cn.comp LS.fst)))))
    (sR_pl.comp_le (g := fun x : VC × ℕ × List ℕ => (x.1, x.2.1 + 2, x.2.2))
      (PL.of_LS (LS.fst.prod ((LS.add' (LS.fst.comp LS.snd) (LS.const 2)).prod (LS.snd.comp LS.snd))))
      (fun _ => le_rfl))
theorem prodAffR_pl : PL (fun x : VC × List ℕ => ΦQ x.1) (fun x => prodAffR x.1 x.2) encCE Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × List ℕ) × ℕ) × ℕ => (fun x : VC × List ℕ => ΦQ x.1) q.1.1)
      (fun q => mM q.1.1.1.1 q.1.2 (affR q.1.1.1 q.2 q.1.1.2))
      (encPair (encPair encCE Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.mM' (PL.of_LS (ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst)))) (PL.of_LS (LS.snd.comp LS.fst))
      (affR_pl.comp_le (g := fun q : ((VC × List ℕ) × ℕ) × ℕ => (q.1.1.1, q.2, q.1.1.2))
        (PL.of_LS ((LS.fst.comp (LS.fst.comp LS.fst)).prod (LS.snd.prod
          (LS.snd.comp (LS.fst.comp LS.fst))))) (fun _ => Nat.zero_le _))
  have hlist : PL (fun x : VC × List ℕ => ΦQ x.1) (fun x => List.range (x.1.2.2.1 - 2)) encCE encNL :=
    PL.range' (PL.of_LS (LS.sub' (ls_cq.comp LS.fst) (LS.const 2))) (fun x => by
      unfold ΦQ
      have := FLOW.length_bits_le_of_le' (Nat.sub_le x.1.2.2.1 2)
      exact Nat.mul_le_mul (by omega) (by omega))
  have h := PL.foldW (sz := fun x : VC × List ℕ => ΦQ x.1) (encA := Turing.MultiTapeTM.encNat) (encS := Turing.MultiTapeTM.encNat)
    (list := fun x => List.range (x.1.2.2.1 - 2)) (init := fun x => 1 % pm x.1.1)
    (step := fun y acc i => mM y.1.1 acc (affR y.1 i y.2))
    hlist (PL.of_LS (LS.mod' (LS.const 1) (ls_pm.comp (ls_cp.comp LS.fst)))) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mM_lt y.1.1 (fun i => affR y.1 i y.2)
        ((List.range (y.1.2.2.1 - 2)).take i) (1 % pm y.1.1) (Nat.mod_lt _ (pm_pos _)))
      have := len_encVC_le_pair encNL y
      simp only [encCE, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
theorem PvR_pl : PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => PvR x.1 x.2.1 x.2.2) encCTE Turing.MultiTapeTM.encNat := by
  have hp : PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => x.1.1) encCTE Turing.MultiTapeTM.encNat :=
    PL.of_LS (ls_cp.comp LS.fst)
  have hsR : ∀ t : ℕ, PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => sR x.1 t x.2.2) encCTE Turing.MultiTapeTM.encNat :=
    fun t => sR_pl.comp_le (g := fun x : VC × ℕ × List ℕ => (x.1, t, x.2.2))
      (PL.of_LS (LS.fst.prod ((LS.const t).prod (LS.snd.comp LS.snd)))) (fun _ => Nat.zero_le _)
  have hth : ∀ t : ℕ, PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => thN x.1 t x.2.1) encCTE Turing.MultiTapeTM.encNat :=
    fun t => PL.of_LS (thN_ls.comp (LS.fst.prod ((LS.const t).prod (LS.fst.comp LS.snd))))
  have hpa : PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => prodAffR x.1 x.2.2) encCTE Turing.MultiTapeTM.encNat :=
    prodAffR_pl.comp_le (g := fun x : VC × ℕ × List ℕ => (x.1, x.2.2))
      (PL.of_LS (LS.fst.prod (LS.snd.comp LS.snd))) (fun _ => le_rfl)
  have hc : PL (fun x : VC × ℕ × List ℕ => ΦQ x.1) (fun x => x.2.2.contains x.2.1) encCTE encBool :=
    PL.of_LS (FLOW.LS.natContains.comp ((LS.fst.comp LS.snd).prod (LS.snd.comp LS.snd)))
  exact (PL.ite hc (PL.mM' hp (PL.mS' hp (PL.mM' hp (hth 0) (hsR 1)) (PL.mM' hp (hth 1) (hsR 0))) hpa)
    (PL.const 0)).congr fun x => rfl
theorem QR_pl : PL (fun x : VC × List ℕ × List ℕ => ΦQ x.1) (fun x => QR x.1 x.2.1 x.2.2) encCSE
    Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × List ℕ × List ℕ) × ℕ) × ℕ =>
      (fun x : VC × List ℕ × List ℕ => ΦQ x.1) q.1.1)
      (fun q => mA q.1.1.1.1 q.1.2 (PvR q.1.1.1 q.2 q.1.1.2.2))
      (encPair (encPair encCSE Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.mA' (PL.of_LS (ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst)))) (PL.of_LS (LS.snd.comp LS.fst))
      (PvR_pl.comp_le (g := fun q : ((VC × List ℕ × List ℕ) × ℕ) × ℕ => (q.1.1.1, q.2, q.1.1.2.2))
        (PL.of_LS ((LS.fst.comp (LS.fst.comp LS.fst)).prod (LS.snd.prod
          (LS.snd.comp (LS.snd.comp (LS.fst.comp LS.fst)))))) (fun _ => le_rfl))
  have h := PL.foldW (sz := fun x : VC × List ℕ × List ℕ => ΦQ x.1) (encA := Turing.MultiTapeTM.encNat) (encS := Turing.MultiTapeTM.encNat)
    (list := fun x => x.2.1) (init := fun _ => 0)
    (step := fun y acc v => mA y.1.1 acc (PvR y.1 v y.2.2))
    (PL.of_LS (LS.fst.comp LS.snd)) (PL.const 0) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mA_lt y.1.1 (fun v => PvR y.1 v y.2.2) ((y.2.1).take i) 0 (pm_pos _))
      have := len_encVC_le_pair (encPair encNL encNL) y
      simp only [encCSE, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
variable {Y A : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
def ndStep {α : Type} [DecidableEq α] (st : Bool × List α) (a : α) : Bool × List α :=
  (st.1 && !decide (a ∈ st.2), st.2 ++ [a])
def ndB {α : Type} [DecidableEq α] (l : List α) : Bool := (l.foldl ndStep (true, [])).1
theorem ndFold {α : Type} [DecidableEq α] : ∀ (l seen : List α) (b : Bool),
    (l.foldl ndStep (b, seen)).1 = (b && decide (l.Nodup ∧ ∀ x ∈ l, x ∉ seen))
  | [], seen, b => by simp
  | a :: l, seen, b => by
    rw [List.foldl_cons, show ndStep (b, seen) a = (b && !decide (a ∈ seen), seen ++ [a]) from rfl,
      ndFold l]
    cases b
    · simp
    by_cases ha : a ∈ seen
    · simp [ha]
    · simp only [ha, decide_false, Bool.not_false, Bool.true_and]
      rw [decide_eq_decide]
      constructor
      · rintro ⟨hn, hx⟩
        refine ⟨List.nodup_cons.2 ⟨fun h => hx a h (by simp), hn⟩, fun x hx' => ?_⟩
        rcases List.mem_cons.1 hx' with rfl | h
        · exact ha
        · exact fun h' => hx x h (List.mem_append_left _ h')
      · rintro ⟨hn, hx⟩
        refine ⟨(List.nodup_cons.1 hn).2, fun x hxl hxs => ?_⟩
        rcases List.mem_append.1 hxs with h | h
        · exact hx x (List.mem_cons_of_mem _ hxl) h
        · rw [List.mem_singleton] at h; subst h; exact (List.nodup_cons.1 hn).1 hxl
theorem ndB_eq {α : Type} [DecidableEq α] (l : List α) : ndB l = decide l.Nodup := by
  unfold ndB; rw [ndFold]; simp
theorem ndStep_snd {α : Type} [DecidableEq α] :
    ∀ (l : List α) (b : Bool) (seen : List α), (l.foldl ndStep (b, seen)).2 = seen ++ l
  | [], _, _ => by simp
  | a :: l, b, seen => by
    rw [List.foldl_cons, show ndStep (b, seen) a = (b && !decide (a ∈ seen), seen ++ [a]) from rfl,
      ndStep_snd l]; simp
theorem lift1 {encA : A ↪ List Bool} {β : Type} {encB : β ↪ List Bool} {f : Y → β}
    (hf : PL sz f encY encB) : PL (fun q : Y × A => sz q.1) (fun q => f q.1) (encPair encY encA) encB :=
  hf.comp_le pl1 (fun _ => le_rfl)
theorem memb_pl [DecidableEq A] {encA : A ↪ List Bool} {s : Y → List A} {a : Y → A}
    (hs : PL sz s encY (encList encA)) (ha : PL sz a encY encA) :
    PL sz (fun y => decide (a y ∈ s y)) encY encBool :=
  (PL.anyW (t := fun y b => decide (b = a y)) hs (PL.eqL pl2 (lift1 ha))).congr fun y => by
    rw [Bool.eq_iff_iff]; simp [List.any_eq_true]
theorem ndB_pl [DecidableEq A] {encA : A ↪ List Bool} {l : Y → List A}
    (hl : PL sz l encY (encList encA)) : PL sz (fun y => ndB (l y)) encY encBool := by
  obtain ⟨c, hc⟩ := hl.length_le
  have hstep : PL (fun q : (Y × (Bool × List A)) × A => sz q.1.1)
      (fun q => ndStep q.1.2 q.2) (encPair (encPair encY (encPair encBool (encList encA))) encA)
      (encPair encBool (encList encA)) :=
    ((PL.and' (PL.fst' (PL.snd' pl1)) (PL.not' (memb_pl (PL.snd' (PL.snd' pl1)) pl2))).prod
      (PL.snoc' (PL.snd' (PL.snd' pl1)) pl2)).congr fun q => rfl
  have h := PL.foldW (encS := encPair encBool (encList encA)) (step := fun _ st a => ndStep st a)
    (init := fun _ => (true, [])) hl (PL.const _) hstep
    ⟨c + 3, fun y i _ => by
      have e1 : (((l y).take i).foldl (fun st a => ndStep st a) (true, [])).2 = (l y).take i := by
        rw [show (fun st a => ndStep st a) = (ndStep (α := A)) from rfl, ndStep_snd]
        simp
      rw [length_encPair, e1]
      have h1 := length_encList_take_le encA (l y) i
      have h2 := hc y
      have h3 : (encBool (((l y).take i).foldl (fun st a => ndStep st a) (true, [])).1).length = 1 := by
        simp only [encBool_apply, List.length_singleton]
      rw [h3]
      dsimp only at h2
      nlinarith⟩
  exact (PL.fst' h).congr fun y => rfl
theorem pairwise_lt_eq_zip : ∀ l : List ℕ,
    decide (l.Pairwise (· < ·)) = (l.zip l.tail).all (fun p => decide (p.1 < p.2))
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    have ih := pairwise_lt_eq_zip (b :: t)
    rw [show (a :: b :: t).zip (a :: b :: t).tail = (a, b) :: (b :: t).zip (b :: t).tail from rfl,
      List.all_cons, ← ih, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), h.of_cons⟩
    · rintro ⟨hab, h⟩
      refine List.Pairwise.cons (fun x hx => ?_) h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons h hx)
abbrev encNS : ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat encNL
theorem wfS_pl : PL (fun _ => 0) (fun x : ℕ × List ℕ => VER.wfS x.1 x.2) encNS encBool := by
  have h1 : PL (fun _ => 0) (fun x : ℕ × List ℕ => ndB x.2) encNS encBool := ndB_pl (PL.snd' PL.id)
  have h2 : PL (fun _ => 0) (fun x : ℕ × List ℕ => x.2.all (fun v => decide (v < x.1))) encNS encBool :=
    PL.allW (PL.snd' PL.id) (PL.natLt' pl2 (PL.fst' pl1))
  exact (PL.and' h1 h2).congr fun x => by unfold VER.wfS; rw [ndB_eq]
abbrev encWE : ℕ × ℕ × List ℕ × List ℕ ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair encNL encNL))
theorem wfEdge_pl : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ => VER.wfEdge x.1 x.2.1 x.2.2.1 x.2.2.2)
    encWE encBool := by
  have he : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.2.2) encWE encNL :=
    PL.of_LS (LS.snd.comp (LS.snd.comp LS.snd))
  have hS : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.2.1) encWE encNL :=
    PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
  have hz : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ => x.2.2.2.zip x.2.2.2.tail) encWE
      (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)) := PL.ls FLOW.LS.zipTail he
  have hsorted : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ =>
      (x.2.2.2.zip x.2.2.2.tail).all (fun p => decide (p.1 < p.2))) encWE encBool :=
    PL.allW hz (PL.natLt' (PL.fst' pl2) (PL.snd' pl2))
  have hall : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ =>
      x.2.2.2.all (fun v => decide (v < x.1))) encWE encBool :=
    PL.allW he (PL.natLt' pl2 (PL.fst' pl1))
  have hlen : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ => decide (x.2.2.2.length = x.2.1))
      encWE encBool := PL.natEq' (PL.length' he) (PL.of_LS (LS.fst.comp LS.snd))
  have hin : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ =>
      x.2.2.2.any (fun v => decide (v ∈ x.2.2.1))) encWE encBool :=
    PL.anyW he (memb_pl (lift1 hS) pl2)
  have hout : PL (fun _ => 0) (fun x : ℕ × ℕ × List ℕ × List ℕ =>
      x.2.2.2.any (fun v => !decide (v ∈ x.2.2.1))) encWE encBool :=
    PL.anyW he (PL.not' (memb_pl (lift1 hS) pl2))
  refine (PL.and' (PL.and' (PL.and' hsorted hall) hlen) (PL.and' hin hout)).congr fun x => ?_
  unfold VER.wfEdge VER.canonB VER.crossB
  rw [pairwise_lt_eq_zip, beq_eq_decide]
  simp only [decide_not]
abbrev encWP : ℕ × ℕ × ℕ × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair encNL (encList encNL))))
theorem wfProp_pl : PL (fun _ => 0)
    (fun x : ℕ × ℕ × ℕ × List ℕ × List (List ℕ) => VER.wfProp x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encWP encBool := by
  have hD : PL (fun _ => 0) (fun x : ℕ × ℕ × ℕ × List ℕ × List (List ℕ) => x.2.2.2.2) encWP
      (encList encNL) := PL.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
  have hw : PL (fun q : (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) × List ℕ => (fun _ => 0) q.1)
      (fun q => VER.wfEdge q.1.1 q.1.2.1 q.1.2.2.2.1 q.2) (encPair encWP encNL) encBool :=
    wfEdge_pl.comp_le (g := fun q : (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) × List ℕ =>
      (q.1.1, q.1.2.1, q.1.2.2.2.1, q.2))
      (PL.of_LS ((LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
        ((LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))).prod LS.snd))))
      (fun _ => le_rfl)
  have hall := PL.allW (t := fun (x : ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) e =>
    VER.wfEdge x.1 x.2.1 x.2.2.2.1 e) hD hw
  have hnd : PL (fun _ => 0) (fun x : ℕ × ℕ × ℕ × List ℕ × List (List ℕ) => ndB x.2.2.2.2) encWP
      encBool := ndB_pl hD
  have hle : PL (fun _ => 0) (fun x : ℕ × ℕ × ℕ × List ℕ × List (List ℕ) =>
      decide (x.2.2.2.2.length ≤ x.2.2.1)) encWP encBool :=
    PL.natLe' (PL.length' hD) (PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd)))
  exact (PL.and' (PL.and' hall hnd) hle).congr fun x => by unfold VER.wfProp; rw [ndB_eq]
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
def ΦG (n r k : ℕ) : ℕ :=
  (n + 1) * (n.bits.length + 1) + (2 * k + 1) * ((2 * k).bits.length + 1) +
    (Fd n r + 1) * ((Fd n r).bits.length + 1) + (2 * k + 1) * (6 * Fd n r + 1) + Fd n r +
    wG (SYN.levB n r) + r
theorem lift2 {Y S A B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encS : S ↪ List Bool}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {f : Y → B} (hf : PL sz f encY encB) :
    PL (fun q : (Y × S) × A => sz q.1.1) (fun q => f q.1.1) (encPair (encPair encY encS) encA) encB :=
  hf.comp_le (PL.fst' pl1) (fun _ => le_rfl)
theorem length_gfAdd_le_left (a b : List Bool) : (gfAdd a b).length ≤ a.length := by
  unfold gfAdd; simp
theorem eB_len (l : List Bool) : (eB l).length ≤ 3 * l.length := by
  have := length_encList_le encBool l (b := 1) (fun a _ => by simp)
  simp only [eB] at *; omega
theorem foldl_gfAdd_len {α : Type} (g : α → List Bool) (l : List α) (a : List Bool) :
    (l.foldl (fun acc x => gfAdd acc (g x)) a).length ≤ a.length := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact (ih _).trans (length_gfAdd_le_left _ _)
section Gen
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r k : Y → ℕ}
  (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hk : PL sz k encY Turing.MultiTapeTM.encNat)
  (hb : ∀ y, ΦG (n y) (r y) (k y) ≤ sz y)
include hn hr hb
theorem Fd_C : PL sz (fun y => Fd (n y) (r y)) encY Turing.MultiTapeTM.encNat :=
  (PL.ls LS.natOfUnary (PL.dU.comp_le (IMPL.SYN.levB_C hn hr (fun y => by
    have := hb y; unfold ΦG at this; omega)) (fun y => by
    have := hb y; unfold ΦG at this; omega))).congr fun _ => rfl
theorem gfZ_C : PL sz (fun y => gfZero (SYN.levB (n y) (r y))) encY eB :=
  gfZero_pl.comp_le (IMPL.SYN.levB_C hn hr (fun y => by have := hb y; unfold ΦG at this; omega))
    (fun y => by have := hb y; unfold ΦG at this; omega)
theorem range_C {m : Y → ℕ} (hm : PL sz m encY Turing.MultiTapeTM.encNat)
    (hmb : ∀ y, (m y + 1) * ((m y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => List.range (m y)) encY encNL := PL.range' hm hmb
omit hr hb in
theorem canonS_C (hnb : ∀ y, (n y + 1) * ((n y).bits.length + 1) ≤ sz y) {S : Y → List ℕ}
    (hS : PL sz S encY encNL) : PL sz (fun y => canonS (n y) (S y)) encY encNL :=
  (PL.filterW (t := fun y v => decide (v ∈ S y)) (PL.range' hn hnb) (memb_pl (lift1 hS) pl2)).congr
    fun _ => rfl
include hk in
theorem decGB_C {vals : Y → List ℕ} {v j : Y → ℕ} (hvals : PL sz vals encY encNL)
    (hv : PL sz v encY Turing.MultiTapeTM.encNat) (hj : PL sz j encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => decGB (n y) (r y) (k y) (vals y) (v y) (j y)) encY eB := by
  have hF := Fd_C hn hr hb
  have h2k : PL sz (fun y => 2 * (k y - 1)) encY Turing.MultiTapeTM.encNat :=
    PL.natMul' (PL.const 2) (PL.natSub' hk (PL.const 1))
  have hidx : PL (fun q : Y × ℕ => sz q.1)
      (fun q => synIdx (n q.1) (r q.1) (k q.1) (v q.1) (j q.1) q.2) (encPair encY Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (lift1 hv) (lift1 h2k)) (lift1 hj)) (lift1 hF))
      pl2).congr fun _ => rfl
  have hf : PL (fun q : Y × ℕ => sz q.1)
      (fun q => decide ((vals q.1).getD (synIdx (n q.1) (r q.1) (k q.1) (v q.1) (j q.1) q.2) 0 ≠ 0))
      (encPair encY Turing.MultiTapeTM.encNat) encBool :=
    (PL.not' (PL.natEq' (PL.ls₂ (IMPL.K2.getD_ls 0) (lift1 hvals) hidx) (PL.const 0))).congr
      fun _ => by simp
  have hthen := PL.mapW (list := fun y => List.range (Fd (n y) (r y)))
    (f := fun y t => decide ((vals y).getD (synIdx (n y) (r y) (k y) (v y) (j y) t) 0 ≠ 0))
    (PL.range' hF (fun y => by
      have := hb y; unfold ΦG at this
      omega)) hf
    ⟨3, fun y => by
      have h1 := eB_len ((List.range (Fd (n y) (r y))).map
        (fun t => decide ((vals y).getD (synIdx (n y) (r y) (k y) (v y) (j y) t) 0 ≠ 0)))
      have := hb y; unfold ΦG at this
      simp only [List.length_map, List.length_range, eB] at h1
      omega⟩
  exact (PL.ite (PL.and' (PL.natLt' hv hn) (PL.natLt' hj h2k)) hthen (gfZ_C hn hr hb)).congr
    fun y => by unfold decGB; simp only [Bool.and_eq_true, decide_eq_true_eq]
variable {C₁ c₁ : ℕ} (hfcv : FcvCert C₁ c₁) (hb2 : ∀ y, ψ C₁ c₁ ((n y + 1) * (r y + 1)) ≤ sz y)
include hfcv hb2
theorem fcvB_C {v j : Y → ℕ} {Cf : Y → List ℕ} (hv : PL sz v encY Turing.MultiTapeTM.encNat) (hj : PL sz j encY Turing.MultiTapeTM.encNat)
    (hC : PL sz Cf encY encNL) :
    PL sz (fun y => fcvB (n y) (r y) (v y) (j y) (Cf y)) encY eB :=
  hfcv.comp_le (g := fun y => (n y, r y, v y, j y, Cf y)) (hn.prod (hr.prod (hv.prod (hj.prod hC))))
    hb2
include hk in
theorem synRB_C {vals : Y → List ℕ} {D : Y → List (List ℕ)} {v j : Y → ℕ}
    (hvals : PL sz vals encY encNL) (hD : PL sz D encY (encList encNL))
    (hv : PL sz v encY Turing.MultiTapeTM.encNat) (hj : PL sz j encY Turing.MultiTapeTM.encNat) :
    PL sz (fun y => synRB (n y) (r y) (k y) (vals y) (D y) (v y) (j y)) encY eB := by
  have hstep : PL (fun q : (Y × List Bool) × List ℕ => sz q.1.1)
      (fun q => gfAdd q.1.2 (fcvB (n q.1.1) (r q.1.1) (v q.1.1) (j q.1.1) q.2))
      (encPair (encPair encY eB) encNL) eB :=
    PL.ls₂ LS.gfAdd (PL.snd' pl1) (fcvB_C (sz := fun q : (Y × List Bool) × List ℕ => sz q.1.1)
      (lift2 hn) (lift2 hr) (fun q => hb q.1.1) hfcv (fun q => hb2 q.1.1) (lift2 hv) (lift2 hj) pl2)
  have hfold := PL.foldW (encS := eB) (list := D) (init := fun y => gfZero (SYN.levB (n y) (r y)))
    (step := fun y acc C => gfAdd acc (fcvB (n y) (r y) (v y) (j y) C)) hD (gfZ_C hn hr hb) hstep
    ⟨1, fun y i _ => by
      have h1 := foldl_gfAdd_len (fun C => fcvB (n y) (r y) (v y) (j y) C) ((D y).take i)
        (gfZero (SYN.levB (n y) (r y)))
      have h2 := eB_len (((D y).take i).foldl (fun acc C => gfAdd acc (fcvB (n y) (r y) (v y) (j y) C))
        (gfZero (SYN.levB (n y) (r y))))
      rw [length_gfZero] at h1
      have := hb y; unfold ΦG wG at this
      have h3 : d (SYN.levB (n y) (r y)) = Fd (n y) (r y) := rfl
      omega⟩
  exact (PL.ls₂ LS.gfAdd (decGB_C hn hr hk hb hvals hv hj) hfold).congr fun _ => rfl
include hk in
theorem synSum_C {vals : Y → List ℕ} {D : Y → List (List ℕ)} {S : Y → List ℕ}
    (hvals : PL sz vals encY encNL) (hD : PL sz D encY (encList encNL)) (hS : PL sz S encY encNL) :
    PL (fun q : Y × ℕ => sz q.1) (fun q => ((List.range (n q.1)).filter
      (fun v => decide (v ∈ S q.1))).foldl
        (fun acc v => gfAdd acc (synRB (n q.1) (r q.1) (k q.1) (vals q.1) (D q.1) v q.2))
        (gfZero (SYN.levB (n q.1) (r q.1)))) (encPair encY Turing.MultiTapeTM.encNat) eB := by
  have hSv : PL (fun q : Y × ℕ => sz q.1) (fun q => (List.range (n q.1)).filter
      (fun v => decide (v ∈ S q.1))) (encPair encY Turing.MultiTapeTM.encNat) encNL :=
    canonS_C (lift1 hn) (fun q => by
      have := hb q.1; unfold ΦG at this
      omega) (lift1 hS)
  have hsyn : PL (fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1)
      (fun q => synRB (n q.1.1.1) (r q.1.1.1) (k q.1.1.1) (vals q.1.1.1) (D q.1.1.1) q.2 q.1.1.2)
      (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) eB) Turing.MultiTapeTM.encNat) eB :=
    have L : ∀ {β : Type} {e : β ↪ List Bool} {f : Y → β}, PL sz f encY e →
        PL (fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1) (fun q => f q.1.1.1)
          (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) eB) Turing.MultiTapeTM.encNat) e :=
      fun h => h.comp_le (PL.fst' (PL.fst' pl1)) (fun _ => le_rfl)
    have hj' : PL (fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1) (fun q => q.1.1.2)
        (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) eB) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := PL.snd' (PL.fst' pl1)
    have hv' : PL (fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1) (fun q => q.2)
        (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) eB) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := pl2
    synRB_C (sz := fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1)
      (n := fun q => n q.1.1.1) (r := fun q => r q.1.1.1) (k := fun q => k q.1.1.1)
      (vals := fun q => vals q.1.1.1) (D := fun q => D q.1.1.1) (v := fun q => q.2)
      (j := fun q => q.1.1.2)
      (L hn) (L hr) (L hk) (fun q => hb q.1.1.1) hfcv
      (fun q => hb2 q.1.1.1) (L hvals) (L hD) hv' hj'
  have hstep : PL (fun q : ((Y × ℕ) × List Bool) × ℕ => sz q.1.1.1)
      (fun q => gfAdd q.1.2 (synRB (n q.1.1.1) (r q.1.1.1) (k q.1.1.1) (vals q.1.1.1) (D q.1.1.1)
        q.2 q.1.1.2)) (encPair (encPair (encPair encY Turing.MultiTapeTM.encNat) eB) Turing.MultiTapeTM.encNat) eB :=
    PL.ls₂ LS.gfAdd (PL.snd' pl1) hsyn
  have hz : PL (fun q : Y × ℕ => sz q.1) (fun q => gfZero (SYN.levB (n q.1) (r q.1)))
      (encPair encY Turing.MultiTapeTM.encNat) eB :=
    gfZ_C (sz := fun q : Y × ℕ => sz q.1) (n := fun q => n q.1) (r := fun q => r q.1)
      (lift1 hn) (lift1 hr) (fun q => hb q.1)
  exact PL.foldW (sz := fun q : Y × ℕ => sz q.1) (encS := eB)
    (list := fun q => (List.range (n q.1)).filter (fun v => decide (v ∈ S q.1)))
    (init := fun q => gfZero (SYN.levB (n q.1) (r q.1)))
    (step := fun q acc v => gfAdd acc (synRB (n q.1) (r q.1) (k q.1) (vals q.1) (D q.1) v q.2))
    hSv hz hstep
    ⟨1, fun q i _ => by
      have h1 := foldl_gfAdd_len (fun v => synRB (n q.1) (r q.1) (k q.1) (vals q.1) (D q.1) v q.2)
        (((List.range (n q.1)).filter (fun v => decide (v ∈ S q.1))).take i)
        (gfZero (SYN.levB (n q.1) (r q.1)))
      have h2 := eB_len ((((List.range (n q.1)).filter (fun v => decide (v ∈ S q.1))).take i).foldl
        (fun acc v => gfAdd acc (synRB (n q.1) (r q.1) (k q.1) (vals q.1) (D q.1) v q.2))
        (gfZero (SYN.levB (n q.1) (r q.1))))
      rw [length_gfZero] at h1
      have := hb q.1; unfold ΦG wG at this
      have h3 : d (SYN.levB (n q.1) (r q.1)) = Fd (n q.1) (r q.1) := rfl
      omega⟩
include hk in
theorem TsB_C {vals : Y → List ℕ} {D : Y → List (List ℕ)} {S : Y → List ℕ}
    (hvals : PL sz vals encY encNL) (hD : PL sz D encY (encList encNL)) (hS : PL sz S encY encNL) :
    PL sz (fun y => TsB (n y) (r y) (k y) (vals y) (D y) (S y)) encY (encList eB) := by
  have h2k : PL sz (fun y => 2 * (k y - 1)) encY Turing.MultiTapeTM.encNat :=
    PL.natMul' (PL.const 2) (PL.natSub' hk (PL.const 1))
  have hf := synSum_C hn hr hk hb hfcv hb2 hvals hD hS
  have hmap := PL.mapW (list := fun y => List.range (2 * (k y - 1)))
    (f := fun y j => ((List.range (n y)).filter (fun v => decide (v ∈ S y))).foldl
      (fun acc v => gfAdd acc (synRB (n y) (r y) (k y) (vals y) (D y) v j))
      (gfZero (SYN.levB (n y) (r y))))
    (PL.range' h2k (fun y => by
      have := hb y; unfold ΦG at this
      have e1 := FLOW.length_bits_le_of_le' (show 2 * (k y - 1) ≤ 2 * k y by omega)
      have e : (2 * (k y - 1) + 1) * ((2 * (k y - 1)).bits.length + 1) ≤
          (2 * k y + 1) * ((2 * k y).bits.length + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega)) hf
    ⟨2, fun y => by
      have h1 := length_encList_le eB ((List.range (2 * (k y - 1))).map
        (fun j => ((List.range (n y)).filter (fun v => decide (v ∈ S y))).foldl
          (fun acc v => gfAdd acc (synRB (n y) (r y) (k y) (vals y) (D y) v j))
          (gfZero (SYN.levB (n y) (r y))))) (b := 3 * Fd (n y) (r y)) (fun a ha => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
            have := foldl_gfAdd_len (fun v => synRB (n y) (r y) (k y) (vals y) (D y) v j)
              ((List.range (n y)).filter (fun v => decide (v ∈ S y))) (gfZero (SYN.levB (n y) (r y)))
            rw [length_gfZero] at this
            exact (eB_len _).trans (by have h3 : d (SYN.levB (n y) (r y)) = Fd (n y) (r y) := rfl
                                       omega))
      simp only [List.length_map, List.length_range] at h1
      have := hb y; unfold ΦG at this
      have e : 2 * (k y - 1) * (2 * (3 * Fd (n y) (r y)) + 1) ≤
          (2 * k y + 1) * (6 * Fd (n y) (r y) + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 2 * (k y - 1) * (2 * (3 * Fd (n y) (r y)) + 1) ≤ 2 * sz y := by omega
      omega⟩
  exact hmap.congr fun _ => rfl
end Gen
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
def ΦV (c : VC) : ℕ :=
  (c.2.1 + c.2.2.1 + 1) * (c.1.bits.length + c.2.1.bits.length + c.2.2.1.bits.length + 3)
theorem ΦQ_le_ΦV (c : VC) : ΦQ c ≤ ΦV c := by unfold ΦQ ΦV; exact Nat.mul_le_mul (by omega) (by omega)
theorem range_le_ΦV (c : VC) : (c.2.1 + 1) * (c.2.1.bits.length + 1) ≤ ΦV c := by
  unfold ΦV; exact Nat.mul_le_mul (by omega) (by omega)
theorem encNL_resid {c : VC} {l : List ℕ} (hl : l.length = c.2.1) (hv : ∀ a ∈ l, a < pm c.1) :
    (encList Turing.MultiTapeTM.encNat l).length ≤ 3 * ΦV c := by
  have h := length_encList_le Turing.MultiTapeTM.encNat l (b := c.1.bits.length + 1) (fun a ha => by
    have h1 := FLOW.length_bits_le_of_le' (hv a ha).le
    have h2 := bits_pm_le c.1
    simp only [encNat_apply]; omega)
  rw [hl] at h
  refine h.trans ?_
  unfold ΦV
  nlinarith
theorem subEdgeR_shape (c : VC) (regs e : List ℕ) :
    (subEdgeR c regs e).length = c.2.1 ∧ ∀ a ∈ subEdgeR c regs e, a < pm c.1 := by
  unfold subEdgeR
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  exact mS_lt _ _ _
theorem subEdgesR_len (c : VC) (regs : List ℕ) (D : List (List ℕ)) :
    (encList Turing.MultiTapeTM.encNat (D.foldl (fun acc e => subEdgeR c acc e) regs)).length ≤
      (encList Turing.MultiTapeTM.encNat regs).length + 3 * ΦV c := by
  cases D with
  | nil => simp
  | cons e D =>
    rw [List.foldl_cons]
    have h := foldl_inv (fun s : List ℕ => s.length = c.2.1 ∧ ∀ a ∈ s, a < pm c.1)
      (fun acc e => subEdgeR c acc e) D (subEdgeR c regs e) (subEdgeR_shape c regs e)
      (fun s e' _ _ => subEdgeR_shape c s e')
    have := encNL_resid h.1 h.2
    omega
theorem subEdgeR_pl : PL (fun x : VC × List ℕ × List ℕ => ΦV x.1) (fun x => subEdgeR x.1 x.2.1 x.2.2)
    encCSE encNL := by
  have hf : PL (fun q : (VC × List ℕ × List ℕ) × ℕ => ΦV q.1.1)
      (fun q => mS q.1.1.1 (q.1.2.1.getD q.2 0) (PvR q.1.1 q.2 q.1.2.2)) (encPair encCSE Turing.MultiTapeTM.encNat)
      Turing.MultiTapeTM.encNat :=
    PL.mS' (PL.of_LS (ls_cp.comp (LS.fst.comp LS.fst)))
      (PL.of_LS ((IMPL.K2.getD_ls 0).comp ((LS.fst.comp (LS.snd.comp LS.fst)).prod LS.snd)))
      (PvR_pl.comp_le (g := fun q : (VC × List ℕ × List ℕ) × ℕ => (q.1.1, q.2, q.1.2.2))
        (PL.of_LS ((LS.fst.comp LS.fst).prod (LS.snd.prod (LS.snd.comp (LS.snd.comp LS.fst)))))
        (fun q => ΦQ_le_ΦV _))
  have h := PL.mapW (sz := fun x : VC × List ℕ × List ℕ => ΦV x.1) (list := fun x => List.range x.1.2.1)
    (f := fun y v => mS y.1.1 (y.2.1.getD v 0) (PvR y.1 v y.2.2))
    (PL.range' (m := fun x : VC × List ℕ × List ℕ => x.1.2.1) (PL.of_LS (ls_cn.comp LS.fst))
      (fun x => range_le_ΦV x.1)) hf
    ⟨3, fun y => (encNL_resid (c := y.1) (by simp) (fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; exact mS_lt _ _ _)).trans (by omega)⟩
  exact h.congr fun x => rfl
abbrev encCRD : VC × List ℕ × List (List ℕ) ↪ List Bool := encPair encVC (encPair encNL (encList encNL))
theorem subEdgesR_pl : PL (fun x : VC × List ℕ × List (List ℕ) => ΦV x.1)
    (fun x => subEdgesR x.1 x.2.1 x.2.2) encCRD encNL := by
  have hstep : PL (fun q : ((VC × List ℕ × List (List ℕ)) × List ℕ) × List ℕ =>
      (fun x : VC × List ℕ × List (List ℕ) => ΦV x.1) q.1.1)
      (fun q => subEdgeR q.1.1.1 q.1.2 q.2) (encPair (encPair encCRD encNL) encNL) encNL :=
    subEdgeR_pl.comp_le (g := fun q : ((VC × List ℕ × List (List ℕ)) × List ℕ) × List ℕ =>
      (q.1.1.1, q.1.2, q.2)) (PL.of_LS ((LS.fst.comp (LS.fst.comp LS.fst)).prod
        ((LS.snd.comp LS.fst).prod LS.snd))) (fun _ => le_rfl)
  have h := PL.foldW (sz := fun x : VC × List ℕ × List (List ℕ) => ΦV x.1) (encA := encNL)
    (encS := encNL) (list := fun x => x.2.2) (init := fun x => x.2.1)
    (step := fun y acc e => subEdgeR y.1 acc e)
    (PL.of_LS (LS.snd.comp LS.snd)) (PL.of_LS (LS.fst.comp LS.snd)) hstep ⟨3, fun y i _ => by
      have h1 := subEdgesR_len y.1 y.2.1 ((y.2.2).take i)
      have h2 : (encList Turing.MultiTapeTM.encNat y.2.1).length ≤ (encCRD y).length := by
        simp only [encCRD, encNL, length_encPair]; omega
      simp only [encCRD, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
abbrev encCRS : VC × List ℕ × List ℕ ↪ List Bool := encCSE
theorem sumRegsR_pl : PL (fun _ => 0) (fun x : VC × List ℕ × List ℕ => sumRegsR x.1 x.2.1 x.2.2)
    encCSE Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × List ℕ × List ℕ) × ℕ) × ℕ => (fun _ : VC × List ℕ × List ℕ => 0) q.1.1)
      (fun q => mA q.1.1.1.1 q.1.2 (q.1.1.2.1.getD q.2 0))
      (encPair (encPair encCSE Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.mA' (PL.of_LS (ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst)))) (PL.of_LS (LS.snd.comp LS.fst))
      (PL.of_LS ((IMPL.K2.getD_ls 0).comp ((LS.fst.comp (LS.snd.comp (LS.fst.comp LS.fst))).prod
        LS.snd)))
  have h := PL.foldW (sz := fun _ : VC × List ℕ × List ℕ => 0) (encA := Turing.MultiTapeTM.encNat) (encS := Turing.MultiTapeTM.encNat)
    (list := fun x => x.2.2) (init := fun _ => 0)
    (step := fun y acc v => mA y.1.1 acc (y.2.1.getD v 0))
    (PL.of_LS (LS.snd.comp LS.snd)) (PL.const 0) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mA_lt y.1.1 (fun v => y.2.1.getD v 0) ((y.2.2).take i) 0 (pm_pos _))
      have := len_encVC_le_pair (encPair encNL encNL) y
      simp only [encCSE, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
theorem sumQR_pl : PL (fun x : VC × List ℕ × List (List ℕ) => ΦQ x.1)
    (fun x => sumQR x.1 x.2.1 x.2.2) encCRD Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × List ℕ × List (List ℕ)) × ℕ) × List ℕ =>
      (fun x : VC × List ℕ × List (List ℕ) => ΦQ x.1) q.1.1)
      (fun q => mA q.1.1.1.1 q.1.2 (QR q.1.1.1 q.1.1.2.1 q.2))
      (encPair (encPair encCRD Turing.MultiTapeTM.encNat) encNL) Turing.MultiTapeTM.encNat :=
    PL.mA' (PL.of_LS (ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst)))) (PL.of_LS (LS.snd.comp LS.fst))
      (QR_pl.comp_le (g := fun q : ((VC × List ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        (q.1.1.1, q.1.1.2.1, q.2)) (PL.of_LS ((LS.fst.comp (LS.fst.comp LS.fst)).prod
          ((LS.fst.comp (LS.snd.comp (LS.fst.comp LS.fst))).prod LS.snd))) (fun _ => le_rfl))
  have h := PL.foldW (sz := fun x : VC × List ℕ × List (List ℕ) => ΦQ x.1) (encA := encNL)
    (encS := Turing.MultiTapeTM.encNat) (list := fun x => x.2.2) (init := fun _ => 0)
    (step := fun y acc e => mA y.1.1 acc (QR y.1 y.2.1 e))
    (PL.of_LS (LS.snd.comp LS.snd)) (PL.const 0) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mA_lt y.1.1 (fun e => QR y.1 y.2.1 e) ((y.2.2).take i) 0 (pm_pos _))
      have := len_encVC_le_pair (encPair encNL (encList encNL)) y
      simp only [encCRD, encNL] at *
      omega⟩
  exact h.congr fun x => rfl
abbrev VIn : Type := VC × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ)
abbrev encVIn : VIn ↪ List Bool :=
  encPair encVC (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair encNL (encPair encNL (encList encNL)))))
theorem verifyR_pl : PL (fun x : VIn => ΦQ x.1)
    (fun x : VIn => verifyR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encVIn encBool := by
  have hS : LS (fun x : VIn => x.2.2.2.2.1) encVIn encNL :=
    LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
  have hD : LS (fun x : VIn => x.2.2.2.2.2) encVIn (encList encNL) :=
    LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
  have hn : LS (fun x : VIn => x.1.2.1) encVIn Turing.MultiTapeTM.encNat := ls_cn.comp LS.fst
  have h1 : PL (fun x : VIn => ΦQ x.1) (fun x : VIn => VER.wfS x.1.2.1 x.2.2.2.2.1) encVIn encBool :=
    wfS_pl.comp_le (g := fun x : VIn => (x.1.2.1, x.2.2.2.2.1)) (PL.of_LS (hn.prod hS))
      (fun _ => Nat.zero_le _)
  have h2 : PL (fun x : VIn => ΦQ x.1)
      (fun x : VIn => VER.wfProp x.1.2.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encVIn encBool :=
    wfProp_pl.comp_le (g := fun x : VIn => (x.1.2.1, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      (PL.of_LS (hn.prod ((LS.fst.comp LS.snd).prod ((LS.fst.comp (LS.snd.comp LS.snd)).prod
        (hS.prod hD))))) (fun _ => Nat.zero_le _)
  have h3 : PL (fun x : VIn => ΦQ x.1) (fun x : VIn => sumRegsR x.1 x.2.2.2.1 x.2.2.2.2.1) encVIn
      Turing.MultiTapeTM.encNat :=
    sumRegsR_pl.comp_le (g := fun x : VIn => (x.1, x.2.2.2.1, x.2.2.2.2.1))
      (PL.of_LS (LS.fst.prod ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd))).prod hS)))
      (fun _ => Nat.zero_le _)
  have h4 : PL (fun x : VIn => ΦQ x.1) (fun x : VIn => sumQR x.1 x.2.2.2.2.1 x.2.2.2.2.2) encVIn
      Turing.MultiTapeTM.encNat :=
    sumQR_pl.comp_le (g := fun x : VIn => (x.1, x.2.2.2.2.1, x.2.2.2.2.2))
      (PL.of_LS (LS.fst.prod (hS.prod hD))) (fun _ => le_rfl)
  exact (PL.and' (PL.and' h1 h2) (PL.natEq' h3 h4)).congr fun x => rfl
theorem regFold_pl : PL (fun x : VC × ℕ × List (List ℕ) => ΦQ x.1)
    (fun x => x.2.2.foldl (fun acc e => mA x.1.1 acc (PvR x.1 x.2.1 e)) 0)
    (encPair encVC (encPair Turing.MultiTapeTM.encNat (encList encNL))) Turing.MultiTapeTM.encNat := by
  have hstep : PL (fun q : ((VC × ℕ × List (List ℕ)) × ℕ) × List ℕ =>
      (fun x : VC × ℕ × List (List ℕ) => ΦQ x.1) q.1.1)
      (fun q => mA q.1.1.1.1 q.1.2 (PvR q.1.1.1 q.1.1.2.1 q.2))
      (encPair (encPair (encPair encVC (encPair Turing.MultiTapeTM.encNat (encList encNL))) Turing.MultiTapeTM.encNat) encNL) Turing.MultiTapeTM.encNat :=
    PL.mA' (PL.of_LS (ls_cp.comp (LS.fst.comp (LS.fst.comp LS.fst)))) (PL.of_LS (LS.snd.comp LS.fst))
      (PvR_pl.comp_le (g := fun q : ((VC × ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        (q.1.1.1, q.1.1.2.1, q.2)) (PL.of_LS ((LS.fst.comp (LS.fst.comp LS.fst)).prod
          ((LS.fst.comp (LS.snd.comp (LS.fst.comp LS.fst))).prod LS.snd))) (fun _ => le_rfl))
  have h := PL.foldW (sz := fun x : VC × ℕ × List (List ℕ) => ΦQ x.1) (encA := encNL)
    (encS := Turing.MultiTapeTM.encNat) (list := fun x => x.2.2) (init := fun _ => 0)
    (step := fun y acc e => mA y.1.1 acc (PvR y.1 y.2.1 e))
    (PL.of_LS (LS.snd.comp LS.snd)) (PL.const 0) hstep ⟨2, fun y i _ => by
      have := encNat_lt_pm (foldl_mA_lt y.1.1 (fun e => PvR y.1 y.2.1 e) ((y.2.2).take i) 0
        (pm_pos _))
      have := len_encVC_le_pair (encPair Turing.MultiTapeTM.encNat (encList encNL)) y
      simp only [encNL] at *
      omega⟩
  exact h.congr fun x => rfl
theorem regsR_pl : PL (fun x : VC × List (List ℕ) => ΦV x.1) (fun x => regsR x.1 x.2)
    (encPair encVC (encList encNL)) encNL := by
  have hf : PL (fun q : (VC × List (List ℕ)) × ℕ => ΦV q.1.1)
      (fun q => q.1.2.foldl (fun acc e => mA q.1.1.1 acc (PvR q.1.1 q.2 e)) 0)
      (encPair (encPair encVC (encList encNL)) Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    regFold_pl.comp_le (g := fun q : (VC × List (List ℕ)) × ℕ => (q.1.1, q.2, q.1.2))
      (PL.of_LS ((LS.fst.comp LS.fst).prod (LS.snd.prod (LS.snd.comp LS.fst))))
      (fun q => ΦQ_le_ΦV _)
  have h := PL.mapW (sz := fun x : VC × List (List ℕ) => ΦV x.1) (list := fun x => List.range x.1.2.1)
    (f := fun y v => y.2.foldl (fun acc e => mA y.1.1 acc (PvR y.1 v e)) 0)
    (PL.range' (m := fun x : VC × List (List ℕ) => x.1.2.1) (PL.of_LS (ls_cn.comp LS.fst))
      (fun x => range_le_ΦV x.1)) hf
    ⟨3, fun y => (encNL_resid (c := y.1) (by simp) (fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      exact foldl_mA_lt _ _ _ _ (pm_pos _))).trans (by omega)⟩
  exact h.congr fun x => rfl
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.PR
theorem vo_bitLen_ls : LS (fun m : ℕ => m.bits.length) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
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
theorem vo_size_ls : LS (fun m : ℕ => Nat.size m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  vo_bitLen_ls.congr fun m => (Nat.size_eq_bits_len m)
theorem vo_clog_two_eq_size (m : ℕ) : Nat.clog 2 m = Nat.size (m - 1) := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (m - 1); omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (b := 2) (by norm_num) m
    have := Nat.one_le_two_pow (n := Nat.clog 2 m); omega
theorem vo_clog2_ls : LS (fun m : ℕ => Nat.clog 2 m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  (vo_size_ls.comp (LS.sub' LS.id (LS.const 1))).congr fun m => (vo_clog_two_eq_size m).symm
theorem vo_log2_ls : LS (fun m : ℕ => Nat.log 2 m) Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat := by
  refine (LS.sub' vo_size_ls (LS.const 1)).congr fun m => ?_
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
theorem PL.pow_w {γ : Type} (c : ℕ) {sz : γ → ℕ} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : PL sz x encIn Turing.MultiTapeTM.encNat) (hb : ∀ y, x y ≤ sz y) :
    PL sz (fun y => c ^ x y) encIn Turing.MultiTapeTM.encNat :=
  PL.ls (IMPL.LS.powU c) (PL.natToUnary.comp_le hx hb)
theorem ls_min : LS (fun p : ℕ × ℕ => min p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  (LS.ite (LS.le' LS.fst LS.snd) LS.fst LS.snd).congr fun p => by
    simp only [decide_eq_true_eq]; split_ifs with h <;> omega
theorem qv_ls : LS (fun p : ℕ × ℕ => qv p.1 p.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
  (ls_min.comp (LS.fst.prod (LS.add' (LS.const 1) (vo_clog2_ls.comp
    (LS.add' (LS.sub' LS.snd (LS.const 1)) (LS.const 1)))))).congr fun p => rfl
abbrev X4 : Type := ℕ × ℕ × ℕ × List Bool
abbrev enc4 : X4 ↪ List Bool := encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits))
section Params
variable (T : ℕ → ℕ → ℕ)
def PT (x : X4) : ℕ := verP x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)
def tT (x : X4) : ℕ := pTrials x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)
def bT (x : X4) : ℕ := pBits x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)
def ΦPr (x : X4) : ℕ :=
  (x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1) + (tT T x + 1) * (bT T x + (tT T x).bits.length + 2) +
    lenP (PT T x)
def YT (x : X4) : ℕ := VER.Yv x.1 x.2.1 (x.2.2.1 - 1) 1 (64 * T x.1 x.2.2.1)
theorem PT_eq (x : X4) : PT T x = 2 ^ (2 * (Nat.log 2 (YT T x) + 1) + 20) := by
  unfold PT YT verP VER.Pver; rfl
theorem exp_le_ΦPr (x : X4) : 2 * (Nat.log 2 (YT T x) + 1) + 20 ≤ ΦPr T x := by
  have h := lenP_verP x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)
  unfold ΦPr PT
  unfold YT
  omega
variable (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
include hT
theorem YT_ls : LS (fun x : X4 => YT T x) enc4 Turing.MultiTapeTM.encNat := by
  have hTq : LS (fun x : X4 => T x.1 x.2.2.1) enc4 Turing.MultiTapeTM.encNat :=
    hT.comp (LS.fst.prod (LS.fst.comp (LS.snd.comp LS.snd)))
  have hmom : LS (fun x : X4 => VER.momBits x.1 (x.2.2.1 - 1)) enc4 Turing.MultiTapeTM.encNat :=
    LS.add' (LS.add' LS.fst (vo_log2_ls.comp (LS.sub' (LS.fst.comp (LS.snd.comp LS.snd))
      (LS.const 1)))) (LS.const 1)
  exact (LS.add' (LS.mul' (LS.mul' (LS.mul' (LS.const 64) hTq) (LS.const 1))
    (LS.add' (LS.add' (LS.mul' (LS.const 4) hmom) (LS.const 1))
      (LS.mul' (LS.const 2) (LS.fst.comp LS.snd)))) (LS.fst.comp LS.snd)).congr fun x => by
    unfold YT VER.Yv; ring
theorem PT_pl : PL (ΦPr T) (PT T) enc4 Turing.MultiTapeTM.encNat := by
  have he : PL (ΦPr T) (fun x : X4 => 2 * (Nat.log 2 (YT T x) + 1) + 20) enc4 Turing.MultiTapeTM.encNat :=
    PL.of_LS (LS.add' (LS.mul' (LS.const 2) (LS.add' (vo_log2_ls.comp (YT_ls T hT)) (LS.const 1)))
      (LS.const 20))
  exact (PL.pow_w 2 he (exp_le_ΦPr T)).congr fun x => (PT_eq T x).symm
theorem tT_pl : PL (ΦPr T) (tT T) enc4 Turing.MultiTapeTM.encNat :=
  (PL.ls IMPL.PR.primeTrials_ls ((PT_pl T hT).prod (PL.ls IMPL.PR.lenP_ls (PT_pl T hT)))).congr fun x => rfl
theorem bT_pl : PL (ΦPr T) (bT T) enc4 Turing.MultiTapeTM.encNat :=
  (PL.ls IMPL.PR.primeBits_ls (PT_pl T hT)).congr fun x => rfl
def bssT (x : X4) : List (List Bool) :=
  (List.range (tT T x)).map (fun i => sliceB x.2.2.2 (i * bT T x) (bT T x))
theorem bssT_pl : PL (ΦPr T) (bssT T) enc4 (encList Turing.MultiTapeTM.encBits) := by
  have hf : PL (fun q : X4 × ℕ => ΦPr T q.1) (fun q => sliceB q.1.2.2.2 (q.2 * bT T q.1) (bT T q.1))
      (encPair enc4 Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBits :=
    PL.ls sliceB_ls ((PL.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))).prod
      ((PL.natMul' pl2 (lift1 (bT_pl T hT))).prod (lift1 (bT_pl T hT))))
  have h := PL.mapW (sz := ΦPr T) (list := fun x => List.range (tT T x))
    (f := fun y i => sliceB y.2.2.2 (i * bT T y) (bT T y))
    (PL.range' (tT_pl T hT) (fun x => by
      unfold ΦPr
      have := Nat.mul_le_mul_left (tT T x + 1)
        (show (tT T x).bits.length + 1 ≤ bT T x + (tT T x).bits.length + 2 by omega)
      omega)) hf
    ⟨2, fun y => by
      have h1 := length_encList_le Turing.MultiTapeTM.encBits ((List.range (tT T y)).map
        (fun i => sliceB y.2.2.2 (i * bT T y) (bT T y))) (b := bT T y) (fun a ha => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
          simp only [encBits_apply, sliceB, List.length_take]; omega)
      simp only [List.length_map, List.length_range] at h1
      have : tT T y * (2 * bT T y + 1) ≤ 2 * ΦPr T y := by
        unfold ΦPr
        have := Nat.mul_le_mul (show tT T y ≤ tT T y + 1 by omega)
          (show 2 * bT T y + 1 ≤ 2 * (bT T y + (tT T y).bits.length + 2) by omega)
        have e : (tT T y + 1) * (2 * (bT T y + (tT T y).bits.length + 2)) =
            2 * ((tT T y + 1) * (bT T y + (tT T y).bits.length + 2)) := by ring
        omega
      omega⟩
  exact h.congr fun x => rfl
end Params
section Bound
variable (T : ℕ → ℕ → ℕ) (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
include hTb
theorem YT_le (x : X4) :
    YT T x + 1 ≤ (640 * cT + 2) * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) ^ (cT + 1) := by
  set M := (x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1) with hM
  have hn : x.1 + 1 ≤ M := by
    rw [hM, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hr : x.2.1 + 1 ≤ M := by
    rw [hM, Nat.mul_comm (x.1 + 1), Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hk : x.2.2.1 + 1 ≤ M := by
    rw [hM]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnk : (x.1 + 1) * (x.2.2.1 + 1) ≤ M := by
    rw [hM, Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hM1 : 1 ≤ M := by omega
  have hTx : T x.1 x.2.2.1 ≤ cT * M ^ cT :=
    (hTb _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk _))
  have hlog := Nat.log_le_self 2 (x.2.2.1 - 1)
  have hA : 4 * (x.1 + Nat.log 2 (x.2.2.1 - 1) + 1) + 1 + 2 * x.2.1 ≤ 10 * M := by omega
  have hP : M ≤ M ^ (cT + 1) := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ (cT + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have e1 : 64 * T x.1 x.2.2.1 * 1 * (4 * (x.1 + Nat.log 2 (x.2.2.1 - 1) + 1) + 1 + 2 * x.2.1) ≤
      640 * cT * M ^ (cT + 1) := by
    calc 64 * T x.1 x.2.2.1 * 1 * (4 * (x.1 + Nat.log 2 (x.2.2.1 - 1) + 1) + 1 + 2 * x.2.1)
        ≤ 64 * (cT * M ^ cT) * 1 * (10 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hTx) le_rfl) hA
      _ = 640 * cT * M ^ (cT + 1) := by ring
  unfold YT VER.Yv VER.momBits
  have : (640 * cT + 2) * M ^ (cT + 1) = 640 * cT * M ^ (cT + 1) + 2 * M ^ (cT + 1) := by ring
  omega
theorem PT_le (x : X4) :
    PT T x ≤ 2 ^ 22 * (640 * cT + 2) ^ 2 *
      ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) ^ (2 * cT + 2) := by
  have h1 := verP_le x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)
  have h2 := Nat.pow_le_pow_left (YT_le T cT hTb x) 2
  unfold PT
  unfold YT at h2
  calc verP x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) ≤ _ := h1
    _ ≤ 2 ^ 22 * ((640 * cT + 2) * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) ^ (cT + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ h2
    _ = _ := by ring
theorem τPick_poly :
    PolyBounded (fun x : X4 => ΦPr T x + (enc4 x).length) (fun x => IMPL.PR.τPick (PT T x, bssT T x)) := by
  refine PolyBounded.of_forall_le (5 * 2 ^ 22 * (640 * cT + 2) ^ 2) (2 * cT + 3) (fun x => ?_)
  set S := ΦPr T x + (enc4 x).length with hS
  set M := (x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1) with hM
  have hMS : M ≤ S + 1 := by rw [hS]; unfold ΦPr; omega
  have htS : tT T x ≤ S + 1 := by
    rw [hS]; unfold ΦPr
    have := Nat.le_mul_of_pos_right (tT T x + 1) (show 0 < bT T x + (tT T x).bits.length + 2 by omega)
    omega
  have hP0 : 0 < PT T x := by rw [PT_eq]; positivity
  have h1 := IMPL.PR.τPick_le (PT T x) (bssT T x) hP0
  have hlen : (bssT T x).length = tT T x := by simp [bssT]
  rw [hlen] at h1
  have h2 := PT_le T cT hTb x
  have h3 : M ^ (2 * cT + 2) ≤ (S + 1) ^ (2 * cT + 2) := Nat.pow_le_pow_left hMS _
  have h4 : PT T x ≤ 2 ^ 22 * (640 * cT + 2) ^ 2 * (S + 1) ^ (2 * cT + 2) :=
    h2.trans (Nat.mul_le_mul_left _ h3)
  calc IMPL.PR.τPick (PT T x, bssT T x) ≤ PT T x * (4 * tT T x + 1) := by
        rw [show PT T x * (4 * tT T x + 1) = PT T x + tT T x * (4 * PT T x) by ring]; exact h1
    _ ≤ (2 ^ 22 * (640 * cT + 2) ^ 2 * (S + 1) ^ (2 * cT + 2)) * (5 * (S + 1)) :=
        Nat.mul_le_mul h4 (by omega)
    _ = 5 * 2 ^ 22 * (640 * cT + 2) ^ 2 * (S + 1) ^ (2 * cT + 3) := by ring
end Bound
section Prime
variable (T : ℕ → ℕ → ℕ) (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
  (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
include hT hTb
theorem orcPrime_pl : PL (ΦPr T) (fun x : X4 => orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2)
    enc4 Turing.MultiTapeTM.encNat :=
  (PL.compTP IMPL.PR.pickPrimeL_tp ((PT_pl T hT).prod (bssT_pl T hT)) (τPick_poly T cT hTb)).congr
    fun x => (orcPrime_eq' _ _ _ _ _).symm
omit hTb in
theorem nPrimeCoins_pl : PL (ΦPr T) (fun x : X4 => nPrimeCoins x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1))
    enc4 Turing.MultiTapeTM.encNat :=
  (PL.natMul' (tT_pl T hT) (bT_pl T hT)).congr fun x => rfl
omit hTb in
theorem parBits_pl : PL (ΦPr T) (fun x : X4 => parBits x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1)) enc4 Turing.MultiTapeTM.encNat :=
  (PL.ls IMPL.PR.lenP_ls (PT_pl T hT)).congr fun x => rfl
theorem ctxOf_pl : PL (ΦPr T) (fun x : X4 => ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) enc4
    encVC :=
  ((orcPrime_pl T hT cT hTb).prod ((PL.of_LS LS.fst).prod
    ((PL.of_LS (qv_ls.comp ((LS.fst.comp LS.snd).prod (LS.fst.comp (LS.snd.comp LS.snd))))).prod
      ((nPrimeCoins_pl T hT).prod ((parBits_pl T hT).prod
        (PL.of_LS (LS.snd.comp (LS.snd.comp LS.snd)))))))).congr fun x => rfl
end Prime
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
theorem verRegsR_pl : PL (fun x : VC × ℕ × List ℕ => ΦV x.1) (fun x => verRegsR x.1 x.2.1 x.2.2)
    encCTE encNL := by
  have hf : PL (fun q : (VC × ℕ × List ℕ) × ℕ => ΦV q.1.1)
      (fun q => q.1.2.2.getD (q.1.2.1 + q.2) 0 % pm q.1.1.1) (encPair encCTE Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat :=
    PL.of_LS (LS.mod' ((IMPL.K2.getD_ls 0).comp ((LS.snd.comp (LS.snd.comp LS.fst)).prod
      (LS.add' (LS.fst.comp (LS.snd.comp LS.fst)) LS.snd))) (ls_pm.comp (ls_cp.comp (LS.fst.comp LS.fst))))
  have h := PL.mapW (sz := fun x : VC × ℕ × List ℕ => ΦV x.1) (list := fun x => List.range x.1.2.1)
    (f := fun y v => y.2.2.getD (y.2.1 + v) 0 % pm y.1.1)
    (PL.range' (m := fun x : VC × ℕ × List ℕ => x.1.2.1) (PL.of_LS (ls_cn.comp LS.fst))
      (fun x => range_le_ΦV x.1)) hf
    ⟨3, fun y => (encNL_resid (c := y.1) (by simp) (fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha; exact Nat.mod_lt _ (pm_pos _))).trans (by omega)⟩
  exact h.congr fun x => rfl
section Gen
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem verCheckR_C {c : Y → VC} {r K nS : Y → ℕ} {vals S : Y → List ℕ} {D L : Y → List (List ℕ)}
    (hc : PL sz c encY encVC) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hK : PL sz K encY Turing.MultiTapeTM.encNat)
    (hnS : PL sz nS encY Turing.MultiTapeTM.encNat) (hvals : PL sz vals encY encNL) (hD : PL sz D encY (encList encNL))
    (hS : PL sz S encY encNL) (hL : PL sz L encY (encList encNL)) (hb : ∀ y, ΦV (c y) ≤ sz y) :
    PL sz (fun y => verCheckR (c y) (r y) (K y) (nS y) (vals y) (D y) (S y) (L y)) encY encBool := by
  have hreg : PL sz (fun y => verRegsR (c y) (nS y) (vals y)) encY encNL :=
    verRegsR_pl.comp_le (g := fun y => (c y, nS y, vals y)) (hc.prod (hnS.prod hvals)) hb
  have hsub : PL sz (fun y => subEdgesR (c y) (verRegsR (c y) (nS y) (vals y)) (D y)) encY encNL :=
    subEdgesR_pl.comp_le (g := fun y => (c y, verRegsR (c y) (nS y) (vals y), D y))
      (hc.prod (hreg.prod hD)) hb
  exact (verifyR_pl.comp_le
    (g := fun y => (c y, r y, K y, subEdgesR (c y) (verRegsR (c y) (nS y) (vals y)) (D y), S y, L y))
    (hc.prod (hr.prod (hK.prod (hsub.prod (hS.prod hL))))) (fun y => (ΦQ_le_ΦV _).trans (hb y))).congr
    fun _ => rfl
end Gen
theorem range_le_ΦG (n r k : ℕ) : (n + 1) * (n.bits.length + 1) ≤ ΦG n r k := by
  unfold ΦG; omega
abbrev QIn : Type := ℕ × ℕ × ℕ × List Bool × List ℕ × List (List ℕ) × List ℕ
abbrev encQIn : QIn ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encBits (encPair encNL
    (encPair (encList encNL) encNL)))))
def q4 (x : QIn) : X4 := (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
theorem q4_ls : LS q4 encQIn enc4 :=
  LS.fst.prod ((LS.fst.comp LS.snd).prod ((LS.fst.comp (LS.snd.comp LS.snd)).prod
    (LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd)))))
def ΦQry (T : ℕ → ℕ → ℕ) (C₁ c₁ C₂ c₂ : ℕ) (x : QIn) : ℕ :=
  ΦPr T (q4 x) + ΦV (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1) + ΦG x.1 x.2.1 x.2.2.1 +
    ψ C₁ c₁ ((x.1 + 1) * (x.2.1 + 1)) + ψ C₂ c₂ ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 - 1 + 1))
section Query
variable (T : ℕ → ℕ → ℕ) (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat)
  (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
  {C₁ c₁ C₂ c₂ : ℕ} (hfcv : FcvCert C₁ c₁) (hfcd : FcdCert C₂ c₂)
include hT hTb hfcv hfcd
theorem orcQueryR_pl : PL (ΦQry T C₁ c₁ C₂ c₂)
    (fun x : QIn => orcQueryR x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2) encQIn (encOption (encList (encList Turing.MultiTapeTM.encNat))) := by
  have hn : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.1) encQIn Turing.MultiTapeTM.encNat := PL.of_LS LS.fst
  have hr : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.1) encQIn Turing.MultiTapeTM.encNat := PL.of_LS (LS.fst.comp LS.snd)
  have hk : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.2.1) encQIn Turing.MultiTapeTM.encNat :=
    PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
  have hvals : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.2.2.2.1) encQIn encNL :=
    PL.of_LS (LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))))
  have hD : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.2.2.2.2.1) encQIn (encList encNL) :=
    PL.of_LS (LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))))
  have hS : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.2.2.2.2.2) encQIn encNL :=
    PL.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))))
  have hbG : ∀ x : QIn, ΦG x.1 x.2.1 x.2.2.1 ≤ ΦQry T C₁ c₁ C₂ c₂ x := fun x => by
    unfold ΦQry; omega
  have hb1 : ∀ x : QIn, ψ C₁ c₁ ((x.1 + 1) * (x.2.1 + 1)) ≤ ΦQry T C₁ c₁ C₂ c₂ x := fun x => by
    unfold ΦQry; omega
  have hctx : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
      encQIn encVC :=
    (ctxOf_pl T hT cT hTb).comp_le (g := q4) (PL.of_LS q4_ls) (fun x => by unfold ΦQry; omega)
  have hSc : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => canonS x.1 x.2.2.2.2.2.2) encQIn encNL :=
    canonS_C hn (fun x => (range_le_ΦG _ _ _).trans (hbG x)) hS
  have hTs : PL (ΦQry T C₁ c₁ C₂ c₂)
      (fun x : QIn => TsB x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 (canonS x.1 x.2.2.2.2.2.2))
      encQIn (encList eB) :=
    TsB_C hn hr hk hbG hfcv hb1 hvals hD hSc
  have hk1 : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => x.2.2.1 - 1) encQIn Turing.MultiTapeTM.encNat :=
    PL.natSub' hk (PL.const 1)
  have hF : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn =>
      fcdB (x.1, x.2.1, x.2.2.1 - 1, TsB x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        (canonS x.1 x.2.2.2.2.2.2), canonS x.1 x.2.2.2.2.2.2))
      encQIn (encOption (encList (encList Turing.MultiTapeTM.encNat))) :=
    hfcd.comp_le (g := fun x : QIn => (x.1, x.2.1, x.2.2.1 - 1, TsB x.1 x.2.1 x.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 (canonS x.1 x.2.2.2.2.2.2), canonS x.1 x.2.2.2.2.2.2))
      (hn.prod (hr.prod (hk1.prod (hTs.prod hSc)))) (fun x => by unfold ΦQry; dsimp only; omega)
  have hnS : PL (ΦQry T C₁ c₁ C₂ c₂) (fun x : QIn => nSyn x.1 x.2.1 x.2.2.1) encQIn Turing.MultiTapeTM.encNat :=
    (PL.natMul' (PL.natMul' hn (PL.natMul' (PL.const 2) hk1)) (Fd_C hn hr hbG)).congr fun _ => rfl
  have hchk := verCheckR_C hctx hr hk1 hnS hvals hD hSc (PL.getD' [] hF)
    (fun x => by unfold ΦQry; omega)
  exact (PL.ite (PL.and' (PL.isSome' hF) hchk) hF (PL.const none)).congr fun x => rfl
theorem orcQuery_pl : PL (ΦQry T C₁ c₁ C₂ c₂)
    (fun x : QIn => orcQuery x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2) encQIn (encOption (encList (encList Turing.MultiTapeTM.encNat))) :=
  (orcQueryR_pl T hT cT hTb hfcv hfcd).congr fun x => (orcQuery_eq _ _ _ _ _ _ _ _).symm
end Query
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open HypRecov.ORC HypRecov.GF HypRecov.SYN HypRecov.PR
section Lib
variable {X : Type} (m : X → ℕ)
def Lg (g : X → ℕ) : Prop := ∃ K e : ℕ, ∀ x, g x ≤ K * (Nat.size (m x) + 1) ^ e
def Ln (f : X → ℕ) : Prop := ∃ K e : ℕ, ∀ x, f x ≤ K * (m x + 1) * (Nat.size (m x) + 1) ^ e
def Pp (g : X → ℕ) : Prop := ∃ K a : ℕ, ∀ x, g x ≤ K * (m x + 1) ^ a
variable {m}
theorem pw_mono {s a b : ℕ} (h : a ≤ b) : (s + 1) ^ a ≤ (s + 1) ^ b := Nat.pow_le_pow_right (by omega) h
theorem size_le_self' (y : ℕ) : Nat.size y ≤ y := Nat.size_le.2 y.lt_two_pow_self
theorem log_le_size (y : ℕ) : Nat.log 2 y ≤ Nat.size y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact (Nat.lt_size.2 (Nat.pow_log_le_self 2 hy.ne')).le
theorem size_le_poly {y K a M : ℕ} (h : y ≤ K * (M + 1) ^ a) :
    Nat.size y ≤ (Nat.size K + a) * (Nat.size M + 1) := by
  have hM : M + 1 < 2 ^ (Nat.size M + 1) := by
    have := Nat.lt_size_self M; rw [pow_succ]; omega
  have hK : K < 2 ^ Nat.size K := Nat.lt_size_self K
  have h1 : (M + 1) ^ a ≤ (2 ^ (Nat.size M + 1)) ^ a := Nat.pow_le_pow_left hM.le a
  have hP : 0 < (M + 1) ^ a := by positivity
  have h2 : y < 2 ^ Nat.size K * (2 ^ (Nat.size M + 1)) ^ a := by
    calc y ≤ K * (M + 1) ^ a := h
      _ < 2 ^ Nat.size K * (M + 1) ^ a := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [← pow_mul, ← pow_add] at h2
  have h3 := Nat.size_le.2 h2
  have e : (Nat.size K + a) * (Nat.size M + 1) = Nat.size K * (Nat.size M + 1) + (Nat.size M + 1) * a := by
    ring
  have := Nat.le_mul_of_pos_right (Nat.size K) (show 0 < Nat.size M + 1 by omega)
  omega
theorem Lg.mono {f g : X → ℕ} (hg : Lg m g) (h : ∀ x, f x ≤ g x) : Lg m f :=
  let ⟨K, e, hK⟩ := hg; ⟨K, e, fun x => (h x).trans (hK x)⟩
theorem Lg.const (c : ℕ) : Lg m (fun _ => c) := ⟨c, 0, fun x => by simp⟩
theorem Lg.add {f g : X → ℕ} (hf : Lg m f) (hg : Lg m g) : Lg m (fun x => f x + g x) := by
  obtain ⟨K1, e1, h1⟩ := hf; obtain ⟨K2, e2, h2⟩ := hg
  refine ⟨K1 + K2, e1 + e2, fun x => ?_⟩
  have a1 := pw_mono (s := Nat.size (m x)) (show e1 ≤ e1 + e2 by omega)
  have a2 := pw_mono (s := Nat.size (m x)) (show e2 ≤ e1 + e2 by omega)
  calc f x + g x ≤ K1 * (Nat.size (m x) + 1) ^ e1 + K2 * (Nat.size (m x) + 1) ^ e2 :=
        Nat.add_le_add (h1 x) (h2 x)
    _ ≤ K1 * (Nat.size (m x) + 1) ^ (e1 + e2) + K2 * (Nat.size (m x) + 1) ^ (e1 + e2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = _ := by ring
theorem Lg.mul {f g : X → ℕ} (hf : Lg m f) (hg : Lg m g) : Lg m (fun x => f x * g x) := by
  obtain ⟨K1, e1, h1⟩ := hf; obtain ⟨K2, e2, h2⟩ := hg
  exact ⟨K1 * K2, e1 + e2, fun x => (Nat.mul_le_mul (h1 x) (h2 x)).trans (le_of_eq (by ring))⟩
theorem Lg.size_of_le {g : X → ℕ} (h : ∀ x, g x ≤ m x) : Lg m (fun x => Nat.size (g x)) :=
  ⟨1, 1, fun x => by have := Nat.size_le_size (h x); simp; omega⟩
theorem Pp.mono {f g : X → ℕ} (hg : Pp m g) (h : ∀ x, f x ≤ g x) : Pp m f :=
  let ⟨K, e, hK⟩ := hg; ⟨K, e, fun x => (h x).trans (hK x)⟩
theorem Lg.size {g : X → ℕ} (hg : Pp m g) : Lg m (fun x => Nat.size (g x)) :=
  let ⟨K, a, h⟩ := hg
  ⟨Nat.size K + a, 1, fun x => by have := size_le_poly (h x); simpa using this⟩
theorem Lg.log {g : X → ℕ} (hg : Pp m g) : Lg m (fun x => Nat.log 2 (g x)) :=
  (Lg.size hg).mono fun x => log_le_size _
theorem Pp.of_Lg {g : X → ℕ} (hg : Lg m g) : Pp m g := by
  obtain ⟨K, e, h⟩ := hg
  refine ⟨K, e, fun x => (h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  have := size_le_self' (m x); omega
theorem Ln.mono {f g : X → ℕ} (hg : Ln m g) (h : ∀ x, f x ≤ g x) : Ln m f :=
  let ⟨K, e, hK⟩ := hg; ⟨K, e, fun x => (h x).trans (hK x)⟩
theorem Ln.lin {f : X → ℕ} (c : ℕ) (h : ∀ x, f x ≤ c * (m x + 1)) : Ln m f :=
  ⟨c, 0, fun x => by simpa using h x⟩
theorem Ln.add {f g : X → ℕ} (hf : Ln m f) (hg : Ln m g) : Ln m (fun x => f x + g x) := by
  obtain ⟨K1, e1, h1⟩ := hf; obtain ⟨K2, e2, h2⟩ := hg
  refine ⟨K1 + K2, e1 + e2, fun x => ?_⟩
  have a1 := pw_mono (s := Nat.size (m x)) (show e1 ≤ e1 + e2 by omega)
  have a2 := pw_mono (s := Nat.size (m x)) (show e2 ≤ e1 + e2 by omega)
  calc f x + g x ≤ K1 * (m x + 1) * (Nat.size (m x) + 1) ^ e1 +
        K2 * (m x + 1) * (Nat.size (m x) + 1) ^ e2 := Nat.add_le_add (h1 x) (h2 x)
    _ ≤ K1 * (m x + 1) * (Nat.size (m x) + 1) ^ (e1 + e2) +
        K2 * (m x + 1) * (Nat.size (m x) + 1) ^ (e1 + e2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = _ := by ring
theorem Ln.mul_Lg {f g : X → ℕ} (hf : Ln m f) (hg : Lg m g) : Ln m (fun x => f x * g x) := by
  obtain ⟨K1, e1, h1⟩ := hf; obtain ⟨K2, e2, h2⟩ := hg
  exact ⟨K1 * K2, e1 + e2, fun x => (Nat.mul_le_mul (h1 x) (h2 x)).trans (le_of_eq (by ring))⟩
theorem Ln.of_Lg {g : X → ℕ} (hg : Lg m g) : Ln m g := by
  obtain ⟨K, e, h⟩ := hg
  refine ⟨K, e, fun x => (h x).trans ?_⟩
  rw [Nat.mul_assoc K]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
theorem Pp.of_Ln {g : X → ℕ} (hg : Ln m g) : Pp m g := by
  obtain ⟨K, e, h⟩ := hg
  refine ⟨K, e + 1, fun x => (h x).trans ?_⟩
  have hs : Nat.size (m x) + 1 ≤ m x + 1 := by have := size_le_self' (m x); omega
  calc K * (m x + 1) * (Nat.size (m x) + 1) ^ e ≤ K * (m x + 1) * (m x + 1) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = K * (m x + 1) ^ (e + 1) := by ring
theorem Ln.comp {Z : Type} {f : X → ℕ} (hf : Ln m f) (g : Z → X) : Ln (fun z => m (g z)) (fun z => f (g z)) :=
  let ⟨K, e, h⟩ := hf; ⟨K, e, fun z => h (g z)⟩
theorem Ln.shape {f : X → ℕ} (hf : Ln m f) (hm : ∀ x, 1 ≤ m x) :
    ∃ C c : ℕ, ∀ x, f x ≤ C * m x * (Nat.size (m x) + 1) ^ c := by
  obtain ⟨K, e, h⟩ := hf
  refine ⟨2 * K, e, fun x => (h x).trans ?_⟩
  have := hm x
  have e1 : K * (m x + 1) ≤ 2 * K * m x := by nlinarith
  exact Nat.mul_le_mul_right _ e1
end Lib
def mm (n r k : ℕ) : ℕ := (n + 1) * (r + 1) * (k + 1)
theorem one_le_mm (n r k : ℕ) : 1 ≤ mm n r k := by
  unfold mm; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
theorem mm_ge (n r k : ℕ) : n + 1 ≤ mm n r k ∧ r + 1 ≤ mm n r k ∧ k + 1 ≤ mm n r k ∧
    (n + 1) * (r + 1) ≤ mm n r k ∧ (r + 1) * (k + 1) ≤ mm n r k := by
  unfold mm
  have a : 1 ≤ n + 1 := by omega
  have b : 1 ≤ r + 1 := by omega
  have c : 1 ≤ k + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul a b, Nat.mul_le_mul b c]
abbrev m4 (x : X4) : ℕ := mm x.1 x.2.1 x.2.2.1
section Bounds
variable (T : ℕ → ℕ → ℕ) (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
include hTb
theorem PT_Pp : Pp m4 (PT T) :=
  ⟨2 ^ 22 * (640 * cT + 2) ^ 2, 2 * cT + 2, fun x => (PT_le T cT hTb x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [m4, mm]; omega) _))⟩
theorem lenPT_Lg : Lg m4 (fun x => lenP (PT T x)) :=
  ((Lg.log (m := m4) (g := fun x => 4 * PT T x)
    (let ⟨K, a, h⟩ := PT_Pp T cT hTb; ⟨4 * K, a, fun x => by
      have := h x; show 4 * PT T x ≤ 4 * K * _; rw [Nat.mul_assoc]; omega⟩)).add
    (Lg.const 1)).mono fun x => le_rfl
theorem bT_Lg : Lg m4 (bT T) :=
  ((Lg.log (m := m4) (g := fun x => 3 * PT T x)
    (let ⟨K, a, h⟩ := PT_Pp T cT hTb; ⟨3 * K, a, fun x => by
      have := h x; show 3 * PT T x ≤ 3 * K * _; rw [Nat.mul_assoc]; omega⟩)).add
    (Lg.const 1)).mono fun x => le_rfl
theorem tT_Lg : Lg m4 (tT T) :=
  (((Lg.const 6).mul (lenPT_Lg T cT hTb)).mul (lenPT_Lg T cT hTb)).mono fun x => le_rfl
theorem ΦPr_Ln : Ln m4 (ΦPr T) := by
  have h1 : Ln m4 (fun x => (tT T x + 1) * (bT T x + (tT T x).bits.length + 2)) :=
    Ln.of_Lg (((tT_Lg T cT hTb).add (Lg.const 1)).mul (((bT_Lg T cT hTb).add
      ((Lg.size (Pp.of_Lg (tT_Lg T cT hTb))).mono fun x => by rw [Nat.size_eq_bits_len])).add
      (Lg.const 2)))
  exact ((Ln.lin (f := fun x : X4 => m4 x) 1 (fun x => by omega)).add (h1.add (Ln.of_Lg (lenPT_Lg T cT hTb)))).mono
    fun x => by unfold ΦPr; simp only [m4, mm]; omega
theorem ΦVctx_Ln : Ln m4 (fun x => ΦV (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2)) := by
  have hq : ∀ x : X4, qv x.2.1 x.2.2.1 ≤ x.2.1 := fun x => VER.qOf_le _ _
  have hp : Pp m4 (fun x => orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) :=
    let ⟨K, a, h⟩ := PT_Pp T cT hTb
    ⟨4 * K, a, fun x => by
      have := orcPrime_lt x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2
      have := h x; unfold PT at this
      show orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2 ≤ 4 * K * _; rw [Nat.mul_assoc]; omega⟩
  have h1 : Ln m4 (fun x => x.1 + qv x.2.1 x.2.2.1 + 1) :=
    Ln.lin 2 fun x => by have := hq x; have := mm_ge x.1 x.2.1 x.2.2.1; simp only [m4] at *; omega
  have h2 : Lg m4 (fun x => Nat.size (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) +
      Nat.size x.1 + Nat.size (qv x.2.1 x.2.2.1) + 3) :=
    (((Lg.size hp).add (Lg.size_of_le fun x => by
      have := mm_ge x.1 x.2.1 x.2.2.1; simp only [m4] at *; omega)).add
      (Lg.size_of_le fun x => by
      have := hq x; have := mm_ge x.1 x.2.1 x.2.2.1; simp only [m4] at *; omega)).add (Lg.const 3)
  exact (h1.mul_Lg h2).mono fun x => by
    unfold ΦV ctxOf ctxP; simp only [Nat.size_eq_bits_len]; exact le_rfl
end Bounds
theorem ΦG_Ln : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => ΦG x.1 x.2.1 x.2.2) := by
  have hm := fun x : ℕ × ℕ × ℕ => mm_ge x.1 x.2.1 x.2.2
  have hS : ∀ x : ℕ × ℕ × ℕ, Fd x.1 x.2.1 ≤ 36 * (Nat.size (mm x.1 x.2.1 x.2.2) + 1) * (x.2.1 + 1) :=
    fun x => SYN.dB_le_size x.2.1 (show x.1 ≤ mm x.1 x.2.1 x.2.2 by have := hm x; omega)
  have hF : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => Fd x.1 x.2.1) :=
    ⟨36, 1, fun x => by
      have h1 := hS x; have h2 := (hm x).2.1
      calc Fd x.1 x.2.1 ≤ 36 * (Nat.size (mm x.1 x.2.1 x.2.2) + 1) * (x.2.1 + 1) := h1
        _ ≤ 36 * (Nat.size (mm x.1 x.2.1 x.2.2) + 1) * (mm x.1 x.2.1 x.2.2 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring⟩
  have hFs : Lg (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => Nat.size (Fd x.1 x.2.1)) :=
    Lg.size (Pp.of_Ln hF)
  have t1 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => (x.1 + 1) * (Nat.size x.1 + 1)) :=
    (Ln.lin 1 fun x => by have := hm x; omega).mul_Lg
      ((Lg.size_of_le fun x => by have := hm x; omega).add (Lg.const 1))
  have t2 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2)
      (fun x => (2 * x.2.2 + 1) * (Nat.size (2 * x.2.2) + 1)) :=
    (Ln.lin 2 fun x => by have := hm x; omega).mul_Lg
      ((Lg.size (⟨2, 1, fun x => by have := hm x; simp; omega⟩ :
        Pp (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => 2 * x.2.2))).add (Lg.const 1))
  have t3 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2)
      (fun x => (Fd x.1 x.2.1 + 1) * (Nat.size (Fd x.1 x.2.1) + 1)) :=
    (hF.add (Ln.lin 1 fun x => by omega)).mul_Lg (hFs.add (Lg.const 1))
  have t4 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2)
      (fun x => (2 * x.2.2 + 1) * (6 * Fd x.1 x.2.1 + 1)) :=
    ⟨651, 1, fun x => by
      show (2 * x.2.2 + 1) * (6 * Fd x.1 x.2.1 + 1) ≤
        651 * (mm x.1 x.2.1 x.2.2 + 1) * (Nat.size (mm x.1 x.2.1 x.2.2) + 1) ^ 1
      have h1 := hS x; have h2 := (hm x).2.2.2.2
      have hS1 : 1 ≤ Nat.size (mm x.1 x.2.1 x.2.2) + 1 := by omega
      rw [pow_one]
      generalize Nat.size (mm x.1 x.2.1 x.2.2) + 1 = S at h1 hS1 ⊢
      generalize mm x.1 x.2.1 x.2.2 = M at h2 ⊢
      have e1 : 6 * Fd x.1 x.2.1 + 1 ≤ 217 * S * (x.2.1 + 1) := by
        have : 1 ≤ S * (x.2.1 + 1) := Nat.mul_pos hS1 (by omega)
        nlinarith
      have e2 : (2 * x.2.2 + 1) * (6 * Fd x.1 x.2.1 + 1) ≤ (2 * (x.2.2 + 1)) * (217 * S * (x.2.1 + 1)) :=
        Nat.mul_le_mul (by omega) e1
      have e3 : (2 * (x.2.2 + 1)) * (217 * S * (x.2.1 + 1)) = 434 * ((x.2.1 + 1) * (x.2.2 + 1)) * S := by
        ring
      have e4 : 434 * ((x.2.1 + 1) * (x.2.2 + 1)) * S ≤ 651 * (M + 1) * S :=
        Nat.mul_le_mul_right _ (by omega)
      omega⟩
  have t5 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => wG (SYN.levB x.1 x.2.1)) :=
    ((Ln.lin (f := fun _ : ℕ × ℕ × ℕ => 1) 1 (fun _ => by omega)).add (hF.add (hF.add hF))).mono fun x => by
      have e : wG (SYN.levB x.1 x.2.1) = 3 * Fd x.1 x.2.1 + 1 := rfl
      have := one_le_mm x.1 x.2.1 x.2.2; omega
  have t6 : Ln (fun x : ℕ × ℕ × ℕ => mm x.1 x.2.1 x.2.2) (fun x => x.2.1) :=
    Ln.lin 1 fun x => by have := hm x; omega
  exact (((((t1.add t2).add t3).add t4).add hF).add (t5.add t6)).mono fun x => by
    unfold ΦG; simp only [Nat.size_eq_bits_len]; omega
theorem ψ_Ln {X : Type} {m w : X → ℕ} (C c : ℕ) (h : ∀ x, w x ≤ m x) : Ln m (fun x => ψ C c (w x)) :=
  ⟨C, c, fun x => by
    unfold ψ
    have h1 := Nat.size_le_size (h x)
    calc C * w x * (Nat.size (w x) + 1) ^ c ≤ C * (m x + 1) * (Nat.size (m x) + 1) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := h x; omega)) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := rfl⟩
theorem ΦQry_Ln (T : ℕ → ℕ → ℕ) (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
    (C₁ c₁ C₂ c₂ : ℕ) :
    Ln (fun x : QIn => mm x.1 x.2.1 x.2.2.1) (ΦQry T C₁ c₁ C₂ c₂) := by
  have h1 := (ΦPr_Ln T cT hTb).comp q4
  have h2 := (ΦVctx_Ln T cT hTb).comp q4
  have h3 := ΦG_Ln.comp (fun x : QIn => (x.1, x.2.1, x.2.2.1))
  have h4 : Ln (fun x : QIn => mm x.1 x.2.1 x.2.2.1) (fun x => ψ C₁ c₁ ((x.1 + 1) * (x.2.1 + 1))) :=
    ψ_Ln C₁ c₁ fun x => (mm_ge x.1 x.2.1 x.2.2.1).2.2.2.1
  have h5 : Ln (fun x : QIn => mm x.1 x.2.1 x.2.2.1)
      (fun x => ψ C₂ c₂ ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 - 1 + 1))) :=
    ψ_Ln C₂ c₂ fun x => by unfold mm; exact Nat.mul_le_mul_left _ (by omega)
  exact ((((h1.add h2).add h3).add h4).add h5).mono fun x => by unfold ΦQry; exact le_rfl
theorem ΦQry_shape (T : ℕ → ℕ → ℕ) (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
    (C₁ c₁ C₂ c₂ : ℕ) : ∃ C c : ℕ, ∀ x : QIn,
      ΦQry T C₁ c₁ C₂ c₂ x ≤ C * mm x.1 x.2.1 x.2.2.1 * (Nat.size (mm x.1 x.2.1 x.2.2.1) + 1) ^ c :=
  (ΦQry_Ln T cT hTb C₁ c₁ C₂ c₂).shape fun x => one_le_mm _ _ _
end HypRecov.IMPL.VO

end


