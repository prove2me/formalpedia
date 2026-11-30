-- Prove2me | Definitions.hex_9d.hex_8b.Def_HRC_IMPL16
-- name    : HRC_IMPL16
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:19.415882+00:00
-- url     : https://prove2.me/theorems/9d8bd1a1-e457-578f-8f2d-f900d3b0d9ec
-- title:
--   Hypergraph recovery library, part IMPL16 (IMPL)
-- statement:
--   Part `HRC_IMPL16` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.TOPC.CInit`: IMPL-TOPC / CInit — helpers for `initT`: coins, blocks, pad
--
--   - `Solutions.IMPL.TOPC.CInit2`: IMPL-TOPC / CInit2 — the certificate of `initT` (intrinsic size `ΨT C₀ c₀ + phiT C c`)
--
--   - `Solutions.IMPL.TOPC.Final`: IMPL-TOPC / Final — the five (patched) machine certificates from the component hypotheses
--
--   - `Solutions.IMPL.FC.Final`: IMPL-FC / Final — component certificates of the guarded core run `TOP.coreSkG`
--
--   - `Solutions.IMPL.FRAG.Orc2`: IMPL-FRAG / Orc2 — guarded `orcG` in FC's `CertG` shape
--
--   - `Solutions.IMPL.FC.FinalFRAG`: IMPL-FC / FinalFRAG — `compCerts_coreSkG` with IMPL-FRAG's guarded oracle certificate plugged in
--
--   It builds on the parts `HRC_IMPL15`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_88.hex_ff.Def_HRC_IMPL15

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
theorem length_lt_encCoins (l : List ℕ) : l.length < (encCoins l).length := by
  show l.length < (encCoinsF l).length
  induction l with
  | nil => simp [encCoinsF]
  | cons x l ih => simp [encCoinsF] at ih ⊢; omega
theorem setElemsF_encCoins (l : List ℕ) : setElemsF (encCoins l).length (encCoins l) = l := by
  have hl := length_lt_encCoins l
  have e : encCoins l = l.flatMap (fun x => true :: frame x.bits) ++ false :: [] := rfl
  rw [e] at hl ⊢
  exact setElemsF_eq l _ hl []
theorem ls_coins : LS (fun l : List ℕ => l) encCoins (encList tNat) :=
  (LS.of_encIn_eq ls_setElemsSelf (fun l => encCoins l) (fun _ => rfl)).congr setElemsF_encCoins
theorem ls_coinBits : LS (fun l : List ℕ => l.map fun x => decide (x = 1)) encCoins tBits :=
  ls_listToBits.comp (LS.map (LS.eq' LS.id (LS.const 1)) ls_coins)
theorem length_le_encCoins (l : List ℕ) : l.length ≤ (encCoins l).length := by
  show l.length ≤ (encCoinsF l).length
  induction l with
  | nil => simp [encCoinsF]
  | cons x l ih => simp [encCoinsF] at ih ⊢; omega
theorem length_blk (B t : ℕ) (l : List Bool) : (HypRecov.TOP.blk B t l).length = min B (l.length - t * B) := by
  simp [HypRecov.TOP.blk]
theorem sum_length_blk (B : ℕ) (l : List Bool) : ∀ T : ℕ,
    ((List.range T).map fun t => (HypRecov.TOP.blk B t l).length).sum = min (T * B) l.length
  | 0 => by simp
  | T + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_length_blk B l T]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_blk]
    rw [Nat.succ_mul]
    omega
theorem ls_blk : LS (fun p : ℕ × ℕ × List Bool => HypRecov.TOP.blk p.1 p.2.1 p.2.2) (encPair tNat (encPair tNat tBits))
    tBits :=
  (ls_bitsTakeN.comp ((ls_bitsDropN.comp ((LS.snd.comp LS.snd).prod
    (LS.mul' (LS.fst.comp LS.snd) LS.fst))).prod LS.fst)).congr fun p => rfl
theorem length_encParams (n r k m : ℕ) : (encParams n r k m).length =
    (2 * n.bits.length + 1) + (2 * r.bits.length + 1) + (2 * k.bits.length + 1) +
      (2 * m.bits.length + 1) := by
  rw [encParams_eq]; simp; omega
theorem ls_phiP (C c : ℕ) : LS (fun a : ℕ × ℕ × ℕ × ℕ => phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2)
    (encPair tNat (encPair tNat (encPair tNat tNat))) tNat := by
  have hb : ∀ {f : ℕ × ℕ × ℕ × ℕ → ℕ}, LS f (encPair tNat (encPair tNat (encPair tNat tNat))) tNat →
      LS (fun a => 2 * (f a).bits.length + 1) (encPair tNat (encPair tNat (encPair tNat tNat))) tNat :=
    fun hf => LS.add' (LS.mul' (LS.const 2) (LS_length.comp (LS.bits.comp hf))) (LS.const 1)
  have hL : LS (fun a : ℕ × ℕ × ℕ × ℕ => (encParams a.1 a.2.1 a.2.2.1 a.2.2.2).length)
      (encPair tNat (encPair tNat (encPair tNat tNat))) tNat :=
    (LS.add' (LS.add' (LS.add' (hb LS.fst) (hb (LS.fst.comp LS.snd)))
      (hb (LS.fst.comp (LS.snd.comp LS.snd)))) (hb (LS.snd.comp (LS.snd.comp LS.snd)))).congr
      fun a => (length_encParams _ _ _ _).symm
  have h1 : ∀ {f : ℕ × ℕ × ℕ × ℕ → ℕ}, LS f (encPair tNat (encPair tNat (encPair tNat tNat))) tNat →
      LS (fun a => f a + 1) (encPair tNat (encPair tNat (encPair tNat tNat))) tNat :=
    fun hf => LS.add' hf (LS.const 1)
  exact (LS.mul' (LS.mul' (LS.const C) (LS.mul' (LS.mul' (h1 LS.fst) (h1 (LS.fst.comp LS.snd)))
    (h1 (LS.fst.comp (LS.snd.comp LS.snd))))) (TOP.LS_pow hL c)).congr fun a => rfl
theorem pad_cs {X : Type} {encX : X ↪ List Bool} (C c : ℕ) :
    CS (fun a : ℕ × ℕ × ℕ × ℕ × X => phiT C c a)
      (fun a => List.replicate (phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1) false) (encT encX) tBits := by
  have hp : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1) (encT encX) tNat :=
    LS.congr (f := fun a : ℕ × ℕ × ℕ × ℕ × X =>
        (fun b : ℕ × ℕ × ℕ × ℕ => phiP C c b.1 b.2.1 b.2.2.1 b.2.2.2) (a.1, a.2.1, a.2.2.1, a.2.2.2.1))
      (LS.comp (ls_phiP C c) (ls_pn.prod (ls_pr.prod (ls_pk.prod ls_pm)))) fun a => rfl
  have hU : CS (fun n : ℕ => n) (fun n : ℕ => n) tNat encUnary := PL.natToUnary
  have hu := CS.comp (Φ := fun n : ℕ => n) (f := fun n : ℕ => n) (Ψ := fun a : ℕ × ℕ × ℕ × ℕ × X => phiT C c a)
    hU (CS.of_LS hp) ⟨1, fun a => by
      show phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1 ≤ 1 * (phiT C c a + (encT encX a).length + 1)
      have : phiT C c a = phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1 := rfl
      omega⟩
  exact LS.compCS (ls_listToBits.comp (LS.replicateU (enc := encBool) false)) hu
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
abbrev Par5 := ℕ × ℕ × ℕ × ℕ × List Bool
abbrev encPar5 : Par5 ↪ List Bool := encPair tNat (encPair tNat (encPair tNat (encPair tNat tBits)))
def initF (Co : CoreSk) (q : Par5 × ℕ) : Copy :=
  (HypRecov.TOP.blk q.1.2.2.2.1 q.2 q.1.2.2.2.2,
    (Co.md q.1.1 q.1.2.1 q.1.2.2.1 (HypRecov.TOP.blk q.1.2.2.2.1 q.2 q.1.2.2.2.2)).map fun x => padW x 0)
theorem zipWith_padW_zero (md : List ℕ) :
    List.zipWith padW md (List.replicate md.length 0) = md.map fun x => padW x 0 := by
  induction md with
  | nil => rfl
  | cons q md ih => simp [List.replicate_succ, ih]
theorem initT_eq' (Co : CoreSk) (C c : ℕ) (a : ℕ × ℕ × ℕ × ℕ × List ℕ) :
    initT Co C c a = ((List.range (List.replicate (nCopies a.2.2.2.1) true).length).map fun t =>
        initF Co ((a.1, a.2.1, a.2.2.1, Co.N a.1 a.2.1 a.2.2.1,
          a.2.2.2.2.map fun x => decide (x = 1)), t),
      List.replicate (phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1) false) := by
  simp only [initT, mkCopies, mkCopy, initF, List.length_replicate, zipWith_padW_zero]
theorem length_encList_map_le' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : α → β) (l : List α) (h : ∀ a ∈ l, (encB (f a)).length ≤ (encA a).length) :
    (encList encB (l.map f)).length ≤ (encList encA l).length := by
  rw [length_encList_eq, length_encList_eq, List.map_map]
  exact sum_map_le_sum_map fun a ha => by have := h a ha; simp only [Function.comp_apply]; omega
theorem initF_cs {Co : CoreSk} {C c : ℕ}
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (fun q : Par5 × ℕ => ΦS C c q.1.1 q.1.2.1 q.1.2.2.1) (initF Co) (encPair encPar5 tNat) encCopy := by
  have hN : LS (fun q : Par5 × ℕ => q.1.2.2.2.1) (encPair encPar5 tNat) tNat :=
    LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))
  have hb : LS (fun q : Par5 × ℕ => q.1.2.2.2.2) (encPair encPar5 tNat) tBits :=
    LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))
  have hρ : LS (fun q : Par5 × ℕ => HypRecov.TOP.blk q.1.2.2.2.1 q.2 q.1.2.2.2.2) (encPair encPar5 tNat) tBits :=
    LS.congr (f := fun q : Par5 × ℕ => (fun p : ℕ × ℕ × List Bool => HypRecov.TOP.blk p.1 p.2.1 p.2.2)
      (q.1.2.2.2.1, q.2, q.1.2.2.2.2)) (ls_blk.comp (hN.prod (LS.snd.prod hb))) fun q => rfl
  have hmi : LS (fun q : Par5 × ℕ => ((q.1.1, q.1.2.1, q.1.2.2.1, HypRecov.TOP.blk q.1.2.2.2.1 q.2 q.1.2.2.2.2) :
      ℕ × ℕ × ℕ × List Bool)) (encPair encPar5 tNat) encMI :=
    (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
      ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod hρ))
  have hmd : CS (fun q : Par5 × ℕ => ΦS C c q.1.1 q.1.2.1 q.1.2.2.1)
      (fun q => Co.md q.1.1 q.1.2.1 q.1.2.2.1 (HypRecov.TOP.blk q.1.2.2.2.1 q.2 q.1.2.2.2.2))
      (encPair encPar5 tNat) (encList tNat) :=
    CS.comp hM (CS.of_LS hmi) ⟨1, fun q => by dsimp only; omega⟩
  have hpad : LS (fun l : List ℕ => l.map fun x => padW x 0) (encList tNat) (encList tBits) :=
    LS.map (ls_padW.comp (LS.id.prod (LS.const 0))) LS.id
  exact (CS.prod (CS.of_LS hρ) (LS.compCS hpad hmd)).congr fun q => rfl
theorem length_encMI_le (n r k : ℕ) (ρ : List Bool) :
    (encMI (n, r, k, ρ)).length ≤ 2 * (encNI (n, r, k)).length + ρ.length + 1 := by
  simp only [encMI, encNI, length_encPair, Turing.MultiTapeTM.encBits_apply]; omega
theorem initT_cs {Co : CoreSk} {C₀ c₀ : ℕ} (hC : 1 ≤ C₀) (C c : ℕ)
    (hN : CS (fun a : ℕ × ℕ × ℕ => ΦS C₀ c₀ a.1 a.2.1 a.2.2) (fun a => Co.N a.1 a.2.1 a.2.2) encNI tNat)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C₀ c₀ a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (fun a => ΨT C₀ c₀ a + phiT C c a) (initT Co C c) encInitT encSt := by
  have hF := initF_cs (Co := Co) hM
  obtain ⟨cM, hcM⟩ := hM.length_le
  have hNc : CS (fun a : ℕ × ℕ × ℕ × ℕ × List ℕ => ΨT C₀ c₀ a + phiT C c a)
      (fun a => Co.N a.1 a.2.1 a.2.2.1) encInitT tNat :=
    CS.comp hN (CS.of_LS ls_p3) ⟨1, fun a => by
      have := ΦS_le_ΨT (C := C₀) c₀ a; dsimp only; omega⟩
  have hbits : LS (fun a : ℕ × ℕ × ℕ × ℕ × List ℕ => a.2.2.2.2.map fun x => decide (x = 1))
      encInitT tBits := ls_coinBits.comp (ls_px (encX := encCoins))
  have hpar : CS (fun a : ℕ × ℕ × ℕ × ℕ × List ℕ => ΨT C₀ c₀ a + phiT C c a)
      (fun a => ((a.1, a.2.1, a.2.2.1, Co.N a.1 a.2.1 a.2.2.1, a.2.2.2.2.map fun x => decide (x = 1)) :
        Par5)) encInitT encPar5 :=
    CS.prod (CS.of_LS ls_pn) (CS.prod (CS.of_LS ls_pr) (CS.prod (CS.of_LS ls_pk)
      (CS.prod hNc (CS.of_LS hbits))))
  have hcnt : LS (fun a : ℕ × ℕ × ℕ × ℕ × List ℕ => nCopies a.2.2.2.1) encInitT encUnary :=
    ls_toUnary (ls_nCopies.comp ls_pm) ⟨8, fun a => by
      have h1 := nCopies_le a.2.2.2.1
      have h2 : (tNat a.2.2.2.1).length ≤ (encInitT a).length := by
        simp only [encInitT, length_encPair]; omega
      simp only [Turing.MultiTapeTM.encNat_apply] at h2
      omega⟩
  have hlist : LS (fun a : ℕ × ℕ × ℕ × ℕ × List ℕ => List.replicate (nCopies a.2.2.2.1) true)
      encInitT (encList encBool) := (LS.replicateU (enc := encBool) true).comp hcnt
  have hcop := CS.rangeMap hF hpar (CS.of_LS hlist)
    ⟨1, fun a i _ => by have := ΦS_le_ΨT (C := C₀) c₀ a; dsimp only; omega⟩
    ⟨2 * cM + 4 + 2 * (14 * cM + 3), fun a => ?_⟩
  · exact (CS.prod hcop (CS.mono (pad_cs C c) ⟨1, fun a => by dsimp only; omega⟩)).congr
      fun a => (initT_eq' Co C c a).symm
  ·
    set n := a.1
    set r := a.2.1
    set k := a.2.2.1
    set N := Co.N n r k
    set bits := a.2.2.2.2.map fun x => decide (x = 1)
    set T := nCopies a.2.2.2.1
    have hΦ := one_le_ΦS hC c₀ n r k
    have hNI := encNI_le hC c₀ n r k
    have hcopy : ∀ t, (encCopy (initF Co ((n, r, k, N, bits), t))).length ≤
        (cM + 2) * (HypRecov.TOP.blk N t bits).length + (7 * cM + 1) * ΦS C₀ c₀ n r k := by
      intro t
      have h1 : (encList tBits ((Co.md n r k (HypRecov.TOP.blk N t bits)).map fun x => padW x 0)).length ≤
          (encList tNat (Co.md n r k (HypRecov.TOP.blk N t bits))).length :=
        length_encList_map_le' _ _ fun q _ => by
          have := length_padW_le q 0
          simp only [Turing.MultiTapeTM.encBits_apply, Turing.MultiTapeTM.encNat_apply]
          simpa using this
      have h2 : (encList tNat (Co.md n r k (HypRecov.TOP.blk N t bits))).length ≤
          cM * (ΦS C₀ c₀ n r k + (encMI (n, r, k, HypRecov.TOP.blk N t bits)).length + 1) := hcM (n, r, k, HypRecov.TOP.blk N t bits)
      have h3 := length_encMI_le n r k (HypRecov.TOP.blk N t bits)
      have e : (encCopy (initF Co ((n, r, k, N, bits), t))).length =
          2 * (HypRecov.TOP.blk N t bits).length + 1 +
            (encList tBits ((Co.md n r k (HypRecov.TOP.blk N t bits)).map fun x => padW x 0)).length := by
        simp [initF, encCopy, length_encPair]
      rw [e]
      have h4 : cM * (ΦS C₀ c₀ n r k + (encMI (n, r, k, HypRecov.TOP.blk N t bits)).length + 1) ≤
          cM * (5 * ΦS C₀ c₀ n r k + (HypRecov.TOP.blk N t bits).length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have e2 : cM * (5 * ΦS C₀ c₀ n r k + (HypRecov.TOP.blk N t bits).length + 2) =
          5 * (cM * ΦS C₀ c₀ n r k) + cM * (HypRecov.TOP.blk N t bits).length + 2 * cM := by ring
      have e3 : (cM + 2) * (HypRecov.TOP.blk N t bits).length + (7 * cM + 1) * ΦS C₀ c₀ n r k =
          cM * (HypRecov.TOP.blk N t bits).length + 2 * (HypRecov.TOP.blk N t bits).length +
            (7 * (cM * ΦS C₀ c₀ n r k) + ΦS C₀ c₀ n r k) := by ring
      have h5 : cM ≤ cM * ΦS C₀ c₀ n r k := Nat.le_mul_of_pos_right _ hΦ
      omega
    rw [length_encList_eq, List.map_map, List.length_replicate]
    have hs : ((List.range T).map ((fun b => 2 * (encCopy b).length + 1) ∘
          fun t => initF Co ((n, r, k, N, bits), t))).sum ≤
        ((List.range T).map fun t => (2 * (cM + 2)) * (HypRecov.TOP.blk N t bits).length +
          (2 * (7 * cM + 1) * ΦS C₀ c₀ n r k + 1)).sum :=
      sum_map_le_sum_map fun t _ => by
        have := hcopy t; simp only [Function.comp_apply]; nlinarith
    have hs2 : ((List.range T).map fun t => (2 * (cM + 2)) * (HypRecov.TOP.blk N t bits).length +
          (2 * (7 * cM + 1) * ΦS C₀ c₀ n r k + 1)).sum =
        (2 * (cM + 2)) * min (T * N) bits.length + T * (2 * (7 * cM + 1) * ΦS C₀ c₀ n r k + 1) := by
      rw [List.sum_map_add, sum_map_mul, sum_length_blk]; simp
    have hb : bits.length ≤ (encInitT a).length := by
      have h1 := length_le_encCoins a.2.2.2.2
      have h2 := len_px_le (encX := encCoins) a
      simp only [bits, List.length_map]
      change _ ≤ (encT encCoins a).length
      omega
    have hT : T * (2 * (7 * cM + 1) * ΦS C₀ c₀ n r k + 1) ≤ (2 * (7 * cM + 1) + 1) * ΨT C₀ c₀ a := by
      have : ΨT C₀ c₀ a = T * ΦS C₀ c₀ n r k := rfl
      rw [this]
      have h1 : T ≤ T * ΦS C₀ c₀ n r k := Nat.le_mul_of_pos_right _ hΦ
      calc T * (2 * (7 * cM + 1) * ΦS C₀ c₀ n r k + 1)
          = 2 * (7 * cM + 1) * (T * ΦS C₀ c₀ n r k) + T := by ring
        _ ≤ 2 * (7 * cM + 1) * (T * ΦS C₀ c₀ n r k) + T * ΦS C₀ c₀ n r k := by omega
        _ = _ := by ring
    have hm : min (T * N) bits.length ≤ bits.length := min_le_right _ _
    have hfin : (2 * (cM + 2)) * min (T * N) bits.length ≤ (2 * (cM + 2)) * (encInitT a).length :=
      Nat.mul_le_mul_left _ (hm.trans hb)
    show _ ≤ (2 * cM + 4 + 2 * (14 * cM + 3)) * (ΨT C₀ c₀ a + phiT C c a + (encInitT a).length + 1)
    have hK : (2 * (cM + 2)) * (encInitT a).length + (2 * (7 * cM + 1) + 1) * ΨT C₀ c₀ a ≤
        (2 * cM + 4 + 2 * (14 * cM + 3)) * (ΨT C₀ c₀ a + phiT C c a + (encInitT a).length + 1) := by
      nlinarith [Nat.zero_le (cM * phiT C c a), Nat.zero_le (cM * ΨT C₀ c₀ a),
        Nat.zero_le (cM * (encInitT a).length)]
    omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
theorem size_prod3_le (n r k : ℕ) :
    (n + 1) * (r + 1) * (k + 1) ≤ 2 ^ (n.size + r.size + k.size) ∧
    Nat.size ((n + 1) * (r + 1) * (k + 1)) ≤ n.size + r.size + k.size + 1 := by
  have h1 : n + 1 ≤ 2 ^ n.size := Nat.lt_size_self n
  have h2 : r + 1 ≤ 2 ^ r.size := Nat.lt_size_self r
  have h3 : k + 1 ≤ 2 ^ k.size := Nat.lt_size_self k
  have hP : (n + 1) * (r + 1) * (k + 1) ≤ 2 ^ (n.size + r.size + k.size) := by
    rw [pow_add, pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  exact ⟨hP, Nat.size_le.2 (lt_of_le_of_lt hP (Nat.pow_lt_pow_right (by norm_num) (by omega)))⟩
def CF (C₀ c₀ : ℕ) : ℕ := C₀ * 9 ^ (c₀ + 1)
theorem ΨT_le_phiT {X : Type} (C₀ c₀ : ℕ) (a : ℕ × ℕ × ℕ × ℕ × X) :
    ΨT C₀ c₀ a ≤ phiT (CF C₀ c₀) (c₀ + 1) a := by
  obtain ⟨n, r, k, m, x⟩ := a
  show nCopies m * ΦS C₀ c₀ n r k ≤ phiP (CF C₀ c₀) (c₀ + 1) n r k m
  unfold ΦS phiP CF
  have hL := length_encParams n r k m
  have hm := nCopies_le m
  have hs := (size_prod3_le n r k).2
  simp only [Nat.size_eq_bits_len] at hL hm
  set L := (encParams n r k m).length
  set P := (n + 1) * (r + 1) * (k + 1)
  have hn : nCopies m ≤ 2 * L := by omega
  have hs' : Nat.size P + 1 ≤ L := by omega
  have h9 : 2 ≤ 9 ^ (c₀ + 1) := le_trans (by norm_num) (Nat.le_self_pow (by omega) 9)
  calc nCopies m * (C₀ * P * (Nat.size P + 1) ^ c₀) ≤ (2 * L) * (C₀ * P * L ^ c₀) :=
        Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' _))
    _ = 2 * (C₀ * P * L ^ (c₀ + 1)) := by ring
    _ ≤ 9 ^ (c₀ + 1) * (C₀ * P * L ^ (c₀ + 1)) := Nat.mul_le_mul_right _ h9
    _ = C₀ * 9 ^ (c₀ + 1) * P * L ^ (c₀ + 1) := by ring
theorem field_len (i : ℕ) (pre : List Bool) :
    2 * (LS.field i pre).length + (dropFrame^[i + 1] pre).length ≤ (dropFrame^[i] pre).length := by
  rw [Function.iterate_succ_apply']
  exact length_unframe_add_dropFrame_le _
theorem natField_size (i : ℕ) (pre : List Bool) : (LS.natField i pre).size ≤ (LS.field i pre).length := by
  rw [← Nat.size_eq_bits_len]; exact length_bits_ofBits_le _
theorem ΨR_le_phiRaw (C₀ c₀ : ℕ) (pre : List Bool) :
    ΨR C₀ c₀ pre ≤ phiRaw (CF C₀ c₀) (c₀ + 1) pre + CF C₀ c₀ := by
  unfold ΨR ΦS phiRaw CF
  have f0 : 2 * (LS.field 0 pre).length + (dropFrame^[1] pre).length ≤ pre.length := field_len 0 pre
  have f1 : 2 * (LS.field 1 pre).length + (dropFrame^[2] pre).length ≤ (dropFrame^[1] pre).length :=
    field_len 1 pre
  have f2 : 2 * (LS.field 2 pre).length + (dropFrame^[3] pre).length ≤ (dropFrame^[2] pre).length :=
    field_len 2 pre
  have f3 : 2 * (LS.field 3 pre).length + (dropFrame^[4] pre).length ≤ (dropFrame^[3] pre).length :=
    field_len 3 pre
  have s0 := natField_size 0 pre
  have s1 := natField_size 1 pre
  have s2 := natField_size 2 pre
  have s3 := natField_size 3 pre
  have hm := nCopies_le (LS.natField 3 pre)
  rw [Nat.size_eq_bits_len] at hm
  set P := (LS.natField 0 pre + 1) * (LS.natField 1 pre + 1) * (LS.natField 2 pre + 1)
  set S := (LS.natField 0 pre).size + (LS.natField 1 pre).size + (LS.natField 2 pre).size
  have hP : P ≤ 2 ^ S := (size_prod3_le (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre)).1
  have hs : Nat.size P ≤ S + 1 :=
    (size_prod3_le (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre)).2
  set L := pre.length - (dropFrame^[4] pre).length with hLdef
  set nC := nCopies (LS.natField 3 pre)
  have h9 : 9 ≤ 9 ^ (c₀ + 1) := Nat.le_self_pow (by omega) 9
  rcases Nat.eq_zero_or_pos L with hL | hL
  ·
    have hS : S = 0 := by omega
    have hP1 : P ≤ 1 := by rw [hS] at hP; simpa using hP
    have hn : nC ≤ 8 := by omega
    have hsP : Nat.size P + 1 ≤ 2 := by omega
    have : nC * (C₀ * P * (Nat.size P + 1) ^ c₀) ≤ 8 * (C₀ * 1 * 2 ^ c₀) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP1) (Nat.pow_le_pow_left hsP _))
    have h2 : 8 * (C₀ * 1 * 2 ^ c₀) ≤ C₀ * 9 ^ (c₀ + 1) := by
      have : 8 * 2 ^ c₀ ≤ 9 ^ (c₀ + 1) := by
        rw [pow_succ]
        have := Nat.pow_le_pow_left (show 2 ≤ 9 by norm_num) c₀
        omega
      calc 8 * (C₀ * 1 * 2 ^ c₀) = C₀ * (8 * 2 ^ c₀) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    omega
  · have hn : nC ≤ 9 * L := by omega
    have hs' : Nat.size P + 1 ≤ 3 * L := by omega
    have hpow : (3 * L) ^ c₀ ≤ 9 ^ c₀ * L ^ c₀ := by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
    calc nC * (C₀ * P * (Nat.size P + 1) ^ c₀) ≤ (9 * L) * (C₀ * P * (9 ^ c₀ * L ^ c₀)) :=
          Nat.mul_le_mul hn (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hs' _).trans hpow))
      _ = C₀ * 9 ^ (c₀ + 1) * P * L ^ (c₀ + 1) := by ring
      _ ≤ _ := Nat.le_add_right _ _
theorem certsF_of_comp {Co : CoreSk} (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (h : CompCerts Co) : ∃ C c : ℕ, CertsF Co C c := by
  obtain ⟨C₀', c₀, hN', hM', hG', hD'⟩ := compCerts_common h
  set C₀ := C₀' + 1
  have hC : 1 ≤ C₀ := by omega
  have up : ∀ n r k x, ΦS C₀' c₀ n r k ≤ 1 * (ΦS C₀ c₀ n r k + x + 1) := fun n r k x => by
    have := ΦS_mono (C := C₀') (C' := C₀) (c := c₀) (c' := c₀) (by omega) le_rfl n r k; omega
  have hN := hN'.mono ⟨1, fun a => up _ _ _ _⟩
  have hM := hM'.mono ⟨1, fun a => up _ _ _ _⟩
  have hG := hG'.mono ⟨1, fun a => up _ _ _ _⟩
  have hD := hD'.mono ⟨1, fun a => up _ _ _ _⟩
  refine ⟨CF C₀ c₀, c₀ + 1, ?_, ?_, ?_, ?_, ?_⟩
  · have := (initT_cs (Co := Co) hC (CF C₀ c₀) (c₀ + 1) hN hM).mono
      (Φ' := fun a => phiT (CF C₀ c₀) (c₀ + 1) a) ⟨2, fun a => by
        have := ΨT_le_phiT C₀ c₀ a; dsimp only; omega⟩
    exact this
  · exact (subTF_cs (Co := Co) hC hM).mono (Φ' := fun a => phiT (CF C₀ c₀) (c₀ + 1) a)
      ⟨1, fun a => by have := ΨT_le_phiT C₀ c₀ a; dsimp only; omega⟩
  · exact (decTF_cs (Co := Co) hC hD).mono (Φ' := fun a => phiT (CF C₀ c₀) (c₀ + 1) a)
      ⟨1, fun a => by have := ΨT_le_phiT C₀ c₀ a; dsimp only; omega⟩
  · exact (updModsF_cs (Co := Co) hC hM).mono (Φ' := fun x => phiRaw (CF C₀ c₀) (c₀ + 1) x)
      ⟨CF C₀ c₀ + 1, fun x => by
        have := ΨR_le_phiRaw C₀ c₀ x; dsimp only
        nlinarith [Nat.zero_le (phiRaw (CF C₀ c₀) (c₀ + 1) x), Nat.zero_le (tBits x).length]⟩
  · exact (updHRawF_cs (Co := Co) hC hpos hM hG).mono
      (Φ' := fun p : List Bool × List ℕ => phiRaw (CF C₀ c₀) (c₀ + 1) p.1)
      ⟨CF C₀ c₀ + 1, fun p => by
        have := ΨR_le_phiRaw C₀ c₀ p.1; dsimp only
        nlinarith [Nat.zero_le (phiRaw (CF C₀ c₀) (c₀ + 1) p.1), Nat.zero_le (encHI p).length]⟩
theorem certsF_core (hN : CoreNCert) (hM : CoreMdCert) (hG : CoreGCert) (hD : DecCoreCert) :
    ∃ C c : ℕ, CertsF coreSk C c :=
  certsF_of_comp (fun n r k ρ => CORE.coreMd_pos n r k ρ) (compCerts_core hN hM hG hD)
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
theorem outCert : OutCert := ⟨ΦO, 32, 1, finalOut_cs, fun n k D l _ => ΦO_le n k D l⟩
theorem CertG.guard {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} (h : CertG f) :
    CertG fun n r k ρ i A => if A.length = qid r k then f n r k ρ i A else 0 := by
  have hq : SC pG (fun a : GI => decide (a.2.2.2.2.2.length = qid a.2.1 a.2.2.1)) encGI encBool :=
    SC.ls₂ LS.natEq (SC.ls FLOW.LS.length gA) (SC.ls₂ ls_qid gr gk)
  obtain ⟨C, c, h⟩ := SC.ite hq h.sc (SC.const 0)
  refine ⟨C, c, h.congr fun a => ?_⟩
  by_cases hA : a.2.2.2.2.2.length = qid a.2.1 a.2.2.1
  · rw [if_pos (decide_eq_true hA)]; dsimp only; rw [if_pos hA]
  · rw [if_neg (fun h => hA (of_decide_eq_true h))]; dsimp only; rw [if_neg hA]
theorem HCacheGG_of (h : HCacheG) : HCacheGG := CertG.guard h
theorem decCore_cert (H : CacheDecH) (hCN : HCacheN) (hCM : HCacheMd) (hK2 : K2DecCert) : DecCoreCert :=
  decCore_cert_of H hCN hCM VO.hOrcN VO.hOrcMd VO.hOrcQ finDecCert outCert hK2
theorem k2DecCert : K2DecCert := k2DecCert_of finK2Cert outCert
theorem compCerts_coreSkG (H : CacheDecH) (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheGG)
    (hOG : HOrcGG) : CompCerts TOP.coreSkG :=
  ⟨coreN_cert hCN VO.hOrcN, coreMd_cert hCN hCM VO.hOrcN VO.hOrcMd,
    coreGG_cert hCN hCM hCG VO.hOrcN VO.hOrcMd hOG, decCore_cert H hCN hCM k2DecCert⟩
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FRAG
open Turing.MultiTapeTM renaming encNat → tNat
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
open HypRecov.IMPL.VO
def BOG (T : ℕ → ℕ → ℕ) (C c : ℕ) (x : X4) : ℕ :=
  VO.ΦPr T x + VO.ΦG x.1 x.2.1 x.2.2.1 + VO.ΦV (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) +
    (ψ C c ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) +
      2 ^ HypRecov.qid x.2.1 x.2.2.1 * (HypRecov.qid x.2.1 x.2.2.1 + 1) *
        (Nat.size ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) + 1) ^ 2) +
    (x.2.1 + qv x.2.1 x.2.2.1 + 2 ^ HypRecov.qid x.2.1 x.2.2.1 *
      ((HypRecov.qid x.2.1 x.2.2.1 + 1) * (2 * x.1.bits.length + 1) +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2).bits.length + 1))
theorem ΦOG2_le (T : ℕ → ℕ → ℕ) (C c : ℕ) (x : VO.GIn)
    (h : x.2.2.2.2.2.length ≤ HypRecov.qid x.2.1 x.2.2.1) : ΦOG2 T C c x ≤ BOG T C c (g4 x) := by
  unfold ΦOG2 BOG MS2
  simp only [g4]
  generalize HypRecov.qid x.2.1 x.2.2.1 = q at h ⊢
  generalize hS : (Nat.size ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) + 1) ^ 2 = S
  have hlen : (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length ≤ x.2.2.2.2.2.length :=
    List.length_filter_le _ _
  have hX := IMPL.SYN.encNL_filter_le x.1 x.2.2.2.2.2
  have e1 : 2 ^ x.2.2.2.2.2.length * (x.2.2.2.2.2.length + 1) * S ≤ 2 ^ q * (q + 1) * S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (by omega))
  have e2 : 2 ^ (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length *
      ((encList tNat (x.2.2.2.2.2.filter (fun i => decide (i < x.1)))).length +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).bits.length + 1) ≤
      2 ^ q * ((q + 1) * (2 * x.1.bits.length + 1) +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).bits.length + 1) := by
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (hlen.trans h)) ?_
    have : (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length * (2 * x.1.bits.length + 1) ≤
        (q + 1) * (2 * x.1.bits.length + 1) := Nat.mul_le_mul_right _ (by omega)
    have hX' : (encList tNat (x.2.2.2.2.2.filter (fun i => decide (i < x.1)))).length ≤
        (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length * (2 * x.1.bits.length + 1) := hX
    omega
  omega
theorem qid_le_size_mm (n r k : ℕ) : HypRecov.qid r k ≤ Nat.size (mm n r k) + 1 := by
  have h1 := qid_le r k
  have h2 := clog_le_size k
  have h3 : Nat.size k ≤ Nat.size (mm n r k) :=
    Nat.size_le_size (by have := (mm_ge n r k).2.2.1; omega)
  omega
section Shape
variable (T : ℕ → ℕ → ℕ) (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
include hTb
theorem BOG_Ln (C c : ℕ) : VO.Ln m4 (BOG T C c) := by
  have hm := fun x : X4 => mm_ge x.1 x.2.1 x.2.2.1
  have hq : ∀ x : X4, qv x.2.1 x.2.2.1 ≤ x.2.1 := fun x => VER.qOf_le _ _
  have hP : VO.Ln m4 (fun x : X4 => 2 ^ HypRecov.qid x.2.1 x.2.2.1) :=
    VO.Ln.lin 4 fun x => by
      have := two_pow_qid_le x.2.1 x.2.2.1; have := hm x; simp only [m4] at *; omega
  have hq1 : VO.Lg m4 (fun x : X4 => HypRecov.qid x.2.1 x.2.2.1 + 1) :=
    ⟨2, 1, fun x => by
      have := qid_le_size_mm x.1 x.2.1 x.2.2.1; simp only [m4, pow_one]; omega⟩
  have hs : VO.Lg m4 (fun x : X4 => (Nat.size ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) + 1) ^ 2) :=
    ⟨1, 2, fun x => le_of_eq (by simp only [m4, mm, one_mul])⟩
  have hnb : VO.Lg m4 (fun x : X4 => 2 * x.1.bits.length + 1) :=
    (((VO.Lg.const 2).mul (VO.Lg.size_of_le (m := m4) (g := fun x : X4 => x.1) fun x => by
      have := hm x; simp only [m4] at *; omega)).add (VO.Lg.const 1)).mono fun x => by
      simp only [Nat.size_eq_bits_len]; exact le_rfl
  have hpz : VO.Lg m4 (fun x => (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2).bits.length) :=
    (lenPT_Lg T cT hTb).mono fun x => by
      have := orcPrime_lt x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (this.trans (Nat.lt_pow_succ_log_self (by norm_num) _))
  have t1 := ΦPr_Ln T cT hTb
  have t2 : VO.Ln m4 (fun x => VO.ΦG x.1 x.2.1 x.2.2.1) :=
    ΦG_Ln.comp (fun x : X4 => (x.1, x.2.1, x.2.2.1))
  have t3 := ΦVctx_Ln T cT hTb
  have t4 : VO.Ln m4 (fun x : X4 => ψ C c ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1))) :=
    ψ_Ln C c fun x => le_rfl
  have t5 : VO.Ln m4 (fun x : X4 => 2 ^ HypRecov.qid x.2.1 x.2.2.1 * (HypRecov.qid x.2.1 x.2.2.1 + 1) *
      (Nat.size ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) + 1) ^ 2) :=
    ((hP.mul_Lg hq1).mul_Lg hs).mono fun x => le_rfl
  have t6 : VO.Ln m4 (fun x : X4 => x.2.1 + qv x.2.1 x.2.2.1) :=
    VO.Ln.lin 2 fun x => by have := hq x; have := hm x; simp only [m4] at *; omega
  have t7 : VO.Ln m4 (fun x : X4 => 2 ^ HypRecov.qid x.2.1 x.2.2.1 *
      ((HypRecov.qid x.2.1 x.2.2.1 + 1) * (2 * x.1.bits.length + 1) +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2).bits.length + 1)) :=
    hP.mul_Lg (((hq1.mul hnb).add hpz).add (VO.Lg.const 1))
  exact (((((t1.add t2).add t3).add (t4.add t5)).add (t6.add t7))).mono fun x => by
    unfold BOG; omega
end Shape
def HOrcGG : Prop := FC.CertG fun n r k ρ i A =>
  if A.length = HypRecov.qid r k then ORC.orcG n r k (CORE.coreTq n k) ρ i A else 0
theorem hOrcGG : HOrcGG := by
  obtain ⟨C, c, hC⟩ := (BOG_Ln CORE.coreTq 3 coreTq_le 132 1).shape fun x => one_le_mm _ _ _
  exact certG_guard orcG_pl2' ⟨C, c, fun a ha =>
    (ΦOG2_le CORE.coreTq 132 1 a ha).trans ((hC (g4 a)).trans (le_of_eq (ΦS_eq _ _ _ _ _).symm))⟩
end HypRecov.IMPL.FRAG

end
section
namespace HypRecov.IMPL.FC
theorem compCerts_coreSkG_cache (H : CacheDecH) (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheGG) :
    TOPC.CompCerts TOP.coreSkG :=
  compCerts_coreSkG H hCN hCM hCG FRAG.hOrcGG
theorem compCerts_coreSkG_cacheU (H : CacheDecH) (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheG) :
    TOPC.CompCerts TOP.coreSkG :=
  compCerts_coreSkG_cache H hCN hCM (HCacheGG_of hCG)
end HypRecov.IMPL.FC

end


