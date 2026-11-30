-- Prove2me | Definitions.hex_ad.hex_c8.Def_KCF_RAM_Top
-- name    : KCF_RAM_Top
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:13:20.55266+00:00
-- url     : https://prove2.me/theorems/adc898cf-d8e4-4732-b97d-8c855db33713
-- title:
--   From statement-level triples to polynomial-time computation
-- statement:
--   The top-level bridge from verified statement programs to the platform's notion of deterministic polynomial-time computation. If a statement program $S$ satisfies, for every input $a$ in the domain, the triple
--
--   $$\mathrm{SHT}_{W(a)}\big(S,\ \mathrm{PreS}(\mathrm{enc}(a)),\ \mathrm{PostS}(W(a), \mathrm{out}(a)),\ T(a)\big),$$
--
--   where the word size $W(a)$ and the total running time are bounded by polynomials in the bit size of $\mathrm{enc}(a)$, and if $\mathrm{out}(a)$ satisfies the required property, then `DetPolyComputes enc Dom Good` holds. The program consists of the prologue, the statement program and the epilogue.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_e2.hex_02.Def_KCF_RAM_Stmt
import Definitions.hex_02.hex_8c.Def_KCF_RAM_Emit
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms

open Classical

/-! # Top level: prologue, statement program, epilogue -/

namespace KColoringFaster.RAM

open CongruencyTU

def xfer : List Instr := [.copy 16 10, .copy 17 11, .copy 18 12]

def mainCode (S : St) : Code := .seq prologue (.seq (Code.ofList xfer) (.seq S.code emit))

/-- Abstract state at the start of the statement program: `R16 = L`, `R17 = inB`, `R18 = inB + L`,
the input at `inB, …, inB+L-1`, zeros from `inB + L` on. -/
def PreS (x : List ℤ) (σ : ℕ → ℤ) : Prop :=
  σ 16 = x.length ∧ σ 17 = inBase x.length ∧ σ 18 = inBase x.length + x.length ∧
  (∀ j, j < x.length → σ (inBase x.length + j) = x.getD j 0) ∧
  ∀ a, inBase x.length + x.length ≤ a → σ a = 0

/-- Abstract state at the end: `R19 = B` points to a buffer `len, out[0], …`. -/
def PostS (W : ℕ) (out : List ℤ) (σ : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, σ 19 = B ∧ out.length < B ∧ 16 ≤ B ∧ 2 * B + 16 < 2 ^ W ∧ σ B = out.length ∧
    ∀ i, i < out.length → σ (B + 1 + i) = out.getD i 0

theorem bound_M (x : List ℤ) : 32 * x.length + 128 ≤ 2 ^ (bitSize x + 8) := by
  have h1 := length_le_bitSize x
  have h2 : bitSize x < 2 ^ bitSize x := Nat.lt_two_pow_self
  rw [pow_add]; norm_num; omega

theorem main_ht (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ) (hx : 1 ≤ x.length)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : SHT W S (PreS x) (PostS W out) T) :
    HT W (mainCode S) (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r) (EmPost out)
      (proCost x.length + 3 + T + emCost out.length) := by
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
  have hmain : HT W S.code (PreS x) (fun r => ∃ σ', PostS W out σ' ∧ A16 σ' r) T := by
    apply HT.of_forall
    intro r0 hr0
    exact (hS r0 hr0).pre (fun r e j _ => by rw [e])
  have hem : HT W emit (fun r => ∃ σ', PostS W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
    refine (emit_ht out W).pre ?_
    rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
    refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
    rw [← hA (B + 1 + i) (by omega), hbuf i hi]
  exact (hp.seq (hxf.seq (hmain.seq hem))).cost (by omega)

theorem readBlock_of_emPost (out : List ℤ) (r : ℕ → ℤ) (h : EmPost out r) :
    readBlock r 0 (r 0).toNat = out := by
  obtain ⟨h0, h1⟩ := h
  rw [h0]; simp only [Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [show 0 + 1 + i = i + 1 by omega, h1 i hi2, List.getD_eq_getElem _ _ hi2]

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap

open CongruencyTU KColoringFaster.RAM

/-- **Top-level reduction**: a statement program with an `SHT` specification from the canonical
input layout to an output buffer gives a deterministic polynomial-time computation. -/
theorem detPoly_of_SHT {α : Type*} (enc : α → List ℤ) (Dom : α → Prop)
    (Good : α → List ℤ → Prop) (S : St) (out : α → List ℤ) (W T : α → ℕ) (p q : Polynomial ℕ)
    (hlen : ∀ a, Dom a → 1 ≤ (enc a).length)
    (hS : ∀ a, Dom a → SHT (W a) S (PreS (enc a)) (PostS (W a) (out a)) (T a))
    (hW1 : ∀ a, Dom a → growL proPre (2 ^ (bitSize (enc a) + 8)) < 2 ^ (W a))
    (hW2 : ∀ a, Dom a → W a ≤ q.eval (bitSize (enc a)))
    (hT : ∀ a, Dom a → proCost (enc a).length + 3 + T a + emCost (out a).length ≤
      p.eval (bitSize (enc a)))
    (hgood : ∀ a, Dom a → Good a (out a)) :
    DetPolyComputes enc Dom Good := by
  refine ⟨(mainCode S).compile 0, p, q, fun a ha => ?_⟩
  set x := enc a with hxdef
  have hm := main_ht S x (W a) (T a) (out a) (hlen a ha) (hW1 a ha) (hS a ha)
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', e, hpost, hcost, _⟩ := hm noCoins (initMS x) hpre
  have hσW : bitSize x ≤ W a := by
    have h1 := hW1 a ha
    have h2 : 2 ^ (bitSize x + 8) ≤ growL proPre (2 ^ (bitSize x + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize x + 8) < 2 ^ (W a) := lt_of_le_of_lt h2 h1
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ p.eval (bitSize x) := by
    have h0 : (initMS x).cost = 0 := rfl
    have := hT a ha; rw [h0] at hcost; rw [← hxdef] at this; omega
  obtain ⟨hrun, hout⟩ := exec_top e noOracle (p.eval (bitSize x)) q 0 hσW
    (by simpa using hW2 a ha) hc
  refine ⟨hrun, ?_⟩
  rw [hout]
  simp only [outputOf, MS.toSt]
  rw [readBlock_of_emPost _ _ hpost]
  exact hgood a ha

end KColoringFaster.ListBootstrap


