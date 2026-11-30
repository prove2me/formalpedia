-- Prove2me | Definitions.hex_6b.hex_8d.Def_HRC_CORE5
-- name    : HRC_CORE5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:38.696787+00:00
-- url     : https://prove2.me/theorems/6b8dfd81-30ba-523a-a764-5885f9faef57
-- title:
--   Hypergraph recovery library, part CORE5 (CORE, TOP)
-- statement:
--   Part `HRC_CORE5` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CORE.Main`: CORE / Main — one core run (concrete): coins, registers, decoder, failure ≤ 1/8
--
--   - `Solutions.TOP.CoreInst`: TOP / CoreInst — the amplified sketch for CORE's concrete core run
--
--   It builds on the parts `HRC_CACHE4`, `HRC_CORE3`, `HRC_CORE4`, `HRC_TOP2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_7c.hex_a0.Def_HRC_CACHE4
import Definitions.hex_c4.hex_3f.Def_HRC_CORE3
import Definitions.hex_44.hex_89.Def_HRC_CORE4
import Definitions.hex_55.hex_72.Def_HRC_TOP2

section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR HypRecov.FIN
def coreN (n r k : ℕ) : ℕ := coreNG (cacheComp n r k) (orcComp n r k) (k2Comp n r)
def coreMd (n r k : ℕ) (ρ : List Bool) : List ℕ :=
  coreMdG (cacheComp n r k) (orcComp n r k) (k2Comp n r) ρ
def coreG (n r k : ℕ) (ρ : List Bool) : ℕ → List ℕ → ℕ :=
  coreGG (cacheComp n r k) (orcComp n r k) (k2Comp n r) ρ
noncomputable def coreVals (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) : List ℕ :=
  valsOf (qid r k) (coreMd n r k ρ) (coreG n r k ρ) y
def decCore (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) : List Bool :=
  decCoreG (cacheComp n r k) (orcComp n r k) (k2Comp n r) ρ vals
theorem core_prob {n r k : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 2 ≤ k)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) :
    coinProb (fun ω : Fin (coreN n r k) → Fin 2 =>
      decCore n r k (bitsOf ω) (coreVals n r k (bitsOf ω) (net σ)) ≠ canonOut E k) ≤ 1 / 8 :=
  core_probG _ _ _ hr hrn hk (fun hk3 => cache_spec_stub hr hrn hk3) (fun hk3 => orc_spec hr hrn hk3)
    (fun _ => k2_spec hr) E hE σ hσ
theorem coreMd_pos (n r k : ℕ) (ρ : List Bool) : ∀ m ∈ coreMd n r k ρ, 0 < m :=
  md_pos_coreMdG _ _ _ ρ
theorem getD_pos {md : List ℕ} (hpos : ∀ m ∈ md, 0 < m) {i : ℕ} (hi : i < md.length) :
    0 < md.getD i 1 := by
  rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
section lin
variable {n : ℕ}
theorem valsOf_zero (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) :
    valsOf q md g (0 : Finset (Fin n) → ℤ) = List.replicate md.length 0 := by
  unfold valsOf
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact regV_zero _ _ _
theorem valsOf_add (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (hpos : ∀ m ∈ md, 0 < m)
    (y y' : Finset (Fin n) → ℤ) :
    valsOf q md g (y + y') = (List.range md.length).map fun i =>
      ((valsOf q md g y).getD i 0 + (valsOf q md g y').getD i 0) % md.getD i 1 := by
  unfold valsOf
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  rw [regV_add _ _ (getD_pos hpos hi')]
  simp [List.getD_eq_getElem?_getD, hi']
theorem valsOf_sub (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (hpos : ∀ m ∈ md, 0 < m)
    (y y' : Finset (Fin n) → ℤ) :
    valsOf q md g (y - y') = (List.range md.length).map fun i =>
      ((valsOf q md g y).getD i 0 + (md.getD i 1 - (valsOf q md g y').getD i 0)) % md.getD i 1 := by
  unfold valsOf
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  rw [regV_sub _ _ (getD_pos hpos hi')]
  simp [List.getD_eq_getElem?_getD, hi']
theorem valsOf_single (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (hpos : ∀ m ∈ md, 0 < m)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (hB : B.card = q) (Δ : ℤ) :
    valsOf q md g (y + Pi.single B Δ) = (List.range md.length).map fun i =>
      Int.toNat (((((valsOf q md g y).getD i 0 : ℕ) : ℤ) + Δ * (g i (canon B) : ℤ)) %
        (md.getD i 1 : ℤ)) := by
  unfold valsOf
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  rw [regV_single _ _ (getD_pos hpos hi') _ _ B hB]
  simp [List.getD_eq_getElem?_getD, hi']
end lin
theorem coreN_two (n r : ℕ) : coreN n r 2 = k2N n r := by
  unfold coreN coreNG; rw [if_pos rfl]; rfl
theorem coreN_ge3 {n r k : ℕ} (hk : 3 ≤ k) :
    coreN n r k = (cacheComp n r k).N + (ORC.orcCoins n r k (coreTq n k) + finN n r k) := by
  unfold coreN coreNG; rw [if_neg (by omega)]; rfl
theorem finN_le (n r k : ℕ) :
    finN n r k ≤ 42 * (FIN.finE (finP0 n r) n (k * (n - 1)) + 3) ^ 2 +
      AGM.agmL n * ((8 * AGM.agmL n + 28) * (2 * (3 * (Nat.log 2 (4 * (n * n)) + 1) + 3) +
        (FIN.finE (finP0 n r) n (k * (n - 1)) + 3))) := by
  set e := FIN.finE (finP0 n r) n (k * (n - 1))
  have hP : finPP n r k = 2 ^ e := rfl
  have hlen : lenP (finPP n r k) = e + 3 := by rw [hP]; exact lenP_two_pow e
  have hbits : finBits n r k ≤ e + 3 := by unfold finBits; rw [← hlen]; exact ORC.pBits_le_lenP _
  have hT : finT n r k = 42 * (e + 3) := by unfold finT primeTrials FIN.finS; rw [hlen]; ring
  have hd := GF.d_gfLevel_le (Nat.log 2 (4 * (n * n)) + 1)
  have hSL : finSL n r k ≤ 2 * (3 * (Nat.log 2 (4 * (n * n)) + 1) + 3) + (e + 3) := by
    unfold finSL AGM.seedLen AGM.agmLevel; rw [hlen]; omega
  unfold finN finNS finB
  rw [hT]
  have h1 : 42 * (e + 3) * finBits n r k ≤ 42 * (e + 3) ^ 2 := by
    rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ hbits
  have h2 := Nat.mul_le_mul_left (AGM.agmL n) (Nat.mul_le_mul_left (8 * AGM.agmL n + 28) hSL)
  omega
end HypRecov.CORE

end
section
open PunctSketch
namespace HypRecov.TOP
def coreSk : CoreSk :=
  ⟨CORE.coreN, CORE.coreMd, CORE.coreG, CORE.decCore⟩
def CoreSize : Prop :=
  ∃ C₀ c₀ : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), 2 ≤ r → r ≤ n → 2 ≤ k →
    CORE.coreN n r k + ((CORE.coreMd n r k ρ).map fun q => Nat.size q + 1).sum ≤
      C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀
theorem theorem_1_1_of_certs_core (hsize : CoreSize) (hcerts : ∃ C c : ℕ, Certs coreSk C c) :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r k : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 2 ≤ k → 0 < η →
      η < 1 / 4 →
      SketchGuarantee A C c n r k (n * r * k) η (qid r k) (fun E out => IsCorrect E k out) :=
  theorem_1_1_of_certs coreSk (fun n r k ρ => CORE.coreMd_pos n r k ρ) hsize
    (fun n r k hr hrn hk E hE σ hσ => CORE.core_prob hr hrn hk E hE σ hσ) hcerts
end HypRecov.TOP

end


