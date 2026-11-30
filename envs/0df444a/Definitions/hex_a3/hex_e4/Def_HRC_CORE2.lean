-- Prove2me | Definitions.hex_a3.hex_e4.Def_HRC_CORE2
-- name    : HRC_CORE2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:57:23.378774+00:00
-- url     : https://prove2.me/theorems/a3e4512c-378b-5c3e-902b-0af2b35e4b90
-- title:
--   Hypergraph recovery library, part CORE2 (CORE)
-- statement:
--   Part `HRC_CORE2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CORE.Comp`: CORE / Comp — component interfaces (cache, oracle, k = 2 branch) and their probability contracts
--
--   - `Solutions.CORE.FinDefs`: CORE / FinDefs — the final-forest component in the register convention (computable)
--
--   - `Solutions.CORE.Dec`: CORE / Dec — one core run: coin layout, registers, decoder (generic in the components)
--
--   - `Solutions.CORE.FinC`: CORE / FinC — the final-forest component: register realization and probability bound
--
--   - `Solutions.CORE.Prob`: CORE / Prob — failure probability of one core run ≤ 1/8 (generic in the component contracts)
--
--   - `Solutions.CORE.K2Defs`: CORE / K2Defs — the k = 2 component in the register convention (computable)
--
--   It builds on the parts `HRC_AGM1`, `HRC_ALG2`, `HRC_CORE1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_f9.hex_10.Def_HypRecov_IsValidStream
import Definitions.hex_f5.hex_e2.Def_HypRecov_qid
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb
import Definitions.hex_30.hex_bd.Def_HRC_AGM1
import Definitions.hex_0a.hex_e1.Def_HRC_ALG2
import Definitions.hex_3d.hex_26.Def_HRC_CORE1

section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR
structure CacheC (n r k : ℕ) : Type 1 where
  F : Type
  fld : Field F
  deq : DecidableEq F
  N : ℕ
  md : List Bool → List ℕ
  g : List Bool → ℕ → List ℕ → ℕ
  dec : List Bool → List ℕ → Option (Iface F)
  md_pos : ∀ ρ, ∀ m ∈ md ρ, 0 < m
attribute [instance] CacheC.fld CacheC.deq
instance (n r k : ℕ) : Inhabited (CacheC n r k) :=
  ⟨{ F := ZMod 2, fld := inferInstance, deq := inferInstance, N := 0, md := fun _ => [],
     g := fun _ _ _ => 0, dec := fun _ _ => none, md_pos := by simp }⟩
structure OrcC (n r k : ℕ) : Type where
  N : ℕ
  md : List Bool → List ℕ
  g : List Bool → ℕ → List ℕ → ℕ
  query : List Bool → List ℕ → List (List ℕ) → List ℕ → Option (List (List ℕ))
  md_pos : ∀ ρ, ∀ m ∈ md ρ, 0 < m
structure K2C (n r : ℕ) : Type where
  N : ℕ
  md : List Bool → List ℕ
  g : List Bool → ℕ → List ℕ → ℕ
  dec : List Bool → List ℕ → List Bool
  md_pos : ∀ ρ, ∀ m ∈ md ρ, 0 < m
instance (n r : ℕ) : Inhabited (K2C n r) :=
  ⟨{ N := 0, md := fun _ => [], g := fun _ _ _ => 0, dec := fun _ _ => [], md_pos := by simp }⟩
def CacheSpec {n r k : ℕ} (C : CacheC n r k) (ε : ℝ) : Prop :=
  ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) →
    ∀ σ : List (Finset (Fin n) × ℤ), IsValidStream E (qid r k) σ →
      coinProb (fun ω : Fin C.N → Fin 2 => ¬ ∃ I, C.dec (bitsOf ω)
        (valsOf (qid r k) (C.md (bitsOf ω)) (C.g (bitsOf ω)) (net σ)) = some I ∧ Good n r k E I) ≤ ε
def OrcSpec {n r k : ℕ} (O : OrcC n r k) (δ : ℝ) : Prop :=
  ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) →
    ∀ σ : List (Finset (Fin n) × ℤ), IsValidStream E (qid r k) σ →
      ∀ D : List (List ℕ), Genuine n k E D → ∀ S : List ℕ,
        coinProb (fun ω : Fin O.N → Fin 2 => O.query (bitsOf ω)
          (valsOf (qid r k) (O.md (bitsOf ω)) (O.g (bitsOf ω)) (net σ)) D S ≠
            idealOrc n (k - 1) E D S) ≤ δ
def K2Spec {n r : ℕ} (K : K2C n r) (ε : ℝ) : Prop :=
  ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) →
    ∀ σ : List (Finset (Fin n) × ℤ), IsValidStream E (qid r 2) σ →
      coinProb (fun ω : Fin K.N → Fin 2 => K.dec (bitsOf ω)
        (valsOf (qid r 2) (K.md (bitsOf ω)) (K.g (bitsOf ω)) (net σ)) ≠ FIN.canonOut E 2) ≤ ε
end HypRecov.CORE

end
section
namespace HypRecov.CORE
open HypRecov.PR HypRecov.AGM HypRecov.GF
def finB (n : ℕ) : ℕ := 8 * agmL n + 28
def finD1 (n : ℕ) : ℕ := d (agmLevel n) + 1
def finP0 (n r : ℕ) : ℕ := 256 * agmL n * n ^ 3 * finB n * finD1 n + n * n + r + 1
def finPP (n r k : ℕ) : ℕ := FIN.finP (finP0 n r) n (k * (n - 1))
def finT (n r k : ℕ) : ℕ := primeTrials (finPP n r k) FIN.finS
def finBits (n r k : ℕ) : ℕ := primeBits (finPP n r k)
def finSL (n r k : ℕ) : ℕ := seedLen (agmLevel n) (lenP (finPP n r k))
def finNS (n r k : ℕ) : ℕ := agmL n * (finB n * finSL n r k)
def finN (n r k : ℕ) : ℕ := finT n r k * finBits n r k + finNS n r k
def finNR (n : ℕ) : ℕ := n * agmL n * finB n * finD1 n * 3
@[irreducible] def finPrimeL (n r k : ℕ) (ρ : List Bool) : ℕ :=
  pickPrime (finPP n r k) (finBits n r k) (finT n r k)
    (fun i j => if ρ.getD (i.val * finBits n r k + j.val) false then 1 else 0)
def finSeeds (n r k : ℕ) (ρ : List Bool) : List (List (List Bool)) :=
  cutSeeds (agmL n) (finB n) (finSL n r k) (ρ.drop (finT n r k * finBits n r k))
def triC {p : ℕ} (c : ℕ) (t : Tri p) : ZMod p := if c = 0 then t.1 else if c = 1 then t.2.1 else t.2.2
def indW (p : ℕ) (A : List ℕ) (u v : ℕ) : ZMod p := if u ∈ A ∧ v ∈ A then 1 else 0
def pairInv (p r q : ℕ) : ZMod p := (((r - 2).choose (q - 2) : ℕ) : ZMod p)⁻¹
def fEntry (p n l : ℕ) (seeds : List (List (List Bool))) (W : ℕ → ℕ → ZMod p) (a φ ρ j c : ℕ) :
    ZMod p :=
  triC c (meas p l (n * n) (seedAt seeds φ ρ) (inc n (List.range n) W a) j)
def fIdx (L B D1 a φ ρ j c : ℕ) : ℕ := (((a * L + φ) * B + ρ) * D1 + j) * 3 + c
def gZ (p n l L B D1 r q : ℕ) (seeds : List (List (List Bool))) (i : ℕ) (A : List ℕ) : ZMod p :=
  pairInv p r q * fEntry p n l seeds (indW p A) (i / 3 / D1 / B / L) (i / 3 / D1 / B % L)
    (i / 3 / D1 % B) (i / 3 % D1) (i % 3)
def finMd (n r k : ℕ) (ρ : List Bool) : List ℕ := List.replicate (finNR n) (finPrimeL n r k ρ)
def finG (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  (gZ (finPrimeL n r k ρ) n (agmLevel n) (agmL n) (finB n) (finD1 n) r (qid r k) (finSeeds n r k ρ)
    i A).val
def triOf {p : ℕ} (vals : List ℕ) (i : ℕ) : Tri p :=
  ((vals.getD i 0 : ZMod p), (vals.getD (i + 1) 0 : ZMod p), (vals.getD (i + 2) 0 : ZMod p))
def unflat (p n L B D1 : ℕ) (vals : List ℕ) : List (Regs p) :=
  (List.range n).map fun a => (List.range L).map fun φ => (List.range B).map fun ρ =>
    (List.range D1).map fun j => triOf vals (fIdx L B D1 a φ ρ j 0)
def finDecF (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  FIN.finComp n (agmLevel n) (agmL n) (finB n) (finPrimeL n r k ρ) (finSeeds n r k ρ)
    (unflat (finPrimeL n r k ρ) n (agmL n) (finB n) (finD1 n) vals) D
end HypRecov.CORE

end
section
namespace HypRecov.CORE
open HypRecov.ALG
variable {n r k : ℕ}
def coreTq (n k : ℕ) : ℕ := Bpass n k * (n * n)
def decK3 (n r k : ℕ) {F : Type} [Field F] [DecidableEq F] (oI : Option (Iface F))
    (orc : List (List ℕ) → List ℕ → Option (List (List ℕ)))
    (fin : List (List ℕ) → Option (List ℕ)) : List Bool :=
  match oI with
  | none => []
  | some I =>
    match alg1Dec n r k I orc with
    | none => []
    | some D =>
      match fin D with
      | none => []
      | some labs => FIN.finalOut n k D labs
def coreNG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) : ℕ :=
  if k = 2 then K.N else C.N + (O.N + finN n r k)
def blkC (C : CacheC n r k) (ρ : List Bool) : List Bool := ρ.take C.N
def blkO (C : CacheC n r k) (O : OrcC n r k) (ρ : List Bool) : List Bool := (ρ.drop C.N).take O.N
def blkF (C : CacheC n r k) (O : OrcC n r k) (ρ : List Bool) : List Bool := (ρ.drop C.N).drop O.N
def coreMdG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (ρ : List Bool) : List ℕ :=
  if k = 2 then K.md ρ else
    C.md (blkC C ρ) ++ (O.md (blkO C O ρ) ++ finMd n r k (blkF C O ρ))
def coreGG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (ρ : List Bool) :
    ℕ → List ℕ → ℕ :=
  if k = 2 then K.g ρ else
    catG (C.md (blkC C ρ)).length (C.g (blkC C ρ))
      (catG (O.md (blkO C O ρ)).length (O.g (blkO C O ρ)) (finG n r k (blkF C O ρ)))
noncomputable def coreValsG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (ρ : List Bool)
    (y : Finset (Fin n) → ℤ) : List ℕ :=
  valsOf (qid r k) (coreMdG C O K ρ) (coreGG C O K ρ) y
def decCoreG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (ρ : List Bool) (vals : List ℕ) :
    List Bool :=
  if k = 2 then K.dec ρ vals else
    let a := (C.md (blkC C ρ)).length
    let b := (O.md (blkO C O ρ)).length
    decK3 n r k (C.dec (blkC C ρ) (vals.take a)) (O.query (blkO C O ρ) ((vals.drop a).take b))
      (finDecF n r k (blkF C O ρ) ((vals.drop a).drop b))
theorem decK3_eq {F : Type} [Field F] [DecidableEq F] {oI : Option (Iface F)} {I : Iface F}
    {orc : List (List ℕ) → List ℕ → Option (List (List ℕ))} {fin : List (List ℕ) → Option (List ℕ)}
    {D : List (List ℕ)} {labs : List ℕ} (h1 : oI = some I) (h2 : alg1Dec n r k I orc = some D)
    (h3 : fin D = some labs) : decK3 n r k oI orc fin = FIN.finalOut n k D labs := by
  subst h1; simp [decK3, h2, h3]
theorem md_pos_coreMdG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (ρ : List Bool) :
    ∀ m ∈ coreMdG C O K ρ, 0 < m := by
  intro m hm
  unfold coreMdG at hm
  split_ifs at hm
  · exact K.md_pos _ _ hm
  · simp only [List.mem_append] at hm
    rcases hm with h | h | h
    · exact C.md_pos _ _ h
    · exact O.md_pos _ _ h
    · unfold finMd at h
      rw [List.eq_of_mem_replicate h]
      unfold finPrimeL
      exact (PR.pickPrime_prime _ _ _ _).pos
end HypRecov.CORE

end
section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR HypRecov.AGM HypRecov.GF HypRecov.FIN Finset
theorem bitsOf_split (a b : ℕ) (ω : Fin (a + b) → Fin 2) :
    bitsOf ω = bitsOf (splitAppend a b ω).1 ++ bitsOf (splitAppend a b ω).2 := by
  unfold bitsOf splitAppend
  rw [List.ofFn_add]
  rfl
theorem length_bitsOf {N : ℕ} (ω : Fin N → Fin 2) : (bitsOf ω).length = N := by simp [bitsOf]
theorem getD_bitsOf {N : ℕ} (ω : Fin N → Fin 2) (i : ℕ) (hi : i < N) :
    (bitsOf ω).getD i false = decide ((ω ⟨i, hi⟩).val = 1) := by
  simp [bitsOf, List.getD_eq_getElem?_getD, hi]
theorem fin2_ite (x : Fin 2) : (if decide (x.val = 1) = true then (1 : Fin 2) else 0) = x := by
  fin_cases x <;> rfl
theorem coinProb_bits_split (a b : ℕ) (A : List Bool → Prop) :
    coinProb (fun ω : Fin (a + b) → Fin 2 => A (bitsOf ω)) =
      coinProb (fun x : (Fin a → Fin 2) × (Fin b → Fin 2) => A (bitsOf x.1 ++ bitsOf x.2)) := by
  rw [← coinProb_comp_equiv (splitAppendEquiv (Fin 2) a b)
    (fun x : (Fin a → Fin 2) × (Fin b → Fin 2) => A (bitsOf x.1 ++ bitsOf x.2))]
  apply coinProb_congr
  intro ω
  rw [bitsOf_split a b ω]
  rfl
theorem coinProb_bits_cast {N N' : ℕ} (h : N = N') (A : List Bool → Prop) :
    coinProb (fun ω : Fin N → Fin 2 => A (bitsOf ω)) =
      coinProb (fun ω : Fin N' → Fin 2 => A (bitsOf ω)) := by
  subst h; rfl
theorem divmod_aux {x y m : ℕ} (hy : y < m) : (x * m + y) / m = x ∧ (x * m + y) % m = y := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
theorem lt_mul_aux {x y X m : ℕ} (hx : x < X) (hy : y < m) : x * m + y < X * m := by
  calc x * m + y < x * m + m := by omega
    _ = (x + 1) * m := by ring
    _ ≤ X * m := Nat.mul_le_mul_right _ hx
theorem fIdx_lt {n L B D1 a φ ρ j c : ℕ} (ha : a < n) (hφ : φ < L) (hρ : ρ < B) (hj : j < D1)
    (hc : c < 3) : fIdx L B D1 a φ ρ j c < n * L * B * D1 * 3 :=
  lt_mul_aux (lt_mul_aux (lt_mul_aux (lt_mul_aux ha hφ) hρ) hj) hc
theorem fIdx_decode {L B D1 a φ ρ j c : ℕ} (hφ : φ < L) (hρ : ρ < B) (hj : j < D1) (hc : c < 3) :
    fIdx L B D1 a φ ρ j c / 3 / D1 / B / L = a ∧ fIdx L B D1 a φ ρ j c / 3 / D1 / B % L = φ ∧
      fIdx L B D1 a φ ρ j c / 3 / D1 % B = ρ ∧ fIdx L B D1 a φ ρ j c / 3 % D1 = j ∧
        fIdx L B D1 a φ ρ j c % 3 = c := by
  obtain ⟨h1, h2⟩ := divmod_aux (x := ((a * L + φ) * B + ρ) * D1 + j) hc
  obtain ⟨h3, h4⟩ := divmod_aux (x := (a * L + φ) * B + ρ) hj
  obtain ⟨h5, h6⟩ := divmod_aux (x := a * L + φ) hρ
  obtain ⟨h7, h8⟩ := divmod_aux (x := a) hφ
  unfold fIdx
  refine ⟨?_, ?_, ?_, ?_, h2⟩
  · rw [h1, h3, h5, h7]
  · rw [h1, h3, h5, h8]
  · rw [h1, h3, h6]
  · rw [h1, h4]
section lin
variable {p : ℕ} {ι : Type*}
theorem inc_sum (T : Finset ι) (f : ι → ZMod p) (W : ι → ℕ → ℕ → ZMod p) (n : ℕ) (U : List ℕ)
    (a i : ℕ) :
    inc n U (fun u v => ∑ b ∈ T, f b * W b u v) a i = ∑ b ∈ T, f b * inc n U (W b) a i := by
  unfold inc
  split_ifs <;> simp [Finset.sum_neg_distrib, mul_neg]
theorem meas_sum (T : Finset ι) (f : ι → ZMod p) (x : ι → ℕ → ZMod p) (l N : ℕ) (s : List Bool)
    (j : ℕ) :
    meas p l N s (fun i => ∑ b ∈ T, f b * x b i) j = ∑ b ∈ T, f b • meas p l N s (x b) j := by
  unfold meas
  simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm
theorem triC_sum (T : Finset ι) (f : ι → ZMod p) (t : ι → Tri p) (c : ℕ) :
    triC c (∑ b ∈ T, f b • t b) = ∑ b ∈ T, f b * triC c (t b) := by
  unfold triC
  split_ifs <;> simp [Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
theorem fEntry_sum (T : Finset ι) (f : ι → ZMod p) (W : ι → ℕ → ℕ → ZMod p) (n l : ℕ)
    (seeds : List (List (List Bool))) (a φ ρ j c : ℕ) :
    fEntry p n l seeds (fun u v => ∑ b ∈ T, f b * W b u v) a φ ρ j c =
      ∑ b ∈ T, f b * fEntry p n l seeds (W b) a φ ρ j c := by
  unfold fEntry
  have : inc n (List.range n) (fun u v => ∑ b ∈ T, f b * W b u v) a =
      fun i => ∑ b ∈ T, f b * inc n (List.range n) (W b) a i := funext (inc_sum T f W n _ a)
  rw [this, meas_sum, triC_sum]
theorem inc_congr {n : ℕ} {W W' : ℕ → ℕ → ZMod p} (hW : ∀ u v, u < n → v < n → W u v = W' u v)
    (a : ℕ) : inc n (List.range n) W a = inc n (List.range n) W' a := by
  funext i
  unfold inc
  by_cases h : i / n < i % n ∧ i / n ∈ List.range n ∧ i % n ∈ List.range n
  · rw [if_pos h, if_pos h, hW _ _ (List.mem_range.1 h.2.1) (List.mem_range.1 h.2.2)]
  · rw [if_neg h, if_neg h]
theorem fEntry_congr {n l : ℕ} (seeds : List (List (List Bool))) {W W' : ℕ → ℕ → ZMod p}
    (hW : ∀ u v, u < n → v < n → W u v = W' u v) (a φ ρ j c : ℕ) :
    fEntry p n l seeds W a φ ρ j c = fEntry p n l seeds W' a φ ρ j c := by
  unfold fEntry; rw [inc_congr hW]
end lin
theorem mem_canon {n : ℕ} (B : Finset (Fin n)) {u : ℕ} (hu : u < n) :
    u ∈ canon B ↔ (⟨u, hu⟩ : Fin n) ∈ B := by
  simp [canon, hu]
theorem pairW_eq (p r q n : ℕ) (y : Finset (Fin n) → ℤ) (u v : ℕ) (hu : u < n) (hv : v < n) :
    pairW p r q n y u v = ∑ B : Finset (Fin n),
      ((y B : ZMod p) * (if B.card = q then pairInv p r q else 0)) * indW p (canon B) u v := by
  unfold pairW
  have hpc : (univ : Finset (Fin n)).powersetCard q =
      (univ : Finset (Finset (Fin n))).filter (fun B => B.card = q) := by
    ext B; simp [mem_powersetCard]
  rw [dif_pos ⟨hu, hv⟩, Finset.sum_mul, Finset.sum_filter, hpc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [indW, mem_canon B hu, mem_canon B hv, pairInv]
  split_ifs <;> simp_all
theorem cast_getD_vals {p : ℕ} [NeZero p] (n l L Bg D1 r q : ℕ) (seeds : List (List (List Bool)))
    (y : Finset (Fin n) → ℤ) {a φ ρ j c : ℕ} (ha : a < n) (hφ : φ < L) (hρ : ρ < Bg)
    (hj : j < D1) (hc : c < 3) :
    (((valsOf q (List.replicate (n * L * Bg * D1 * 3) p)
        (fun i A => (gZ p n l L Bg D1 r q seeds i A).val) y).getD
          (fIdx L Bg D1 a φ ρ j c) 0 : ℕ) : ZMod p) =
      fEntry p n l seeds (pairW p r q n y) a φ ρ j c := by
  have hlt := fIdx_lt ha hφ hρ hj hc
  have hmd : (List.replicate (n * L * Bg * D1 * 3) p).getD (fIdx L Bg D1 a φ ρ j c) 1 = p := by
    simp [List.getD_eq_getElem?_getD, hlt]
  obtain ⟨d1, d2, d3, d4, d5⟩ := fIdx_decode (a := a) hφ hρ hj hc
  rw [getD_valsOf _ _ _ _ (by simpa using hlt), hmd, cast_regV, Int.cast_sum,
    fEntry_congr seeds (fun u v hu hv => pairW_eq p r q n y u v hu hv), fEntry_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hg : gZ p n l L Bg D1 r q seeds (fIdx L Bg D1 a φ ρ j c) (canon B) =
      pairInv p r q * fEntry p n l seeds (indW p (canon B)) a φ ρ j c := by
    unfold gZ; rw [d1, d2, d3, d4, d5]
  split_ifs
  · rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hg]; ring
  · simp
theorem unflat_vals {p : ℕ} [NeZero p] (n l L Bg r q : ℕ) (seeds : List (List (List Bool)))
    (y : Finset (Fin n) → ℤ) :
    unflat p n L Bg (d l + 1) (valsOf q (List.replicate (n * L * Bg * (d l + 1) * 3) p)
        (fun i A => (gZ p n l L Bg (d l + 1) r q seeds i A).val) y) =
      allRegs p n l L Bg (pairW p r q n y) seeds := by
  unfold unflat allRegs vertexRegs measRows
  apply List.map_congr_left; intro a ha
  apply List.map_congr_left; intro φ hφ
  apply List.map_congr_left; intro ρ hρ
  apply List.map_congr_left; intro j hj
  rw [List.mem_range] at ha hφ hρ hj
  have e0 := cast_getD_vals (p := p) n l L Bg (d l + 1) r q seeds y (c := 0) ha hφ hρ hj (by norm_num)
  have e1 := cast_getD_vals (p := p) n l L Bg (d l + 1) r q seeds y (c := 1) ha hφ hρ hj (by norm_num)
  have e2 := cast_getD_vals (p := p) n l L Bg (d l + 1) r q seeds y (c := 2) ha hφ hρ hj (by norm_num)
  have i1 : fIdx L Bg (d l + 1) a φ ρ j 0 + 1 = fIdx L Bg (d l + 1) a φ ρ j 1 := by
    unfold fIdx; omega
  have i2 : fIdx L Bg (d l + 1) a φ ρ j 0 + 2 = fIdx L Bg (d l + 1) a φ ρ j 2 := by
    unfold fIdx; omega
  simp only [triOf]
  rw [i1, i2, e0, e1, e2]
  simp [fEntry, triC]
theorem finPrimeL_prime (n r k : ℕ) (ρ : List Bool) : (finPrimeL n r k ρ).Prime := by
  unfold finPrimeL; exact pickPrime_prime _ _ _ _
theorem finDecF_vals (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) (D : List (List ℕ)) :
    finDecF n r k ρ (valsOf (qid r k) (finMd n r k ρ) (finG n r k ρ) y) D =
      finComp n (agmLevel n) (agmL n) (finB n) (finPrimeL n r k ρ) (finSeeds n r k ρ)
        (finRegsY (finPrimeL n r k ρ) r (qid r k) n (agmLevel n) (agmL n) (finB n)
          (finSeeds n r k ρ) y) D := by
  have : NeZero (finPrimeL n r k ρ) := ⟨(finPrimeL_prime n r k ρ).ne_zero⟩
  unfold finDecF finRegsY finMd finG finNR finD1
  rw [unflat_vals]
theorem finPrimeL_bits (n r k : ℕ) (ω : Fin (finN n r k) → Fin 2) :
    finPrimeL n r k (bitsOf ω) = finPrime (finPP n r k)
      (coinBlock (finT n r k) (finBits n r k)
        (splitAppend (finT n r k * finBits n r k) (finNS n r k) ω).1) := by
  unfold finPrimeL finPrime
  congr 1
  funext i j
  have hlt := block_index_lt i j
  rw [getD_bitsOf ω _ (by unfold finN; omega)]
  exact fin2_ite _
theorem finSeeds_bits (n r k : ℕ) (ω : Fin (finN n r k) → Fin 2) :
    finSeeds n r k (bitsOf ω) = cutSeeds (agmL n) (finB n) (finSL n r k)
      (bitsOf (splitAppend (finT n r k * finBits n r k) (finNS n r k) ω).2) := by
  unfold finSeeds
  show cutSeeds _ _ _ (List.drop _ (@bitsOf (finT n r k * finBits n r k + finNS n r k) ω)) = _
  rw [bitsOf_split (finT n r k * finBits n r k) (finNS n r k) ω, List.drop_left' (length_bitsOf _)]
theorem fAdjB_comm (F : List (ℕ × ℕ)) (x y : ℕ) : fAdjB F x y = fAdjB F y x := by
  unfold fAdjB
  congr 1
  funext e
  exact Bool.or_comm _ _
theorem rtg_of_FR {F : List (ℕ × ℕ)} {x y : ℕ} (h : FR F x y) :
    Relation.ReflTransGen (fun a b => fAdjB F a b = true) x y := by
  induction h with
  | rel a b hab =>
    exact Relation.ReflTransGen.single (List.any_eq_true.2 ⟨(a, b), hab, by simp⟩)
  | refl => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact rtg_symm (fun a b h => by rwa [fAdjB_comm]) ih
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
theorem forestOK_of_sf {p n : ℕ} {W : ℕ → ℕ → ZMod p} {F : List (ℕ × ℕ)}
    (h : IsSpanningForest (sAdj (List.range n) W) (List.range n) F) : ForestOK n W F := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨fun e he => ?_, fun u v huv hv hW => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h1 e he
    exact ⟨List.mem_range.1 a1, List.mem_range.1 a2, a3, a4⟩
  · have hu : u ∈ List.range n := List.mem_range.2 (by omega)
    have hs : sAdj (List.range n) W u v :=
      ⟨hu, List.mem_range.2 hv, by omega, by rwa [min_eq_left huv.le, max_eq_right huv.le]⟩
    exact rtg_of_FR ((h2 u hu v (List.mem_range.2 hv)).2 (Relation.EqvGen.rel _ _ hs))
theorem agm_num (n p : ℕ) (hp : 256 * agmL n * n ^ 3 * finB n * finD1 n ≤ p) (hp0 : 0 < p) :
    (agmL n : ℝ) * ((n : ℝ) * ((13 / 16 : ℝ) ^ finB n + (finB n : ℝ) *
      (((d (agmLevel n) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) / p)))) ≤ 1 / 64 := by
  set L := agmL n with hLdef
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hn : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  have hB : finB n = 4 * (2 * L + 7) := by unfold finB; ring
  set x : ℝ := (1 / 2 : ℝ) ^ L with hx
  have hx0 : 0 ≤ x := by positivity
  have hPx : (2 : ℝ) ^ L * x = 1 := by rw [hx, ← mul_pow]; norm_num
  have t1 : (13 / 16 : ℝ) ^ finB n ≤ x * x / 128 := by
    rw [hB, pow_mul]
    calc ((13 / 16 : ℝ) ^ 4) ^ (2 * L + 7) ≤ (1 / 2) ^ (2 * L + 7) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = x * x / 128 := by rw [hx, pow_add, mul_comm 2 L, pow_mul]; ring
  have hLr : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast hL.le
  have hnr : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.le
  have hpR : (256 * L * n ^ 3 * finB n * finD1 n : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp0
  have hD1 : (finD1 n : ℝ) = (d (agmLevel n) : ℝ) + 1 := by unfold finD1; push_cast; ring
  have part1 : (L : ℝ) * n * (13 / 16 : ℝ) ^ finB n ≤ 1 / 128 := by
    calc (L : ℝ) * n * (13 / 16 : ℝ) ^ finB n ≤ 2 ^ L * 2 ^ L * (x * x / 128) := by
          apply mul_le_mul (mul_le_mul hLr hnr (by positivity) (by positivity)) t1 (by positivity)
            (by positivity)
      _ = (2 ^ L * x) * (2 ^ L * x) / 128 := by ring
      _ = 1 / 128 := by rw [hPx]; norm_num
  have part2 : (L : ℝ) * (n * ((finB n : ℝ) * (((d (agmLevel n) : ℝ) + 1) *
      (2 * ((n * n : ℕ) : ℝ) / p)))) ≤ 1 / 128 := by
    rw [← hD1]
    have e : (L : ℝ) * (n * ((finB n : ℝ) * ((finD1 n : ℝ) * (2 * ((n * n : ℕ) : ℝ) / p)))) =
        (256 * L * n ^ 3 * finB n * finD1 n : ℝ) / p / 128 := by
      push_cast; field_simp; ring
    rw [e, div_le_div_iff_of_pos_right (by norm_num), div_le_one hpos]
    exact hpR
  have : (L : ℝ) * ((n : ℝ) * ((13 / 16 : ℝ) ^ finB n + (finB n : ℝ) *
      (((d (agmLevel n) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) / p)))) =
      (L : ℝ) * n * (13 / 16 : ℝ) ^ finB n + (L : ℝ) * (n * ((finB n : ℝ) *
        (((d (agmLevel n) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) / p)))) := by ring
  rw [this]
  linarith
theorem agmSpec_fin (n r k : ℕ) :
    AGMSpec n (agmLevel n) (agmL n) (finB n) (finPP n r k)
      (fun ω2 : Fin (finNS n r k) → Fin 2 => cutSeeds (agmL n) (finB n) (finSL n r k) (bitsOf ω2))
      (1 / 64) := by
  intro p hp hPp hp4 W
  have : Fact p.Prime := ⟨hp⟩
  have hP0 : finP0 n r < finPP n r k := (finE_bound _ _ _).2.1
  have hP0' : 256 * agmL n * n ^ 3 * finB n * finD1 n + n * n ≤ p := by
    unfold finP0 at hP0; omega
  have hz : p ≤ 2 ^ lenP (finPP n r k) := by have := lenP_spec (finPP n r k); omega
  have h := forest_bad_le_flat n (agmLevel n) (agmL n) (finB n) (lenP (finPP n r k)) (List.range n)
    List.nodup_range (fun u hu => List.mem_range.1 hu) W (by omega) (four_nn_le_agmLevel n) hz
    (by rw [List.length_range]; exact Nat.lt_pow_succ_log_self (by norm_num) n)
  refine (coinProb_mono ?_).trans (h.trans ?_)
  · intro ω hω hsf
    exact hω (forestOK_of_sf hsf)
  · rw [List.length_range]
    exact agm_num n p (by omega) hp.pos
theorem two_le_qid {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) : 2 ≤ qid r k := by
  unfold qid
  have : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
  omega
theorem fin_prob {n r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E (qid r k) σ)
    (D : List (List ℕ)) (hD : GoodD E D) (hDl : D.length ≤ k * (n - 1)) :
    coinProb (fun ω : Fin (finN n r k) → Fin 2 => finDecF n r k (bitsOf ω)
      (valsOf (qid r k) (finMd n r k (bitsOf ω)) (finG n r k (bitsOf ω)) (net σ)) D ≠
        some (trueLabs n (E \ toFam n D))) ≤ 1 / 32 := by
  have hq : 2 ≤ qid r k := two_le_qid hr hk
  have hqr : qid r k ≤ r := min_le_left _ _
  have hrP : r < finP0 n r := by unfold finP0; omega
  have key := finComp_prob_concrete (n := n)
    (fun ω2 : Fin (finNS n r k) → Fin 2 => cutSeeds (agmL n) (finB n) (finSL n r k) (bitsOf ω2))
    (r := r) (q := qid r k) (l := agmLevel n) (L := agmL n) (B := finB n) (P0 := finP0 n r)
    (Fmax := k * (n - 1)) E hE hq hqr hrP σ hσ D hD hDl (1 / 64) (agmSpec_fin n r k) (by norm_num)
  let e : (Fin (finN n r k) → Fin 2) ≃ PCoin (finPP n r k) × (Fin (finNS n r k) → Fin 2) :=
    (splitAppendEquiv (Fin 2) (finT n r k * finBits n r k) (finNS n r k)).trans
      (Equiv.prodCongr (coinBlockEquiv (Fin 2) (finT n r k) (finBits n r k)) (Equiv.refl _))
  refine le_trans (le_of_eq ?_) (((coinProb_comp_equiv e _).trans_le key).trans (by norm_num))
  apply coinProb_congr
  intro ω
  rw [finDecF_vals, finPrimeL_bits, finSeeds_bits]
  rfl
end HypRecov.CORE

end
section
open PunctSketch
namespace HypRecov.CORE
open HypRecov.ALG HypRecov.PR HypRecov.FIN
variable {n r k : ℕ}
theorem list_sum_le {α : Type*} (l : List α) (f : α → ℝ) (δ : ℝ) (h : ∀ x ∈ l, f x ≤ δ) :
    (l.map f).sum ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    push_cast; linarith
theorem coreTq_pos (hn : 1 ≤ n) : 0 < coreTq n k := by
  unfold coreTq Bpass; positivity
theorem orc_alg_bound {Ω : Type*} [Fintype Ω] {F : Type} [Field F] [DecidableEq F]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hk3 : 3 ≤ k) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (I : Iface F) (hG : Good n r k E I)
    (orc : Ω → List (List ℕ) → List ℕ → Option (List (List ℕ))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ D, Genuine n k E D → ∀ S, coinProb (fun ω => orc ω D S ≠ idealOrc n (k - 1) E D S) ≤ δ) :
    coinProb (fun ω => (alg1 n r k I (orc ω)).1 ≠ (alg1 n r k I (idealOrc n (k - 1) E)).1) ≤
      (coreTq n k : ℝ) * δ := by
  have h := coinProb_run_ne_le (Ω := Ω) (Q := List (List ℕ) × List ℕ) (Ans := Option (List (List ℕ)))
    (fun f => (alg1 n r k I (fun D S => f (D, S))).2) (fun f => (alg1 n r k I (fun D S => f (D, S))).1)
    (fun f g hfg => by
      rw [alg1_local (orc := fun D S => f (D, S)) (orc' := fun D S => g (D, S)) (fun q hq => hfg q hq)])
    (fun ω q => orc ω q.1 q.2) (fun q => idealOrc n (k - 1) E q.1 q.2)
  refine h.trans ?_
  obtain ⟨hgen, hlen⟩ := alg1_transcript hr hrn hk3 hE hG
  refine (list_sum_le _ _ δ (fun q hq' => hq q.1 (hgen q hq') q.2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  exact_mod_cast hlen (idealOrc n (k - 1) E)
noncomputable def cacheOut (C : CacheC n r k) (σ : List (Finset (Fin n) × ℤ)) (ωc : Fin C.N → Fin 2) :
    Option (Iface C.F) :=
  C.dec (bitsOf ωc) (valsOf (qid r k) (C.md (bitsOf ωc)) (C.g (bitsOf ωc)) (net σ))
noncomputable def orcOut (O : OrcC n r k) (σ : List (Finset (Fin n) × ℤ)) (ωo : Fin O.N → Fin 2) :
    List (List ℕ) → List ℕ → Option (List (List ℕ)) :=
  O.query (bitsOf ωo) (valsOf (qid r k) (O.md (bitsOf ωo)) (O.g (bitsOf ωo)) (net σ))
noncomputable def finOut (n r k : ℕ) (σ : List (Finset (Fin n) × ℤ)) (ωf : Fin (finN n r k) → Fin 2)
    (D : List (List ℕ)) : Option (List ℕ) :=
  finDecF n r k (bitsOf ωf) (valsOf (qid r k) (finMd n r k (bitsOf ωf)) (finG n r k (bitsOf ωf)) (net σ)) D
def goodC (C : CacheC n r k) (E : Finset (Finset (Fin n))) (σ : List (Finset (Fin n) × ℤ))
    (c : Fin C.N → Fin 2) : Prop :=
  ∃ I, cacheOut C σ c = some I ∧ Good n r k E I
def badO (C : CacheC n r k) (O : OrcC n r k) (E : Finset (Finset (Fin n)))
    (σ : List (Finset (Fin n) × ℤ)) (c : Fin C.N → Fin 2) (o : Fin O.N → Fin 2) : Prop :=
  ∃ I, cacheOut C σ c = some I ∧ Good n r k E I ∧
    (alg1 n r k I (orcOut O σ o)).1 ≠ (alg1 n r k I (idealOrc n (k - 1) E)).1
def badF (C : CacheC n r k) (E : Finset (Finset (Fin n))) (σ : List (Finset (Fin n) × ℤ))
    (c : Fin C.N → Fin 2) (f : Fin (finN n r k) → Fin 2) : Prop :=
  ∃ I, cacheOut C σ c = some I ∧ Good n r k E I ∧ ∃ D,
    (alg1 n r k I (idealOrc n (k - 1) E)).1 = some D ∧ Genuine n k E D ∧
      finOut n r k σ f D ≠ some (trueLabs n (E \ toFam n D))
theorem k3_sub (C : CacheC n r k) (O : OrcC n r k) (hr : 2 ≤ r) (hrn : r ≤ n) (hk3 : 3 ≤ k)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (c : Fin C.N → Fin 2) (o : Fin O.N → Fin 2) (f : Fin (finN n r k) → Fin 2)
    (hne : decK3 n r k (cacheOut C σ c) (orcOut O σ o) (finOut n r k σ f) ≠ canonOut E k) :
    (¬ goodC C E σ c ∨ badO C O E σ c o) ∨ badF C E σ c f := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨⟨⟨I, hI, hGood⟩, hB⟩, hCv⟩ := hc
  obtain ⟨D, hD1, hcr, hgen⟩ := alg1_correct hr hrn hk3 hE hGood
  have hreal : (alg1 n r k I (orcOut O σ o)).1 = some D := by
    by_contra h; exact hB ⟨I, hI, hGood, by rw [hD1]; exact h⟩
  have hfin : finOut n r k σ f D = some (trueLabs n (E \ toFam n D)) := by
    by_contra h; exact hCv ⟨I, hI, hGood, D, hD1, hgen, h⟩
  apply hne
  rw [decK3_eq hI (by rw [← alg1_fst]; exact hreal) hfin]
  exact finalOut_eq E k D (goodD_of_genuine E D hgen).1 hcr
theorem badO_prob (C : CacheC n r k) (O : OrcC n r k) (hr : 2 ≤ r) (hrn : r ≤ n) (hk3 : 3 ≤ k)
    (hO : OrcSpec O (1 / (64 * coreTq n k)))
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) (c : Fin C.N → Fin 2) :
    coinProb (fun o : Fin O.N → Fin 2 => badO C O E σ c o) ≤ 1 / 64 := by
  classical
  have hn : 1 ≤ n := by omega
  by_cases ha : goodC C E σ c
  · obtain ⟨I, hI, hGood⟩ := ha
    calc coinProb (fun o : Fin O.N → Fin 2 => badO C O E σ c o)
        ≤ coinProb (fun o : Fin O.N → Fin 2 =>
            (alg1 n r k I (orcOut O σ o)).1 ≠ (alg1 n r k I (idealOrc n (k - 1) E)).1) := by
          apply coinProb_mono
          rintro b ⟨I', hI', -, h⟩
          obtain rfl := Option.some.inj (hI.symm.trans hI')
          exact h
      _ ≤ (coreTq n k : ℝ) * (1 / (64 * coreTq n k)) :=
          orc_alg_bound hr hrn hk3 E hE I hGood (orcOut O σ) _ (by positivity)
            (fun D hD S => hO E hE σ hσ D hD S)
      _ = 1 / 64 := by
          have : (0 : ℝ) < coreTq n k := by exact_mod_cast coreTq_pos hn
          field_simp
  · refine (coinProb_mono (B := fun _ => False) ?_).trans (by rw [coinProb_false]; norm_num)
    rintro b ⟨I, hI, hGood, -⟩
    exact ha ⟨I, hI, hGood⟩
theorem badF_prob (C : CacheC n r k) (hr : 2 ≤ r) (hrn : r ≤ n) (hk3 : 3 ≤ k)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) (c : Fin C.N → Fin 2) :
    coinProb (fun f : Fin (finN n r k) → Fin 2 => badF C E σ c f) ≤ 1 / 32 := by
  classical
  by_cases ha : goodC C E σ c
  · obtain ⟨I, hI, hGood⟩ := ha
    obtain ⟨D, hD1, -, hgen⟩ := alg1_correct hr hrn hk3 hE hGood
    calc coinProb (fun f : Fin (finN n r k) → Fin 2 => badF C E σ c f)
        ≤ coinProb (fun f : Fin (finN n r k) → Fin 2 =>
            finOut n r k σ f D ≠ some (trueLabs n (E \ toFam n D))) := by
          apply coinProb_mono
          rintro b ⟨I', hI', -, D', hD', -, h⟩
          obtain rfl := Option.some.inj (hI.symm.trans hI')
          obtain rfl := Option.some.inj (hD1.symm.trans hD')
          exact h
      _ ≤ 1 / 32 := fin_prob hr (by omega) E hE σ hσ D (goodD_of_genuine E D hgen).1
            (goodD_of_genuine E D hgen).2
  · refine (coinProb_mono (B := fun _ => False) ?_).trans (by rw [coinProb_false]; norm_num)
    rintro b ⟨I, hI, hGood, -⟩
    exact ha ⟨I, hI, hGood⟩
theorem k3_prob (C : CacheC n r k) (O : OrcC n r k) (hr : 2 ≤ r) (hrn : r ≤ n) (hk3 : 3 ≤ k)
    (εc : ℝ) (hC : CacheSpec C εc) (hO : OrcSpec O (1 / (64 * coreTq n k)))
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) :
    coinProb (fun x : (Fin C.N → Fin 2) × ((Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) =>
      decK3 n r k (cacheOut C σ x.1) (orcOut O σ x.2.1) (finOut n r k σ x.2.2) ≠ canonOut E k) ≤
      εc + 1 / 64 + 1 / 32 := by
  refine (coinProb_mono (fun x hx => k3_sub C O hr hrn hk3 E hE σ x.1 x.2.1 x.2.2 hx)).trans
    ((coinProb_or_le _ _).trans ?_)
  have hA : coinProb (fun x : (Fin C.N → Fin 2) × ((Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) =>
      ¬ goodC C E σ x.1) ≤ εc := by
    rw [coinProb_fst (fun c => ¬ goodC C E σ c)]; exact hC E hE σ hσ
  have hB : coinProb (fun x : (Fin C.N → Fin 2) × ((Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) =>
      badO C O E σ x.1 x.2.1) ≤ 1 / 64 := by
    have key := AGM.coinProb_prod_fiber_fst (Ω₁ := Fin C.N → Fin 2)
      (Ω₂ := (Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) (fun a b => badO C O E σ a b.1)
      (1 / 64 : ℝ) (by norm_num) (fun a => by
        rw [coinProb_fst (fun o => badO C O E σ a o)]
        exact badO_prob C O hr hrn hk3 hO E hE σ hσ a)
    exact key
  have hF : coinProb (fun x : (Fin C.N → Fin 2) × ((Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) =>
      badF C E σ x.1 x.2.2) ≤ 1 / 32 := by
    have key := AGM.coinProb_prod_fiber_fst (Ω₁ := Fin C.N → Fin 2)
      (Ω₂ := (Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) (fun a b => badF C E σ a b.2)
      (1 / 32 : ℝ) (by norm_num) (fun a => by
        rw [coinProb_snd (fun f => badF C E σ a f)]
        exact badF_prob C hr hrn hk3 E hE σ hσ a)
    exact key
  have := coinProb_or_le (fun x : (Fin C.N → Fin 2) × ((Fin O.N → Fin 2) × (Fin (finN n r k) → Fin 2)) =>
    ¬ goodC C E σ x.1) (fun x => badO C O E σ x.1 x.2.1)
  linarith
theorem coinProb_bits_split3 (a b c : ℕ) (A : List Bool → Prop) :
    coinProb (fun ω : Fin (a + (b + c)) → Fin 2 => A (bitsOf ω)) =
      coinProb (fun x : (Fin a → Fin 2) × ((Fin b → Fin 2) × (Fin c → Fin 2)) =>
        A (bitsOf x.1 ++ (bitsOf x.2.1 ++ bitsOf x.2.2))) := by
  rw [coinProb_bits_split a (b + c)]
  rw [← coinProb_comp_equiv (Equiv.prodCongr (Equiv.refl _) (splitAppendEquiv (Fin 2) b c))
    (fun x : (Fin a → Fin 2) × ((Fin b → Fin 2) × (Fin c → Fin 2)) =>
      A (bitsOf x.1 ++ (bitsOf x.2.1 ++ bitsOf x.2.2)))]
  apply coinProb_congr
  intro x
  rw [bitsOf_split b c x.2]
  rfl
theorem decCoreG_split (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (hk2 : k ≠ 2)
    (bc bo bf : List Bool) (hc : bc.length = C.N) (ho : bo.length = O.N) (y : Finset (Fin n) → ℤ) :
    decCoreG C O K (bc ++ (bo ++ bf)) (coreValsG C O K (bc ++ (bo ++ bf)) y) =
      decK3 n r k (C.dec bc (valsOf (qid r k) (C.md bc) (C.g bc) y))
        (O.query bo (valsOf (qid r k) (O.md bo) (O.g bo) y))
        (finDecF n r k bf (valsOf (qid r k) (finMd n r k bf) (finG n r k bf) y)) := by
  have h1 : blkC C (bc ++ (bo ++ bf)) = bc := by unfold blkC; exact List.take_left' hc
  have h2 : blkO C O (bc ++ (bo ++ bf)) = bo := by
    unfold blkO; rw [List.drop_left' hc]; exact List.take_left' ho
  have h3 : blkF C O (bc ++ (bo ++ bf)) = bf := by
    unfold blkF; rw [List.drop_left' hc]; exact List.drop_left' ho
  unfold decCoreG coreValsG coreMdG coreGG
  simp only [if_neg hk2, h1, h2, h3]
  rw [valsOf_append, valsOf_append, List.take_left' (length_valsOf _ _ _ _),
    List.drop_left' (length_valsOf _ _ _ _), List.take_left' (length_valsOf _ _ _ _),
    List.drop_left' (length_valsOf _ _ _ _)]
theorem core_probG (C : CacheC n r k) (O : OrcC n r k) (K : K2C n r) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hk : 2 ≤ k) (hC : 3 ≤ k → CacheSpec C (1 / 32))
    (hO : 3 ≤ k → OrcSpec O (1 / (64 * coreTq n k))) (hK : k = 2 → K2Spec K (1 / 8))
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) :
    coinProb (fun ω : Fin (coreNG C O K) → Fin 2 =>
      decCoreG C O K (bitsOf ω) (coreValsG C O K (bitsOf ω) (net σ)) ≠ canonOut E k) ≤ 1 / 8 := by
  by_cases hk2 : k = 2
  · subst hk2
    have hN : coreNG C O K = K.N := if_pos rfl
    refine (coinProb_bits_cast hN
      (fun ρ => decCoreG C O K ρ (coreValsG C O K ρ (net σ)) ≠ canonOut E 2)).trans_le ?_
    refine le_trans (le_of_eq ?_) (hK rfl E hE σ hσ)
    apply coinProb_congr
    intro ω
    simp only [decCoreG, coreValsG, coreMdG, coreGG, if_true]
  · have hk3 : 3 ≤ k := by omega
    have hN : coreNG C O K = C.N + (O.N + finN n r k) := if_neg hk2
    refine (coinProb_bits_cast hN
      (fun ρ => decCoreG C O K ρ (coreValsG C O K ρ (net σ)) ≠ canonOut E k)).trans_le ?_
    refine (coinProb_bits_split3 C.N O.N (finN n r k)
      (fun ρ => decCoreG C O K ρ (coreValsG C O K ρ (net σ)) ≠ canonOut E k)).trans_le ?_
    refine le_trans (le_of_eq ?_)
      ((k3_prob C O hr hrn hk3 (1 / 32) (hC hk3) (hO hk3) E hE σ hσ).trans (by norm_num))
    apply coinProb_congr
    intro x
    rw [decCoreG_split C O K hk2 _ _ _ (length_bitsOf _) (length_bitsOf _)]
    rfl
end HypRecov.CORE

end
section
namespace HypRecov.CORE
open HypRecov.PR HypRecov.AGM HypRecov.GF HypRecov.K2
def k2c (r : ℕ) : ℕ := Nat.clog 2 (r + 1)
def blk (B t : ℕ) (ρ : List Bool) : List Bool := (ρ.drop (t * B)).take B
@[irreducible] def primeL (P : ℕ) (ρ : List Bool) : ℕ :=
  pickPrime P (primeBits P) (primeTrials P FIN.finS)
    (fun i j => if ρ.getD (i.val * primeBits P + j.val) false then 1 else 0)
def colL (n r : ℕ) (ρ : List Bool) : List (List ℕ) :=
  (List.range (k2L n r)).map fun i => (List.range n).map fun a =>
    natOfBits (blk (k2c r) a (blk (n * k2c r) i ρ))
def seedL (n r : ℕ) (ρ : List Bool) : List (List (List Bool)) :=
  (List.range (k2L n r)).map fun i => (List.range (k2h r)).map fun c =>
    blk (k2m n (k2B n r) (k2P n r)) c (blk (k2h r * k2m n (k2B n r) (k2P n r)) i ρ)
def nCol (n r : ℕ) : ℕ := k2L n r * (n * k2c r)
def nPK (n r : ℕ) : ℕ := primeTrials (k2P n r) FIN.finS * primeBits (k2P n r)
def nSd (n r : ℕ) : ℕ := k2L n r * (k2h r * k2m n (k2B n r) (k2P n r))
def nPF (n r : ℕ) : ℕ := primeTrials (k2PF n r) FIN.finS * primeBits (k2PF n r)
def nSF (n r : ℕ) : ℕ := k2m n (k2BF n) (k2PF n r)
def k2N (n r : ℕ) : ℕ := nCol n r + (nPK n r + (nSd n r + (nPF n r + nSF n r)))
def cb1 (n r : ℕ) (ρ : List Bool) : List Bool := ρ.take (nCol n r)
def cb2 (n r : ℕ) (ρ : List Bool) : List Bool := (ρ.drop (nCol n r)).take (nPK n r)
def cb3 (n r : ℕ) (ρ : List Bool) : List Bool := ((ρ.drop (nCol n r)).drop (nPK n r)).take (nSd n r)
def cb4 (n r : ℕ) (ρ : List Bool) : List Bool :=
  (((ρ.drop (nCol n r)).drop (nPK n r)).drop (nSd n r)).take (nPF n r)
def cb5 (n r : ℕ) (ρ : List Bool) : List Bool :=
  (((ρ.drop (nCol n r)).drop (nPK n r)).drop (nSd n r)).drop (nPF n r)
def colAt (col : List (List ℕ)) (i a : ℕ) : ℕ := (col.getD i []).getD a 0
def fEntryU (p n l : ℕ) (U : List ℕ) (seeds : List (List (List Bool))) (W : ℕ → ℕ → ZMod p)
    (a φ ρ j c : ℕ) : ZMod p :=
  triC c (meas p l (n * n) (seedAt seeds φ ρ) (inc n U W a) j)
def gK (p n r q l Lφ B S D1 : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool))) (i : ℕ)
    (A : List ℕ) : ZMod p :=
  pairInv p r q * fEntryU p n l
    (sampU n col (i / 3 / D1 / B / Lφ / n) (colAt col (i / 3 / D1 / B / Lφ / n) (i / 3 / D1 / B / Lφ % n)))
    (sampSeeds Lφ B S seedBits (i / 3 / D1 / B / Lφ / n)
      (colAt col (i / 3 / D1 / B / Lφ / n) (i / 3 / D1 / B / Lφ % n)))
    (indW p A) (i / 3 / D1 / B / Lφ % n) (i / 3 / D1 / B % Lφ) (i / 3 / D1 % B) (i / 3 % D1) (i % 3)
def nRK (n r : ℕ) : ℕ := k2L n r * n * agmL n * k2B n r * finD1 n * 3
def nRF (n : ℕ) : ℕ := n * agmL n * k2BF n * finD1 n * 3
def k2Md (n r : ℕ) (ρ : List Bool) : List ℕ :=
  List.replicate (nRK n r) (primeL (k2P n r) (cb2 n r ρ)) ++
    List.replicate (nRF n) (primeL (k2PF n r) (cb4 n r ρ))
def k2G (n r : ℕ) (ρ : List Bool) : ℕ → List ℕ → ℕ :=
  catG (nRK n r)
    (fun i A => (gK (primeL (k2P n r) (cb2 n r ρ)) n r 2 (agmLevel n) (agmL n) (k2B n r)
      (k2S n (k2P n r)) (finD1 n) (colL n r (cb1 n r ρ)) (seedL n r (cb3 n r ρ)) i A).val)
    (fun i A => (gZ (primeL (k2PF n r) (cb4 n r ρ)) n (agmLevel n) (agmL n) (k2BF n) (finD1 n) r 2
      (cutSeeds (agmL n) (k2BF n) (k2S n (k2PF n r)) (cb5 n r ρ)) i A).val)
def unflatK (p n L h Lφ B D1 : ℕ) (col : List (List ℕ)) (vals : List ℕ) :
    List (List (List (Regs p))) :=
  (List.range L).map fun i => (List.range h).map fun c => (sampU n col i c).map fun a =>
    (List.range Lφ).map fun φ => (List.range B).map fun ρ =>
      (List.range D1).map fun j => triOf vals (fIdx Lφ B D1 (i * n + a) φ ρ j 0)
def k2DecL (n r : ℕ) (ρ : List Bool) (vals : List ℕ) : List Bool :=
  k2Dec n r (colL n r (cb1 n r ρ)) (seedL n r (cb3 n r ρ)) (primeL (k2P n r) (cb2 n r ρ))
    (unflatK (primeL (k2P n r) (cb2 n r ρ)) n (k2L n r) (k2h r) (agmL n) (k2B n r) (finD1 n)
      (colL n r (cb1 n r ρ)) (vals.take (nRK n r)))
    (primeL (k2PF n r) (cb4 n r ρ)) (cutSeeds (agmL n) (k2BF n) (k2S n (k2PF n r)) (cb5 n r ρ))
    (unflat (primeL (k2PF n r) (cb4 n r ρ)) n (agmL n) (k2BF n) (finD1 n) (vals.drop (nRK n r)))
end HypRecov.CORE

end


