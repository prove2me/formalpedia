-- Prove2me | solution 2 for IOM.eq_23
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T20:52:38.077929+00:00
-- url     : https://prove2.me/submissions/f0f41589-0dc5-4601-a59a-0ff2866977b7

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_8e.hex_33.Thm_IOM_switching_lemma

namespace IOM.E23
open IOM

theorem blockLen_mul (x : Bits) : x.length ≤ 128 * blockLen 128 x := by
  unfold blockLen
  have h := Nat.le_ceil ((x.length : ℚ) / 128)
  have h2 : (x.length : ℚ) ≤ 128 * (⌈(x.length : ℚ) / 128⌉₊ : ℚ) := by
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 128)
    rwa [mul_div_cancel₀ _ (by norm_num : (128:ℚ) ≠ 0)] at this
  exact_mod_cast h2

theorem toBits_len (b : Block) : b.toBits.length = 128 := by
  unfold Block.toBits; rw [List.length_ofFn]

theorem flatten_len (l : List Block) : ((l.map Block.toBits).flatten).length = 128 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, toBits_len, ih, List.length_cons]; ring

/-- counters of a query -/
noncomputable def counters (L : Block) (N : Bits) (m : ℕ) : List Block :=
  (List.range (m + 1)).map fun j => inc^[j] (initCounter L N)

theorem counters_length (L : Block) (N : Bits) (m : ℕ) : (counters L N m).length = m + 1 := by
  simp [counters]

noncomputable def replyOf (τ : ℕ) (L : Block) (x : Bits × Bits × Bits) (vs : List Block) : Bits × Bits :=
  let C := xorBits x.2.2 (msb x.2.2.length ((vs.drop 1).map Block.toBits).flatten)
  (C, msb τ ((vs.headD 0 ^^^ ghash L x.2.1 C).toBits))

theorem gcmEnc_eq (τ : ℕ) (E : Block → Block) (x : Bits × Bits × Bits) :
    gcmEnc τ E x.1 x.2.1 x.2.2 =
      replyOf τ (E 0) x ((counters (E 0) x.1 (blockLen 128 x.2.2)).map E) := by
  have hd : ((counters (E 0) x.1 (blockLen 128 x.2.2)).map E).drop 1 =
      ctr E (initCounter (E 0) x.1) (blockLen 128 x.2.2) := by
    unfold counters ctr
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map, Function.comp_def,
      Function.iterate_succ_apply]
  have hh : ((counters (E 0) x.1 (blockLen 128 x.2.2)).map E).headD 0 = E (initCounter (E 0) x.1) := by
    unfold counters
    rw [List.range_succ_eq_map]
    simp
  unfold gcmEnc replyOf
  simp only [hd, hh]
theorem replyOf_ok (τ : ℕ) (hτ : τ ≤ 128) (L : Block) (x : Bits × Bits × Bits) (vs : List Block)
    (hvs : vs.length = blockLen 128 x.2.2 + 1) : PrivReplyOk τ x (replyOf τ L x vs) := by
  unfold PrivReplyOk replyOf
  constructor
  · simp only [xorBits, List.length_zipWith, msb, List.length_take, flatten_len, List.length_drop]
    have := blockLen_mul x.2.2
    omega
  · simp only [msb, List.length_take, toBits_len]
    omega

def askAll (xs : List Block) (k : List Block → OracleAdv Block Block) : OracleAdv Block Block :=
  match xs with
  | [] => k []
  | x :: xs => .query x fun r => askAll xs fun rs => k (r :: rs)

noncomputable def comp (τ : ℕ) (L : Block) : PrivAdv → OracleAdv Block Block
  | .ret b => .ret b
  | .query x k => askAll (counters L x.1 (blockLen 128 x.2.2)) fun vs => comp τ L (k (replyOf τ L x vs))
  | .sample p k => .sample p fun i => comp τ L (k i)

noncomputable def detO (E : Block → Block) : Unit → Block → PMF (Block × Unit) := fun s x => PMF.pure (E x, s)

theorem askAll_runState (E : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    (askAll xs k).runState (detO E) () = (k (xs.map E)).runState (detO E) () := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [askAll, OracleAdv.runState, detO, PMF.pure_bind, List.map_cons]
    exact ih _

theorem comp_runState (τ : ℕ) (E : Block → Block) (A : PrivAdv) :
    (comp τ (E 0) A).runState (detO E) () =
      A.runState (fun s x => PMF.pure (gcmEnc τ E x.1 x.2.1 x.2.2, s)) () := by
  induction A with
  | ret b => rfl
  | query x k ih =>
    simp only [comp, askAll_runState, OracleAdv.runState, PMF.pure_bind]
    rw [← gcmEnc_eq]
    exact ih _
  | sample p k ih =>
    simp only [comp, OracleAdv.runState]
    exact congrArg _ (funext ih)

noncomputable def B (τ : ℕ) (A : PrivAdv) : OracleAdv Block Block :=
  .query 0 fun L => comp τ L A

theorem B_run (τ : ℕ) (E : Block → Block) (A : PrivAdv) :
    (B τ A).run (fun x => PMF.pure (E x)) = A.run (gcmOracle τ E) := by
  unfold B OracleAdv.run
  have h1 : (fun (_ : Unit) (x : Block) => (PMF.pure (E x)).map fun r => (r, ())) = detO E := by
    funext s x; simp [detO, PMF.pure_map]
  have h2 : (fun (_ : Unit) (x : Bits × Bits × Bits) => (gcmOracle τ E x).map fun r => (r, ())) =
      fun s x => PMF.pure (gcmEnc τ E x.1 x.2.1 x.2.2, s) := by
    funext s x; simp [gcmOracle, PMF.pure_map]
  rw [h1, h2]
  simp only [OracleAdv.runState, detO, PMF.pure_bind]
  rw [comp_runState]

def cost (h : List ((Bits × Bits × Bits) × (Bits × Bits))) : ℕ :=
  ((h.map Prod.fst).map fun x => blockLen 128 x.2.2).sum + h.length

theorem cost_append (h : List ((Bits × Bits × Bits) × (Bits × Bits))) (x y) :
    cost (h ++ [(x, y)]) = cost h + (blockLen 128 x.2.2 + 1) := by
  simp only [cost, List.map_append, List.sum_append, List.length_append]
  simp; omega

theorem askAll_allPaths (T : Block → Block → Prop) (R : List (Block × Block) → Prop)
    (xs : List Block) (k : List Block → OracleAdv Block Block) (hB : List (Block × Block))
    (h : ∀ rs : List Block, rs.length = xs.length → OracleAdv.AllPaths T R (hB ++ xs.zip rs) (k rs)) :
    OracleAdv.AllPaths T R hB (askAll xs k) := by
  induction xs generalizing hB k with
  | nil => simpa [askAll] using h [] rfl
  | cons x xs ih =>
    simp only [askAll, OracleAdv.AllPaths]
    intro r _
    apply ih
    intro rs hrs
    have := h (r :: rs) (by simp [hrs])
    simpa [List.append_assoc] using this

theorem AllPaths_mono {Q R : Type} (ok : Q → R → Prop) (P P' : List (Q × R) → Prop)
    (hP : ∀ h, P h → P' h) : ∀ (A : OracleAdv Q R) h, A.AllPaths ok P h → A.AllPaths ok P' h := by
  intro A
  induction A with
  | ret b => intro h hh; exact hP _ hh
  | query x k ih => intro h hh r hr; exact ih r _ (hh r hr)
  | sample p k ih => intro h hh i hi; exact ih i _ (hh i hi)

theorem comp_allPaths (τ : ℕ) (hτ : τ ≤ 128) (L : Block)
    (P : List ((Bits × Bits × Bits) × (Bits × Bits)) → Prop) :
    ∀ (A : PrivAdv) hA hB, A.AllPaths (PrivReplyOk τ) P hA →
      (comp τ L A).AllPaths (fun _ _ => True)
        (fun hB' => ∃ hA', P hA' ∧ hB'.length + cost hA = hB.length + cost hA') hB := by
  intro A
  induction A with
  | ret b => intro hA hB hh; exact ⟨hA, hh, rfl⟩
  | query x k ih =>
    intro hA hB hh
    simp only [comp]
    apply askAll_allPaths
    intro rs hrs
    rw [counters_length] at hrs
    have hok := replyOf_ok τ hτ L x rs hrs
    have := ih (replyOf τ L x rs) (hA ++ [(x, replyOf τ L x rs)]) (hB ++ (counters L x.1 (blockLen 128 x.2.2)).zip rs)
      (hh _ hok)
    refine AllPaths_mono _ _ _ ?_ _ _ this
    rintro h ⟨hA', hP, hlen⟩
    refine ⟨hA', hP, ?_⟩
    rw [cost_append] at hlen
    simp only [List.length_append, List.length_zip, counters_length, hrs] at hlen
    simp only [Nat.min_self] at hlen
    omega
  | sample p k ih =>
    intro hA hB hh
    simp only [comp, OracleAdv.AllPaths]
    intro i hi
    exact ih i hA hB (hh i hi)

theorem B_paths (τ : ℕ) (hτ : τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv) (hA : PrivResources τ q σ ℓN A) :
    (B τ A).AllPaths (fun _ _ => True) (fun h => h.length ≤ σ + q + 1) [] := by
  unfold B
  simp only [OracleAdv.AllPaths]
  intro L _
  have := comp_allPaths τ hτ L _ A [] [(0, L)] hA
  refine AllPaths_mono _ _ _ ?_ _ _ this
  rintro h ⟨hA', ⟨h1, h2, _⟩, hlen⟩
  simp only [cost, List.length_singleton, List.length_nil, List.map_nil, List.sum_nil] at hlen
  simp only [List.length_map] at h1
  omega

end IOM.E23

open IOM IOM.E23 in
theorem eq_23_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    advPriv τ randPerm A ≤ advPriv τ randFunc A + (σ + q + 1) ^ 2 / 2 ^ 129 := by
  have hsw := IOM.switching_lemma 128 (by norm_num) (σ + q + 1) (B τ A) (B_paths τ hτ.2 q σ ℓN A hA)
  have hP : prOne (randPerm.bind fun E => A.run (gcmOracle τ E)) =
      prOne ((PMF.uniformOfFintype (Equiv.Perm (BitVec 128))).bind fun π => (B τ A).run fun x => PMF.pure (π x)) := by
    unfold randPerm
    rw [PMF.bind_map]
    congr 2
    funext π
    exact (B_run τ π A).symm
  have hR : prOne (randFunc.bind fun E => A.run (gcmOracle τ E)) =
      prOne ((PMF.uniformOfFintype (BitVec 128 → BitVec 128)).bind fun ρ => (B τ A).run fun x => PMF.pure (ρ x)) := by
    unfold randFunc
    congr 2
    funext ρ
    exact (B_run τ ρ A).symm
  unfold advPriv
  rw [hP, hR]
  have h2 := (abs_le.mp hsw).2
  have hq : ((σ + q + 1 : ℕ) : ℝ) * (((σ + q + 1 : ℕ) : ℝ) - 1) / 2 ^ (128 + 1) ≤ ((σ : ℝ) + q + 1) ^ 2 / 2 ^ 129 := by
    have : (2:ℝ) ^ (128 + 1) = 2 ^ 129 := by norm_num
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    nlinarith [(Nat.cast_nonneg σ : (0:ℝ) ≤ σ), (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  linarith

theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.advPriv τ IOM.randPerm A ≤ IOM.advPriv τ IOM.randFunc A + (σ + q + 1) ^ 2 / 2 ^ 129 :=
  eq_23_dev τ hτ q σ ℓN A hA
