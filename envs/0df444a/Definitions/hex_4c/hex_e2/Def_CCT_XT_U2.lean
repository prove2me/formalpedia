-- Prove2me | Definitions.hex_4c.hex_e2.Def_CCT_XT_U2
-- name    : CCT_XT_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:34:58.037058+00:00
-- url     : https://prove2.me/theorems/4ce29ef9-3056-5129-8912-d4df3aa547b9
-- title:
--   Batching recursion: node invariants, value transfer and volume bound
-- statement:
--   The verified final output step and the mathematical layer of Theorem 3.2: an invariant for recursion nodes (cut equivalence with the original network on nonroot subsets, indegree bounds, value transfer for active terminals); its preservation under the enclosure call and restriction; exactness of leaf values; and the volume bound $O(M_D + k(1+U/\eta)(1+\log k))$ for the whole recursion.
--
--   **Formalization Note** Support unit for the verified batching program (`conditioned_batching`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2 (conditioned terminal batching) and its proof; verified exact-program implementation.

import Definitions.hex_da.hex_4c.Def_CCT_XT_U1
import Definitions.hex_80.hex_d5.Def_CCT_XT_U0
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal
import Theorems.hex_44.hex_3f.Thm_ChenCapacityTerminals_Exact_optimal_augmented_projection
import Theorems.hex_87.hex_85.Thm_ChenCapacityTerminals_Exact_enclosure_properties
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def finOut : XS := seqs [.add 22 vBPH 60, .eget 22 22, .add 22 22 vN, .eset 22 vONE]

def finBody : XS :=
  seqs [.add 16 vBRB 60, .eget 17 16,
    .ite 17 .skip (seqs [finProbe, .sub 21 21 vONE, .ite 21 .skip finOut])]

def finProg : XS := seqs [.sub 56 vBF vONE, .ite 56 .skip (xfor 60 61 vBK vONE finBody)]

abbrev finWS : List (Fin NV) := [16, 17, 18, 19, 20, 21, 22, 23, 60, 61]

def FInv (A : XSt) (N rb ph : ℕ) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ B.f = A.f ∧ B.c = A.c ∧ (∀ x : Fin NV, x ∉ finWS → B.v x = A.v x) ∧
  (∀ n, (n < N ∨ 2 * N ≤ n) → B.e n = A.e n) ∧
  ∀ v, v < N → B.e (N + v) =
    if ∃ x, x < k ∧ A.e (rb + x) = 1 ∧ A.e (ph + x) = v then 1 else A.e (N + v)

theorem fin_frame_setv {A B : XSt} {y : Fin NV} (w : ℤ) (hy : y ∈ finWS)
    (hv : ∀ x : Fin NV, x ∉ finWS → B.v x = A.v x) :
    ∀ x : Fin NV, x ∉ finWS → (B.setv y w).v x = A.v x := by
  intro x hx
  rw [XSt.setv_v, if_neg (fun h : x = y => hx (h ▸ hy))]
  exact hv x hx

theorem fin_ex_succ (k : ℕ) (P : ℕ → Prop) :
    (∃ x, x < k + 1 ∧ P x) ↔ (∃ x, x < k ∧ P x) ∨ P k := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr h
  · rintro (⟨x, hx, h⟩ | h)
    · exact ⟨x, by omega, h⟩
    · exact ⟨k, by omega, h⟩

set_option maxHeartbeats 4000000 in
theorem fin_step {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N S fp rb ph K0 : ℕ)
    (hN : A.v vN = N) (hrb : A.v vBRB = rb) (hph : A.v vBPH = ph)
    (h2rb : 2 * N ≤ rb) (h2ph : 2 * N ≤ ph) (hkS : K0 ≤ S) (hrbf : rb + K0 ≤ fp) (hphf : ph + K0 ≤ fp)
    (hphv : ∀ x, x < K0 → 0 ≤ A.e (ph + x) ∧ A.e (ph + x) < N) (hNS : N ≤ S) (hK : Room K S fp)
    (k : ℕ) (hk : k < K0) (B : XSt) (hI : FInv A N rb ph k B) (hone : B.v 0 = 1) (hi : B.v 60 = k) :
    wp K O finBody (fun B' => FInv A N rb ph (k + 1) B' ∧ B'.v 60 = k ∧ B'.v 61 = B.v 61 ∧
      B'.v 0 = 1) B := by
  obtain ⟨ha, hf, hc, hv, he, ho⟩ := hI
  have hB6 : B.v 6 = rb := by rw [hv 6 (by decide)]; exact hrb
  have hB8 : B.v 8 = ph := by rw [hv 8 (by decide)]; exact hph
  have hB1 : B.v 1 = N := by rw [hv 1 (by decide)]; exact hN
  unfold Room at hK
  simp (config := {decide := true}) only [finBody, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, vONE, vBRB, if_true, if_false, hB6, hi, hone]
  have hrk : ((rb : ℤ) + k).toNat = rb + k := by omega
  have hea : B.e (rb + k) = A.e (rb + k) := he _ (Or.inr (by omega))
  rw [hrk, hea]
  have hKi : (64 * (fp + 8 * S + 100) : ℤ) ≤ K := by exact_mod_cast hK
  refine ⟨xi_abs' (by omega) (by omega), by omega, fun hneg => ⟨?_, trivial⟩, fun hnn => ?_⟩
  · refine ⟨ha, hf, hc, fin_frame_setv _ (by decide) (fin_frame_setv _ (by decide) hv), he,
      fun v hv' => ?_⟩
    rw [XSt.setv_e, XSt.setv_e, ho v hv']
    refine if_congr ?_ rfl rfl
    rw [fin_ex_succ]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, _⟩)
      · exact h
      · omega
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, A.e (rb + k) = m := ⟨(A.e (rb + k)).toNat, by omega⟩
    obtain ⟨hq0, hqN⟩ := hphv k hk
    obtain ⟨q, hq⟩ : ∃ q : ℕ, A.e (ph + k) = q := ⟨(A.e (ph + k)).toNat, by omega⟩
    rw [hq] at hqN
    have hqN' : q < N := by exact_mod_cast hqN
    refine finProbe_wp _ m (by simp [hm]) (by simp [hone]) (by omega) _ ?_
    intro B2 he2 ha2 hf2 hc2 hv2 h21
    have h20 : B2.v 0 = 1 := by rw [hv2 0 (by decide)]; simp [hone]
    have h2_60 : B2.v 60 = k := by rw [hv2 60 (by decide)]; simp [hi]
    have h2_61 : B2.v 61 = B.v 61 := by rw [hv2 61 (by decide)]; simp
    have h2_8 : B2.v 8 = ph := by rw [hv2 8 (by decide)]; simp [hB8]
    have h2_1 : B2.v 1 = N := by rw [hv2 1 (by decide)]; simp [hB1]
    have hv2' : ∀ x : Fin NV, x ∉ finWS → B2.v x = A.v x := by
      intro x hx
      rw [hv2 x (fun h => hx (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))]
      exact fin_frame_setv _ (by decide) (fin_frame_setv _ (by decide) hv) x hx
    simp only [XSt.setv_e] at he2
    rw [h21, h20]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [if_true]
      refine ⟨by norm_num, fun h => absurd h (by norm_num), fun _ => ?_⟩
      have hpq : B2.e (ph + k) = q := by rw [he2, he _ (Or.inr (by omega)), hq]
      simp (config := {decide := true}) only [finOut, seqs, wp, XSt.setv_v, XSt.setv_a,
        XSt.setv_e, XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, vONE,
        vBPH, vN, if_true, if_false, h2_8, h2_60, h2_1, h20, h2_61]
      have hpk : ((ph : ℤ) + k).toNat = ph + k := by omega
      rw [hpk, hpq]
      refine ⟨xi_abs' (by omega) (by omega), by omega, xi_abs' (by omega) (by omega), by omega,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
      · simp only [XSt.sete_a, XSt.setv_a] at ha2 ⊢; rw [ha2]; exact ha
      · simp only [XSt.sete_f, XSt.setv_f] at hf2 ⊢; rw [hf2]; exact hf
      · simp only [XSt.sete_c, XSt.setv_c] at hc2 ⊢; rw [hc2]; exact hc
      · exact fin_frame_setv _ (by decide) (fin_frame_setv _ (by decide) (fin_frame_setv _
          (by decide) (fin_frame_setv _ (by decide) hv2')))
      · intro n hn
        rw [XSt.sete_e, if_neg (by omega)]
        simp only [XSt.setv_e]
        rw [he2]
        exact he n hn
      · intro v hv'
        rw [XSt.sete_e]
        simp only [XSt.setv_e]
        rw [he2, ho v hv']
        by_cases hvq : v = q
        · subst hvq
          rw [if_pos (by omega), if_pos ((fin_ex_succ _ _).2 (Or.inr ⟨by rw [hm]; rfl, hq⟩))]
        · rw [if_neg (by omega)]
          refine if_congr ?_ rfl rfl
          rw [fin_ex_succ]
          constructor
          · exact Or.inl
          · rintro (h | ⟨_, h2⟩)
            · exact h
            · exact absurd (by rw [hq] at h2; exact_mod_cast h2.symm) hvq
    · simp only [if_neg hm1]
      refine ⟨by norm_num <;> omega, fun _ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun h => absurd h (by norm_num)⟩
      · simp only [XSt.setv_a] at ha2 ⊢; rw [ha2]; exact ha
      · simp only [XSt.setv_f] at hf2 ⊢; rw [hf2]; exact hf
      · simp only [XSt.setv_c] at hc2 ⊢; rw [hc2]; exact hc
      · exact fin_frame_setv _ (by decide) hv2'
      · intro n hn
        rw [XSt.setv_e, he2]
        exact he n hn
      · intro v hv'
        rw [XSt.setv_e, he2, ho v hv']
        refine if_congr ?_ rfl rfl
        rw [fin_ex_succ]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h1, _⟩)
          · exact h
          · exact absurd (by rw [hm] at h1; exact_mod_cast h1) hm1
      · simp (config := {decide := true}) only [XSt.setv_v, if_false, h2_60, h2_61, h20]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem finBody_cost : wcost finBody = 30 := by decide

set_option maxHeartbeats 4000000 in
theorem fin_ok : FinalSpec finProg := by
  intro K O A N S fp hN hone hBF hNS hRoom hcond
  have hK : 64 * (fp + 8 * S + 100) ≤ K := hRoom
  have hKi : (64 * (fp + 8 * S + 100) : ℤ) ≤ K := by exact_mod_cast hK
  have hsub : |A.v vBF - A.v vONE| ≤ (K : ℤ) := by
    rw [hone]; rcases hBF with h | h <;> rw [h] <;> norm_num <;> omega
  set A1 := A.setv 56 (A.v vBF - A.v vONE) with hA1
  have hA1v : ∀ x : Fin NV, x ≠ 56 → A1.v x = A.v x := fun x hx => by
    simp only [hA1, XSt.setv_v, if_neg hx]
  have hA1e : A1.e = A.e := rfl
  have hA1f : A1.f = A.f := rfl
  let Post : XSt → Prop := fun B =>
    (∀ v, v < N → B.e (N + v) =
        if A.v vBF = 1 ∧ ∃ x, x < (A.v vBK).toNat ∧ A.e ((A.v vBRB).toNat + x) = 1 ∧
          A.e ((A.v vBPH).toNat + x) = v then 1 else A.e (N + v)) ∧
      (∀ n, (n < N ∨ 2 * N ≤ n) → B.e n = A.e n) ∧ B.f = A.f
  have main : XRuns K O (.ite 56 .skip (xfor 60 61 vBK vONE finBody)) A1
      (max 0 (if A.v vBF = 1 then (A.v vBK).toNat * (30 + 7) + 10 else 0) + 5) 0 Post := by
    refine XRuns.ite (fun hneg => ?_) (fun hnn => ?_)
    · refine ((XRuns.skip A1).mono (by omega) le_rfl (fun B hB => ?_))
      subst hB
      have hBF0 : A.v vBF ≠ 1 := by
        intro h; simp only [hA1, XSt.setv_v, if_true, h, hone] at hneg; norm_num at hneg
      refine ⟨fun v _ => ?_, fun n _ => rfl, rfl⟩
      rw [if_neg (fun h => hBF0 h.1)]; rfl
    · have hBF1 : A.v vBF = 1 := by
        simp only [hA1, XSt.setv_v, if_true, hone] at hnn
        rcases hBF with h | h
        · rw [h] at hnn; norm_num at hnn
        · exact h
      obtain ⟨h0rb, h0k, h0ph, h2rb, h2ph, hkS, hrbf, hphf, hphv⟩ := hcond hBF1
      set rb := (A.v vBRB).toNat with hrb
      set ph := (A.v vBPH).toNat with hph
      set K0 := (A.v vBK).toNat with hK0
      have hrb' : A1.v vBRB = rb := by rw [hA1v _ (by decide)]; omega
      have hph' : A1.v vBPH = ph := by rw [hA1v _ (by decide)]; omega
      have hK0' : A1.v vBK = K0 := by rw [hA1v _ (by decide)]; omega
      have hN' : A1.v vN = N := by rw [hA1v _ (by decide)]; exact hN
      have hone' : A1.v vONE = 1 := by rw [hA1v _ (by decide)]; exact hone
      rw [if_pos hBF1]
      refine ((xfor_runs_le 60 61 vBK vONE (by decide) (by decide) (by decide) finBody K0 30 0
        (FInv A1 N rb ph) A1 hK0' hone' (by decide) (by decide) (by omega) ?_ ?_ ?_).mono
        (by omega) (by simp) (fun B hB => ?_))
      · intro k B w ⟨ha, hf, hc, hv, he, ho⟩
        exact ⟨⟨ha, hf, hc, fin_frame_setv w (by decide) hv, he, ho⟩,
          ⟨ha, hf, hc, fin_frame_setv w (by decide) hv, he, ho⟩⟩
      · refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun v _ => ?_⟩
        rw [if_neg (by rintro ⟨x, hx, _⟩; omega)]
      · intro k hk B hI hi hc ho
        have := fin_step (K := K) (O := O) A1 N S fp rb ph K0 hN' hrb' hph' h2rb h2ph hkS hrbf
          hphf (fun x hx => hphv x hx) hNS hRoom k hk B hI ho hi
        refine ((wp_ok finBody _ B this).mono (by rw [finBody_cost]) le_rfl (fun B' hB' => ?_))
        obtain ⟨h1, h2, h3, h4⟩ := hB'
        exact ⟨h1, h2, h3.trans hc, h4⟩
      · obtain ⟨ha, hf, hc, hv, he, ho⟩ := hB
        refine ⟨fun v hv' => ?_, fun n hn => he n hn, hf⟩
        rw [ho v hv']
        simp only [hBF1, true_and]
        rfl
  have hcost : 1 + (max 0 (if A.v vBF = 1 then (A.v vBK).toNat * (30 + 7) + 10 else 0) + 5 + 0)
      ≤ 100 * (S + 1) := by
    by_cases h : A.v vBF = 1
    · rw [if_pos h]
      have := (hcond h).2.2.2.2.2.1
      have : (A.v vBK).toNat * (30 + 7) ≤ S * 37 := Nat.mul_le_mul_right _ this
      omega
    · rw [if_neg h]; omega
  unfold finProg
  refine ((XRuns.seqs_cons (V2 := 0 + 0) (XRuns.sub 56 vBF vONE A hsub) (fun A2 e2 => ?_)).mono hcost (by simp)
    (fun B hB => hB))
  subst e2
  exact XRuns.seqs_cons main (fun B hB => (XRuns.seqs_nil B).mono le_rfl le_rfl
    (fun B' e => e ▸ hB))

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem xm_weight_perm {G₁ G₂ : Network} (h : G₁.arcs.Perm G₂.arcs) (A C : Finset ℕ) :
    weight G₁ A C = weight G₂ A C := by
  unfold weight
  exact (h.map _).sum_eq

theorem xm_cut_congr {G₁ G₂ : Network} (hv : G₁.vertices = G₂.vertices)
    (h : G₁.arcs.Perm G₂.arcs) (X : Finset ℕ) : cut G₁ X = cut G₂ X := by
  unfold cut; rw [hv]; exact xm_weight_perm h _ _

theorem xm_pairSide_congr {G₁ G₂ : Network} (hv : G₁.vertices = G₂.vertices) (r t : ℕ)
    (X : Finset ℕ) : PairSide G₁ r t X ↔ PairSide G₂ r t X := by
  unfold PairSide RootSide; rw [hv]

theorem xm_optimalPair_congr {G₁ G₂ : Network} (hv : G₁.vertices = G₂.vertices)
    (h : G₁.arcs.Perm G₂.arcs) (r t : ℕ) (X : Finset ℕ) (hX : OptimalPair G₁ r t X) :
    OptimalPair G₂ r t X := by
  refine ⟨(xm_pairSide_congr hv r t X).1 hX.1, fun Y hY => ?_⟩
  rw [← xm_cut_congr hv h, ← xm_cut_congr hv h]
  exact hX.2 Y ((xm_pairSide_congr hv r t Y).2 hY)

theorem xm_encQ_optimal (nd : Node) (H : List ℕ) (U : ℝ) (hH : H.Nodup) (X : Finset ℕ)
    (hX : OptimalPair (encQ nd H U).graph nd.rt nd.k X) :
    OptimalPair (enclosureNetwork nd.net H.toFinset U nd.k) nd.rt nd.k X := by
  refine xm_optimalPair_congr ?_ ?_ _ _ X hX
  · simp [encQ, enclosureNetwork, Node.net, Finset.range_add_one]
  · simp only [encQ, enclosureNetwork, Node.net]
    exact List.Perm.append_left _ ((List.toFinset_toList hH).symm.map _)

def xm_keptL (k : ℕ) (S : Finset ℕ) : List ℕ := (List.range k).filter (· ∈ S)

theorem xm_keptL_nodup (k : ℕ) (S : Finset ℕ) : (xm_keptL k S).Nodup :=
  (List.nodup_range).filter _

theorem xm_mem_keptL {k : ℕ} {S : Finset ℕ} {x : ℕ} : x ∈ xm_keptL k S ↔ x < k ∧ x ∈ S := by
  simp [xm_keptL]

theorem xm_keptL_rank {k : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x < k) (hS : x ∈ S) :
    rank S x < (xm_keptL k S).length ∧ (xm_keptL k S).getD (rank S x) 0 = x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = x + (1 + m) := ⟨k - x - 1, by omega⟩
  have hsplit : xm_keptL (x + (1 + m)) S = (List.range x).filter (· ∈ S) ++
      x :: ((List.range m).map (x + 1 + ·)).filter (· ∈ S) := by
    unfold xm_keptL
    rw [List.range_add, List.range_add, List.filter_append]
    congr 1
    simp only [List.range_one, List.map_cons, List.cons_append, List.nil_append,
      List.map_map, List.filter_cons, Nat.add_zero, hS, decide_true, if_true]
    congr 2
    apply List.map_congr_left; intro i _; simp only [Function.comp]; omega
  unfold rank
  rw [hsplit]
  refine ⟨by simp, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

theorem xm_keptL_getD {k : ℕ} {S : Finset ℕ} {i : ℕ} (hi : i < (xm_keptL k S).length) :
    (xm_keptL k S).getD i 0 < k ∧ (xm_keptL k S).getD i 0 ∈ S ∧
      rank S ((xm_keptL k S).getD i 0) = i := by
  have hmem : (xm_keptL k S).getD i 0 ∈ xm_keptL k S := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨h1, h2⟩ := xm_mem_keptL.1 hmem
  refine ⟨h1, h2, ?_⟩
  obtain ⟨h3, h4⟩ := xm_keptL_rank h1 h2
  set x := (xm_keptL k S).getD i 0 with hxdef
  have e : (xm_keptL k S)[rank S x] = (xm_keptL k S)[i] := by
    rw [← List.getD_eq_getElem _ 0 h3, ← List.getD_eq_getElem _ 0 hi, h4]
  exact ((xm_keptL_nodup k S).getElem_inj_iff).1 e

theorem xm_rank_inj {k : ℕ} {S : Finset ℕ} {x y : ℕ} (hx : x < k) (hxS : x ∈ S) (hy : y < k)
    (hyS : y ∈ S) (h : rank S x = rank S y) : x = y := by
  have := (xm_keptL_rank hx hxS).2
  rw [h, (xm_keptL_rank hy hyS).2] at this
  exact this.symm

section child
variable (nd : Node) (H : List ℕ) (S : Finset ℕ)

theorem xm_child_k : (nd.child H S).k = (xm_keptL nd.k S).length + 1 := rfl
theorem xm_child_rt : (nd.child H S).rt = (xm_keptL nd.k S).length := rfl
theorem xm_child_arcs : (nd.child H S).arcs =
    (nd.arcs.filter (fun e => e.head ∈ S ∧ e.head < nd.k)).map (fun e =>
      (⟨if e.tail ∈ S ∧ e.tail < nd.k then rank S e.tail else (xm_keptL nd.k S).length,
        rank S e.head, e.capacity⟩ : Arc)) := rfl
theorem xm_child_J : (nd.child H S).J = (H.filter (fun t => t ∈ S ∧ t < nd.k)).map (rank S) := rfl
theorem xm_child_phi : (nd.child H S).phi = (xm_keptL nd.k S).map nd.ph ++ [nd.ph nd.rt] := rfl

def Node.xmSig (i : ℕ) : ℕ := if i < (xm_keptL nd.k S).length then (xm_keptL nd.k S).getD i 0 else nd.rt

theorem xm_child_ph_lt {i : ℕ} (hi : i < (xm_keptL nd.k S).length) :
    (nd.child H S).ph i = nd.ph ((xm_keptL nd.k S).getD i 0) := by
  have hl : i < ((xm_keptL nd.k S).map nd.ph ++ [nd.ph nd.rt]).length := by simp; omega
  show ((xm_keptL nd.k S).map nd.ph ++ [nd.ph nd.rt]).getD i 0 = _
  rw [List.getD_eq_getElem _ _ hl, List.getElem_append_left (by simpa using hi),
    List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem xm_child_ph_rt : (nd.child H S).ph (xm_keptL nd.k S).length = nd.ph nd.rt := by
  show ((xm_keptL nd.k S).map nd.ph ++ [nd.ph nd.rt]).getD (xm_keptL nd.k S).length 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem xm_child_ph_rank {x : ℕ} (hx : x < nd.k) (hS : x ∈ S) :
    (nd.child H S).ph (rank S x) = nd.ph x := by
  obtain ⟨h1, h2⟩ := xm_keptL_rank hx hS
  rw [xm_child_ph_lt nd H S h1, h2]

theorem xm_child_ph_sig {i : ℕ} (hi : i < (xm_keptL nd.k S).length + 1) :
    (nd.child H S).ph i = nd.ph (Node.xmSig nd S i) := by
  unfold Node.xmSig
  split_ifs with h
  · exact xm_child_ph_lt nd H S h
  · have : i = (xm_keptL nd.k S).length := by omega
    subst this; exact xm_child_ph_rt nd H S

end child

theorem xm_length_filter_head_mem (l : List Arc) (T : Finset ℕ) :
    (l.filter (fun e => e.head ∈ T)).length = ∑ v ∈ T, (l.filter (fun e => e.head = v)).length := by
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.filter_cons]
    by_cases h : e.head ∈ T
    · simp only [h, decide_true, if_true, List.length_cons, ih]
      rw [show (∑ v ∈ T, (if decide (e.head = v) = true then
          (e :: List.filter (fun e => decide (e.head = v)) es) else
          List.filter (fun e => decide (e.head = v)) es).length) =
          ∑ v ∈ T, ((List.filter (fun e => decide (e.head = v)) es).length +
            if e.head = v then 1 else 0) by
        apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp_all]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, ih]
      apply Finset.sum_congr rfl; intro v hv
      have : e.head ≠ v := fun h' => h (h' ▸ hv)
      simp [this]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem xm_list_sum_map_filter' {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

theorem xm_rank_lt_of_mem {k : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x < k) (hS : x ∈ S) :
    rank S x < (xm_keptL k S).length := (xm_keptL_rank hx hS).1

theorem xm_child_cut (nd : Node) (H : List ℕ) (S : Finset ℕ) (htail : ∀ e ∈ nd.arcs, e.tail < nd.k)
    (X : Finset ℕ) (hX : ∀ x ∈ X, x < nd.k ∧ x ∈ S) :
    cut (nd.child H S).net (X.image (rank S)) = cut nd.net X := by
  have hmem : ∀ y, y < nd.k → y ∈ S → (rank S y ∈ X.image (rank S) ↔ y ∈ X) := by
    intro y hy hyS
    constructor
    · intro h
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 h
      have := xm_rank_inj (hX x hx).1 (hX x hx).2 hy hyS hxy
      exact this ▸ hx
    · intro h; exact Finset.mem_image_of_mem _ h
  have hlt : ∀ z ∈ X.image (rank S), z < (xm_keptL nd.k S).length := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact xm_rank_lt_of_mem (hX x hx).1 (hX x hx).2
  unfold cut weight Node.net
  simp only [xm_child_arcs, xm_child_k, List.map_map]
  rw [xm_list_sum_map_filter']
  congr 1
  apply List.map_congr_left
  intro e he
  have ht := htail e he
  simp only [Function.comp, Finset.mem_sdiff, Finset.mem_range]
  by_cases hp : e.head ∈ S ∧ e.head < nd.k
  · rw [if_pos (by simpa using hp)]
    simp only [hmem e.head hp.2 hp.1]
    by_cases hq : e.tail ∈ S ∧ e.tail < nd.k
    · simp only [if_pos hq, hmem e.tail hq.2 hq.1]
      have := xm_rank_lt_of_mem hq.2 hq.1
      simp only [show rank S e.tail < (xm_keptL nd.k S).length + 1 by omega, true_and, ht]
    · simp only [if_neg hq]
      have h1 : (xm_keptL nd.k S).length ∉ X.image (rank S) := fun h => by
        have := hlt _ h; omega
      have h2 : e.tail ∉ X := fun h => hq ⟨(hX _ h).2, (hX _ h).1⟩
      simp [h1, h2, ht]
  · rw [if_neg (by simpa using hp)]
    have : e.head ∉ X := fun h => hp ⟨(hX _ h).2, (hX _ h).1⟩
    simp [this]

theorem xm_child_indeg (nd : Node) (H : List ℕ) (S : Finset ℕ) {v : ℕ} (hv : v < nd.k) (hvS : v ∈ S) :
    indegree (nd.child H S).net (rank S v) = indegree nd.net v := by
  unfold indegree Node.net
  simp only [xm_child_arcs, List.filter_map, List.length_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp, Bool.decide_and]
  by_cases h : e.head = v
  · subst h; simp [hv, hvS]
  · by_cases hp : e.head ∈ S ∧ e.head < nd.k
    · have : rank S e.head ≠ rank S v := fun h' => h (xm_rank_inj hp.2 hp.1 hv hvS h')
      simp [this, h]
    · simp only [h, decide_false, Bool.and_eq_false_iff]
      by_cases h1 : e.head ∈ S
      · right; simp [h1]; by_contra h2; exact hp ⟨h1, by omega⟩
      · right; simp [h1]

theorem xm_keptL_length (k : ℕ) (S : Finset ℕ) :
    (xm_keptL k S).length = ((Finset.range k).filter (· ∈ S)).card := rfl

theorem xm_child_arcs_length (nd : Node) (H : List ℕ) (S : Finset ℕ) :
    (nd.child H S).arcs.length =
      ∑ v ∈ (Finset.range nd.k).filter (· ∈ S), indegree nd.net v := by
  rw [xm_child_arcs, List.length_map]
  unfold indegree Node.net
  rw [← xm_length_filter_head_mem]
  congr 1
  apply List.filter_congr
  intro e _
  simp [and_comm]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure NodeOK (G : Network) (r : ℕ) (b : ℕ → ℕ) (J : Finset ℕ) (U η : ℝ) (nd : Node) : Prop where
  wf : NodeWF G.vertices.card G.arcs.length J.card nd
  inj : ∀ x y, x < nd.k → y < nd.k → nd.ph x = nd.ph y → x = y
  root : nd.ph nd.rt = r
  terms : ∀ t ∈ nd.J, nd.ph t ∈ J
  cutEq : ∀ X ⊆ Finset.range nd.k \ {nd.rt}, cut nd.net X = cut G (X.image nd.ph)
  indeg : ∀ v ∈ Finset.range nd.k \ {nd.rt}, 1 + indegree nd.net v ≤ b (nd.ph v)
  transfer : ∀ t ∈ nd.J, ∀ Y, PairSide G r (nd.ph t) Y →
    ∃ X, PairSide nd.net nd.rt t X ∧ cut nd.net X ≤ cut G Y

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem xm_root_ph (G : Network) (r : ℕ) (J : Finset ℕ) {x : ℕ} (hx : x < G.vertices.card) :
    (rootNode G r J).ph x = x := by
  show (List.range G.vertices.card).getD x 0 = x
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_range]

theorem xm_root (hP : BatchParameters G r b J U η) : NodeOK G r b J U η (rootNode G r J) := by
  obtain ⟨hG, hV, hr, hb, -, -, hJ, -, -⟩ := hP
  have hmemV : ∀ x, x ∈ G.vertices ↔ x < G.vertices.card := fun x => by
    conv_lhs => rw [hV]
    exact Finset.mem_range
  have hnet : (rootNode G r J).net = G := by
    show (⟨Finset.range G.vertices.card, G.arcs⟩ : Network) = G
    rw [← hV]
  have himg : ∀ X ⊆ Finset.range G.vertices.card, X.image (rootNode G r J).ph = X := by
    intro X hX
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [xm_root_ph G r J (Finset.mem_range.1 (hX hx))]; exact hx
    · intro hy
      exact ⟨y, hy, xm_root_ph G r J (Finset.mem_range.1 (hX hy))⟩
  have hJV : ∀ t ∈ J, t < G.vertices.card ∧ t ≠ r := fun t ht => by
    have := hJ ht
    rw [Finset.mem_sdiff, Finset.mem_singleton, hmemV] at this
    exact this
  refine ⟨⟨(hmemV r).1 hr, fun e he => ?_, Finset.nodup_toList J, fun t ht => hJV t
    (Finset.mem_toList.1 ht), List.length_range, fun x hx => List.mem_range.1 hx, le_rfl,
    le_rfl, (Finset.length_toList J).le⟩, fun x y hx hy h => ?_, ?_, fun t ht => ?_,
    fun X hX => ?_, fun v hv => ?_, fun t ht Y hY => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hG e he
    exact ⟨(hmemV _).1 h1, (hmemV _).1 h2, h3⟩
  · rwa [xm_root_ph G r J hx, xm_root_ph G r J hy] at h
  · exact xm_root_ph G r J ((hmemV r).1 hr)
  · have ht' := Finset.mem_toList.1 ht
    rw [xm_root_ph G r J (hJV t ht').1]; exact ht'
  · rw [himg X (hX.trans Finset.sdiff_subset), hnet]
  · rw [hnet]
    have hv' : v ∈ G.vertices \ {r} := by
      have := hv
      rw [Finset.mem_sdiff, Finset.mem_range] at this
      rw [Finset.mem_sdiff, hmemV]; exact this
    show 1 + indegree G v ≤ b ((rootNode G r J).ph v)
    rw [xm_root_ph G r J (Finset.mem_range.1 (Finset.mem_sdiff.1 hv).1)]
    exact hb v hv'
  · have ht' := Finset.mem_toList.1 ht
    rw [xm_root_ph G r J (hJV t ht').1] at hY
    refine ⟨Y, ?_, by rw [hnet]⟩
    rw [hnet]; exact hY

section proj
variable {nd : Node}

theorem xm_wf (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) :
    NodeWF G.vertices.card G.arcs.length J.card nd := h.wf

theorem xm_terms (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) :
    ∀ t ∈ nd.J, nd.ph t ∈ J := h.terms

theorem xm_inj (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) :
    ∀ x y, x < nd.k → y < nd.k → nd.ph x = nd.ph y → x = y := h.inj

theorem xm_ok_ph_mem (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) {x : ℕ}
    (hx : x < nd.k) : nd.ph x ∈ G.vertices := by
  obtain ⟨-, -, -, -, hlen, hphi, -⟩ := h.wf
  rw [hP.2.1, Finset.mem_range]
  apply hphi
  show nd.phi.getD x 0 ∈ nd.phi
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem xm_ok_image_sub (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd)
    {X : Finset ℕ} (hX : X ⊆ Finset.range nd.k \ {nd.rt}) :
    X.image nd.ph ⊆ G.vertices \ {r} := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have hx' := hX hx
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hx'
  rw [Finset.mem_sdiff, Finset.mem_singleton]
  refine ⟨xm_ok_ph_mem hP h hx'.1, fun he => hx'.2 ?_⟩
  exact h.inj x nd.rt hx'.1 h.wf.1 (he.trans h.root.symm)

theorem xm_ok_net_valid (h : NodeOK G r b J U η nd) : nd.net.Valid := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h.wf.2.1 e he
  exact ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2, h3⟩

theorem xm_ok_cond (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) :
    Conditioned nd.net nd.rt (fun v => b (nd.ph v)) η := by
  intro X hX
  have hX' : X ⊆ Finset.range nd.k \ {nd.rt} := hX
  rw [h.cutEq X hX']
  have hm : mass (fun v => b (nd.ph v)) X = mass b (X.image nd.ph) := by
    unfold mass
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact h.inj x y (Finset.mem_range.1 (Finset.mem_sdiff.1 (hX' hx)).1)
      (Finset.mem_range.1 (Finset.mem_sdiff.1 (hX' hy)).1) hxy
  rw [hm]
  exact hP.2.2.2.2.1 _ (xm_ok_image_sub hP h hX')

theorem xm_enc_valid (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) {H : List ℕ}
    (hH : ∀ t ∈ H, t ∈ nd.J) : (encQ nd H U).Valid := by
  have hU := hP.2.2.2.2.2.2.2.1
  have hrt := h.wf.1
  refine ⟨fun e he => ?_, by simp [encQ]; omega, by simp [encQ], by simp [encQ]; omega⟩
  simp only [encQ, List.mem_append, List.mem_map] at he
  simp only [encQ, Finset.mem_range]
  rcases he with he | ⟨t, ht, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h.wf.2.1 e he
    exact ⟨by omega, by omega, h3⟩
  · have := (h.wf.2.2.2.1 t (hH t ht)).1
    exact ⟨show t < nd.k + 1 by omega, show nd.k < nd.k + 1 by omega, hU.le⟩

theorem xm_leaf_valid (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd) {t : ℕ}
    (ht : nd.J = [t]) : (leafQ nd t).Valid := by
  have htJ : t ∈ nd.J := by rw [ht]; exact List.mem_singleton_self t
  obtain ⟨h1, h2⟩ := h.wf.2.2.2.1 t htJ
  exact ⟨xm_ok_net_valid h, Finset.mem_range.2 h.wf.1, Finset.mem_range.2 h1, Ne.symm h2⟩

theorem xm_leafCut_eq (h : NodeOK G r b J U η nd) (S : Finset ℕ) : leafCut nd S = cut nd.net S := by
  unfold leafCut cut weight Node.net
  congr 1
  apply List.map_congr_left
  intro e he
  have := (h.wf.2.1 e he).1
  simp only [Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.head ∈ S <;> by_cases h2 : e.tail ∈ S <;> simp [h1, h2, this]

theorem xm_ok_optimal_transfer (hP : BatchParameters G r b J U η) (h : NodeOK G r b J U η nd)
    {t : ℕ} (htJ : t ∈ nd.J) {S : Finset ℕ} (hS : OptimalPair nd.net nd.rt t S) :
    OptimalPair G r (nd.ph t) (S.image nd.ph) ∧ cut G (S.image nd.ph) = cut nd.net S := by
  have hSsub : S ⊆ Finset.range nd.k \ {nd.rt} := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hS.1.1.1 hx, fun he => hS.1.1.2.2 (he ▸ hx)⟩
  have himg := xm_ok_image_sub hP h hSsub
  have hcut := (h.cutEq S hSsub).symm
  refine ⟨⟨⟨⟨himg.trans Finset.sdiff_subset, hS.1.1.2.1.image _,
    fun hr => by simpa using himg hr⟩, Finset.mem_image_of_mem _ hS.1.2⟩, fun Y hY => ?_⟩, hcut⟩
  obtain ⟨X, hX, hXY⟩ := h.transfer t htJ Y hY
  rw [hcut]
  exact (hS.2 X hX).trans hXY

end proj

theorem xm_leaf (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd) {t : ℕ}
    (ht : nd.J = [t]) :
    (O (leafQ nd t)).shore ⊆ Finset.range nd.k ∧ nd.rt ∉ (O (leafQ nd t)).shore ∧
    t ∈ (O (leafQ nd t)).shore ∧
    OptimalPair G r (nd.ph t) ((O (leafQ nd t)).shore.image nd.ph) ∧
    cut G ((O (leafQ nd t)).shore.image nd.ph) = leafCut nd (O (leafQ nd t)).shore := by
  have htJ : t ∈ nd.J := by rw [ht]; exact List.mem_singleton_self t
  have hc := hO _ (xm_leaf_valid hP h ht)
  have hopt : OptimalPair nd.net nd.rt t (O (leafQ nd t)).shore :=
    flowCutAnswer_optimal _ _ _ _ _ hc.2
  obtain ⟨h1, h2⟩ := xm_ok_optimal_transfer hP h htJ hopt
  exact ⟨hopt.1.1.1, hopt.1.1.2.2, hopt.1.2, h1, by rw [h2, xm_leafCut_eq h]⟩

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem xm_enc_facts (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd) {H : List ℕ}
    (hHs : H.Sublist nd.J) :
    (O (encQ nd H U)).shore ⊆ Finset.range (nd.k + 1) ∧ nd.rt ∉ (O (encQ nd H U)).shore ∧
    (∀ t ∈ H, t ∉ (O (encQ nd H U)).shore → ∀ X, PairSide nd.net nd.rt t X → U ≤ cut nd.net X) ∧
    (∀ t ∈ H, t ∈ (O (encQ nd H U)).shore →
      ∃ X, OptimalPair nd.net nd.rt t X ∧ X ⊆ (O (encQ nd H U)).shore) ∧
    (mass (fun v => b (nd.ph v)) ((O (encQ nd H U)).shore.erase nd.k) : ℝ) ≤
      U / η * (H.toFinset ∩ (O (encQ nd H U)).shore.erase nd.k).card := by
  have hHJ : ∀ t ∈ H, t ∈ nd.J := fun t ht => hHs.subset ht
  have hnd : H.Nodup := hHs.nodup h.wf.2.2.1
  set S := (O (encQ nd H U)).shore with hSdef
  have hv := xm_enc_valid hP h hHJ
  have hc := hO _ hv
  have hopt : OptimalPair (encQ nd H U).graph nd.rt nd.k S :=
    flowCutAnswer_optimal _ _ _ _ _ hc.2
  have hopt' := xm_encQ_optimal nd H U hnd S hopt
  have hrt : nd.rt ∈ nd.net.vertices := Finset.mem_range.2 h.wf.1
  have hJs : H.toFinset ⊆ nd.net.vertices \ {nd.rt} := by
    intro t ht
    obtain ⟨h1, h2⟩ := h.wf.2.2.2.1 t (hHJ t (List.mem_toFinset.1 ht))
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨Finset.mem_range.2 h1, h2⟩
  have hk : nd.k ∉ nd.net.vertices := by simp [Node.net]
  have henc := optimal_augmented_projection nd.net nd.rt H.toFinset U nd.k (xm_ok_net_valid h)
    hrt hJs hk S hopt'
  have hU : 0 < U := hP.2.2.2.2.2.2.2.1
  have hη : 0 < η := hP.2.2.2.2.2.2.2.2
  obtain ⟨p1, p2, -, p4⟩ := enclosure_properties nd.net nd.rt H.toFinset U
    (fun v => b (nd.ph v)) (xm_ok_net_valid h) hJs hU _ henc
  have hSsub : S ⊆ Finset.range (nd.k + 1) := hopt.1.1.1
  refine ⟨hSsub, hopt.1.1.2.2, fun t ht htS X hX => ?_, fun t ht htS => ?_,
    p4 η hη (xm_ok_cond hP h)⟩
  · exact p1 t (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 ht,
      fun h' => htS (Finset.mem_of_mem_erase h')⟩) X hX
  · have htk : t ≠ nd.k := (Nat.ne_of_lt (h.wf.2.2.2.1 t (hHJ t ht)).1)
    obtain ⟨X, hX, hXB⟩ := p2 t (Finset.mem_inter.2 ⟨List.mem_toFinset.2 ht,
      Finset.mem_erase.2 ⟨htk, htS⟩⟩)
    exact ⟨X, hX, hXB.trans (Finset.erase_subset _ _)⟩

theorem xm_ok_ph_lt {nd : Node} (h : NodeOK G r b J U η nd) {x : ℕ} (hx : x < nd.k) :
    nd.ph x < G.vertices.card := by
  obtain ⟨-, -, -, -, hlen, hphi, -⟩ := h.wf
  apply hphi
  show nd.phi.getD x 0 ∈ nd.phi
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem xm_keptL_length_lt {nd : Node} {S : Finset ℕ} (hrk : nd.rt < nd.k) (hrt : nd.rt ∉ S) :
    (xm_keptL nd.k S).length + 1 ≤ nd.k := by
  rw [xm_keptL_length]
  have hsub : (Finset.range nd.k).filter (· ∈ S) ⊆ (Finset.range nd.k).erase nd.rt := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_erase.2 ⟨fun he => hrt (he ▸ hx.2), hx.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 hrk), Finset.card_range] at this
  omega

theorem xm_child_ok {nd : Node} (h : NodeOK G r b J U η nd) {H : List ℕ} (hHs : H.Sublist nd.J)
    {S : Finset ℕ} (hrt : nd.rt ∉ S)
    (hopt : ∀ t ∈ H, t ∈ S → ∃ X, OptimalPair nd.net nd.rt t X ∧ X ⊆ S) :
    NodeOK G r b J U η (nd.child H S) := by
  have hHJ : ∀ t ∈ H, t ∈ nd.J := fun t ht => hHs.subset ht
  have hnd : H.Nodup := hHs.nodup h.wf.2.2.1
  obtain ⟨hrk, harcs, -, hJk, -, -, hkN, hmM, hJN⟩ := h.wf
  set L := (xm_keptL nd.k S).length with hL
  have hJ' : ∀ t' ∈ (nd.child H S).J, ∃ t ∈ H, t ∈ S ∧ t < nd.k ∧ rank S t = t' := by
    intro t' ht'
    rw [xm_child_J, List.mem_map] at ht'
    obtain ⟨t, ht, rfl⟩ := ht'
    rw [List.mem_filter] at ht
    simp only [decide_eq_true_eq] at ht
    exact ⟨t, ht.1, ht.2.1, ht.2.2, rfl⟩
  have hsig : ∀ i < L, Node.xmSig nd S i = (xm_keptL nd.k S).getD i 0 := fun i hi => by
    unfold Node.xmSig; rw [if_pos hi]
  have hsigk : ∀ i < L + 1, Node.xmSig nd S i < nd.k := fun i hi => by
    unfold Node.xmSig; split_ifs with h'
    · exact (xm_keptL_getD h').1
    · exact hrk
  have hlen := xm_keptL_length_lt (S := S) hrk hrt
  refine ⟨⟨by rw [xm_child_rt, xm_child_k]; omega, ?_, ?_, ?_, by simp [xm_child_phi, xm_child_k], ?_,
    by rw [xm_child_k]; omega, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro e' he'
    rw [xm_child_arcs, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    rw [List.mem_filter] at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨-, -, hc⟩ := harcs e he.1
    rw [xm_child_k]
    refine ⟨?_, ?_, hc⟩
    · show (if e.tail ∈ S ∧ e.tail < nd.k then rank S e.tail else L) < L + 1
      split_ifs with hq
      · have := xm_rank_lt_of_mem hq.2 hq.1; omega
      · omega
    · show rank S e.head < L + 1
      have := xm_rank_lt_of_mem he.2.2 he.2.1; omega
  ·
    rw [xm_child_J]
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro x hx y hy hxy
    rw [List.mem_filter] at hx hy
    simp only [decide_eq_true_eq] at hx hy
    exact xm_rank_inj hx.2.2 hx.2.1 hy.2.2 hy.2.1 hxy
  ·
    intro t' ht'
    obtain ⟨t, -, htS, htk, rfl⟩ := hJ' t' ht'
    have := xm_rank_lt_of_mem htk htS
    rw [xm_child_k, xm_child_rt]; omega
  ·
    intro x hx
    rw [xm_child_phi, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · exact xm_ok_ph_lt h (xm_mem_keptL.1 hy).1
    · exact xm_ok_ph_lt h hrk
  · rw [xm_child_arcs, List.length_map]
    exact (List.length_filter_le _ _).trans hmM
  · rw [xm_child_J, List.length_map]
    exact (List.length_filter_le _ _).trans (hHs.length_le.trans hJN)
  ·
    intro x y hx hy hxy
    rw [xm_child_k] at hx hy
    rw [xm_child_ph_sig nd H S hx, xm_child_ph_sig nd H S hy] at hxy
    have he := h.inj _ _ (hsigk x hx) (hsigk y hy) hxy
    by_cases hxL : x < L <;> by_cases hyL : y < L
    · rw [hsig x hxL, hsig y hyL] at he
      rw [← (xm_keptL_getD hxL).2.2, ← (xm_keptL_getD hyL).2.2, he]
    · exfalso
      have : Node.xmSig nd S y = nd.rt := by unfold Node.xmSig; rw [if_neg hyL]
      rw [this, hsig x hxL] at he
      exact hrt (he ▸ (xm_keptL_getD hxL).2.1)
    · exfalso
      have : Node.xmSig nd S x = nd.rt := by unfold Node.xmSig; rw [if_neg hxL]
      rw [this, hsig y hyL] at he
      exact hrt (he.symm ▸ (xm_keptL_getD hyL).2.1)
    · omega
  · rw [xm_child_rt, xm_child_ph_rt]; exact h.root
  · intro t' ht'
    obtain ⟨t, ht, htS, htk, rfl⟩ := hJ' t' ht'
    rw [xm_child_ph_rank nd H S htk htS]
    exact h.terms t (hHJ t ht)
  ·
    intro X' hX'
    rw [xm_child_k, xm_child_rt] at hX'
    have hX'L : ∀ i ∈ X', i < L := fun i hi => by
      have := hX' hi
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at this
      omega
    set X := X'.image (Node.xmSig nd S) with hXdef
    have hXS : ∀ x ∈ X, x < nd.k ∧ x ∈ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [hsig i (hX'L i hi)]
      exact ⟨(xm_keptL_getD (hX'L i hi)).1, (xm_keptL_getD (hX'L i hi)).2.1⟩
    have hXX : X.image (rank S) = X' := by
      rw [hXdef, Finset.image_image]
      rw [Finset.image_congr (g := id) (fun i hi => by
        simp only [Function.comp, id]
        rw [hsig i (hX'L i hi)]; exact (xm_keptL_getD (hX'L i hi)).2.2)]
      exact Finset.image_id
    have hXsub : X ⊆ Finset.range nd.k \ {nd.rt} := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      exact ⟨(hXS x hx).1, fun he => hrt (he ▸ (hXS x hx).2)⟩
    have hph : X.image nd.ph = X'.image (nd.child H S).ph := by
      rw [hXdef, Finset.image_image]
      exact Finset.image_congr (fun i hi => (xm_child_ph_sig nd H S
        (show i < L + 1 from (hX'L i hi).trans (Nat.lt_succ_self _))).symm)
    rw [← hXX, xm_child_cut nd H S (fun e he => (harcs e he).1) X hXS, h.cutEq X hXsub, hph, hXX]
  ·
    intro v' hv'
    rw [xm_child_k, xm_child_rt, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hv'
    have hvL : v' < L := by omega
    obtain ⟨hvk, hvS, hrank⟩ := xm_keptL_getD hvL
    rw [← hrank, xm_child_indeg nd H S hvk hvS, hrank, xm_child_ph_lt nd H S hvL]
    refine h.indeg _ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
    exact ⟨hvk, fun he => hrt (he ▸ hvS)⟩
  ·
    intro t' ht' Y hY
    obtain ⟨t, ht, htS, htk, rfl⟩ := hJ' t' ht'
    rw [xm_child_ph_rank nd H S htk htS] at hY
    obtain ⟨X, hX, hXY⟩ := h.transfer t (hHJ t ht) Y hY
    obtain ⟨X₀, hX₀, hX₀S⟩ := hopt t ht htS
    have hX₀k : ∀ x ∈ X₀, x < nd.k ∧ x ∈ S := fun x hx =>
      ⟨Finset.mem_range.1 (hX₀.1.1.1 hx), hX₀S hx⟩
    refine ⟨X₀.image (rank S), ⟨⟨?_, hX₀.1.1.2.1.image _, ?_⟩, Finset.mem_image_of_mem _ hX₀.1.2⟩,
      ?_⟩
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      have := xm_rank_lt_of_mem (hX₀k x hx).1 (hX₀k x hx).2
      show rank S x ∈ Finset.range (nd.child H S).k
      rw [xm_child_k, Finset.mem_range]; omega
    · intro hi
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hi
      have := xm_rank_lt_of_mem (hX₀k x hx).1 (hX₀k x hx).2
      rw [xm_child_rt] at hxe; omega
    · rw [xm_child_cut nd H S (fun e he => (harcs e he).1) X₀ hX₀k]
      exact (hX₀.2 X hX).trans hXY

theorem xm_half_sublist (nd : Node) {H : List ℕ} (hH : H = nd.half1 ∨ H = nd.half2) :
    H.Sublist nd.J := by
  rcases hH with rfl | rfl
  · exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  · exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem xm_child (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd)
    (h2 : 2 ≤ nd.J.length) {H : List ℕ} (hH : H = nd.half1 ∨ H = nd.half2) :
    NodeOK G r b J U η (nd.child H (O (encQ nd H U)).shore) ∧
    (∀ t ∈ H, t ∉ (O (encQ nd H U)).shore → ∀ Y, PairSide G r (nd.ph t) Y → U ≤ cut G Y) ∧
    (nd.child H (O (encQ nd H U)).shore).J.map (nd.child H (O (encQ nd H U)).shore).ph =
      (H.filter (fun t => t ∈ (O (encQ nd H U)).shore)).map nd.ph := by
  have hHs := xm_half_sublist nd hH
  have hHJ : ∀ t ∈ H, t ∈ nd.J := fun t ht => hHs.subset ht
  obtain ⟨-, hrt, hfar, hopt, -⟩ := xm_enc_facts hP hO h hHs
  set S := (O (encQ nd H U)).shore
  refine ⟨xm_child_ok h hHs hrt hopt, fun t ht htS Y hY => ?_, ?_⟩
  · obtain ⟨X, hX, hXY⟩ := h.transfer t (hHJ t ht) Y hY
    exact (hfar t ht htS X hX).trans hXY
  · rw [xm_child_J, List.map_map]
    have hf : H.filter (fun t => decide (t ∈ S ∧ t < nd.k)) = H.filter (fun t => decide (t ∈ S)) := by
      apply List.filter_congr
      intro t ht
      have := (h.wf.2.2.2.1 t (hHJ t ht)).1
      simp [this]
    rw [hf]
    apply List.map_congr_left
    intro t ht
    rw [List.mem_filter] at ht
    simp only [decide_eq_true_eq] at ht
    exact xm_child_ph_rank nd H S (h.wf.2.2.2.1 t (hHJ t ht.1)).1 ht.2

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

variable {G : Network} {r : ℕ} {b : ℕ → ℕ} {J : Finset ℕ} {U η : ℝ}

theorem xm_clog_half (c x : ℕ) (hc : 2 ≤ c) (hx : x ≤ c - c / 2) :
    Nat.clog 2 x + 1 ≤ Nat.clog 2 c := by
  have hK := Nat.le_pow_clog (by norm_num : 1 < 2) c
  have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
  set K := Nat.clog 2 c
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [hK'] at hK ⊢
  have : x ≤ 2 ^ K' := by rw [pow_succ] at hK; omega
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 this
  omega

theorem xm_encQ_size (nd : Node) (H : List ℕ) (U : ℝ) :
    (encQ nd H U).graph.size = nd.k + 1 + nd.arcs.length + H.length := by
  simp [encQ, Network.size]; ring

theorem xm_leafQ_size (nd : Node) (t : ℕ) : (leafQ nd t).graph.size = nd.k + nd.arcs.length := by
  simp [leafQ, Node.net, Network.size]

theorem xm_half1_length (nd : Node) : nd.half1.length = nd.J.length / 2 := by
  simp only [Node.half1, subL, List.drop_zero, List.length_take]; omega

theorem xm_half2_length (nd : Node) : nd.half2.length = nd.J.length - nd.J.length / 2 := by
  simp only [Node.half2, subL, List.length_take, List.length_drop]; omega

theorem xm_treeC_leaf (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (nd : Node)
    (h : nd.J.length ≤ 1) : treeC O U w nd = nd.k + nd.arcs.length + w := by
  rw [treeC, dif_pos h, xm_leafQ_size]

theorem xm_treeC_node (O : ExactQuery → ExactAnswer) (U : ℝ) (w : ℕ) (nd : Node)
    (h : 2 ≤ nd.J.length) : treeC O U w nd =
    ((encQ nd nd.half1 U).graph.size + w +
      (if (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore))) +
    ((encQ nd nd.half2 U).graph.size + w +
      (if (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore))) := by
  rw [treeC, dif_neg (by omega)]

theorem xm_child_measures (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd) {H : List ℕ}
    (hHs : H.Sublist nd.J) :
    NodeOK G r b J U η (nd.child H (O (encQ nd H U)).shore) ∧
    (nd.child H (O (encQ nd H U)).shore).k ≤ nd.k ∧
    (nd.child H (O (encQ nd H U)).shore).arcs.length ≤ nd.arcs.length ∧
    (nd.child H (O (encQ nd H U)).shore).J.length ≤ H.length ∧
    (((nd.child H (O (encQ nd H U)).shore).k +
      (nd.child H (O (encQ nd H U)).shore).arcs.length : ℕ) : ℝ) ≤
      1 + U / η * (nd.child H (O (encQ nd H U)).shore).J.length := by
  obtain ⟨hSsub, hrt, -, hopt, hmass⟩ := xm_enc_facts hP hO h hHs
  set S := (O (encQ nd H U)).shore with hSdef
  have hU : 0 < U := hP.2.2.2.2.2.2.2.1
  have hη : 0 < η := hP.2.2.2.2.2.2.2.2
  refine ⟨xm_child_ok h hHs hrt hopt, ?_, ?_, child_J_length_le _ _ _, ?_⟩
  · rw [xm_child_k]; exact xm_keptL_length_lt h.wf.1 hrt
  · rw [xm_child_arcs, List.length_map]; exact List.length_filter_le _ _
  · have hS0 : (Finset.range nd.k).filter (· ∈ S) = S.erase nd.k := by
      ext x
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        have := Finset.mem_range.1 (hSsub h2)
        exact ⟨by omega, h2⟩
    have hnat : (nd.child H S).k + (nd.child H S).arcs.length ≤
        1 + mass (fun v => b (nd.ph v)) (S.erase nd.k) := by
      rw [xm_child_k, xm_child_arcs_length, xm_keptL_length, hS0]
      have : (S.erase nd.k).card + ∑ v ∈ S.erase nd.k, indegree nd.net v ≤
          mass (fun v => b (nd.ph v)) (S.erase nd.k) := by
        unfold mass
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro v hv
        apply h.indeg
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
        have h1 := Finset.mem_erase.1 hv
        have := Finset.mem_range.1 (hSsub h1.2)
        exact ⟨by omega, fun he => hrt (he ▸ h1.2)⟩
      omega
    have hcard : (H.toFinset ∩ S.erase nd.k).card ≤ (nd.child H S).J.length := by
      rw [xm_child_J, List.length_map]
      refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
      intro x hx
      rw [Finset.mem_inter, List.mem_toFinset, Finset.mem_erase] at hx
      rw [List.mem_toFinset, List.mem_filter]
      have := Finset.mem_range.1 (hSsub hx.2.2)
      refine ⟨hx.1, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨hx.2.2, by omega⟩
    have hK : 0 ≤ U / η := (div_pos hU hη).le
    have h1 : ((nd.child H S).k + (nd.child H S).arcs.length : ℝ) ≤
        1 + (mass (fun v => b (nd.ph v)) (S.erase nd.k) : ℝ) := by exact_mod_cast hnat
    have h2 : ((H.toFinset ∩ S.erase nd.k).card : ℝ) ≤ ((nd.child H S).J.length : ℝ) := by
      exact_mod_cast hcard
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem xm_vol_aux (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) (w : ℕ) :
    ∀ c : ℕ, ∀ nd : Node, NodeOK G r b J U η nd → nd.J.length = c → 1 ≤ c →
    (treeC O U w nd : ℝ) ≤ (2 + 2 * (w : ℝ)) * ((nd.k + nd.arcs.length : ℕ) + 1) +
      (6 + 6 * (w : ℝ)) * (1 + U / η) * c * ((Nat.clog 2 c : ℝ) + 1) := by
  have hU : 0 < U := hP.2.2.2.2.2.2.2.1
  have hη : 0 < η := hP.2.2.2.2.2.2.2.2
  have hK : 0 ≤ U / η := (div_pos hU hη).le
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro nd h hc hc1
  rcases Nat.lt_or_ge c 2 with hlt | hge
  · rw [xm_treeC_leaf O U w nd (by omega)]
    have : (0 : ℝ) ≤ (6 + 6 * (w : ℝ)) * (1 + U / η) * c * ((Nat.clog 2 c : ℝ) + 1) := by
      positivity
    push_cast
    nlinarith

  set K := U / η with hKdef
  set A : ℝ := 1 + w with hA
  have half : ∀ H : List ℕ, (H = nd.half1 ∨ H = nd.half2) → H.length ≤ c - c / 2 →
      ((if (nd.child H (O (encQ nd H U)).shore).J = [] then 0
        else treeC O U w (nd.child H (O (encQ nd H U)).shore) : ℕ) : ℝ) ≤
        4 * A + (2 * A * K + 6 * A * (1 + K) * (Nat.clog 2 c : ℝ)) *
          (nd.child H (O (encQ nd H U)).shore).J.length := by
    intro H hH hHlen
    have hHs := xm_half_sublist nd hH
    obtain ⟨hok, -, -, hJl, hsz⟩ := xm_child_measures hP hO h hHs
    set C := nd.child H (O (encQ nd H U)).shore with hC
    have hpos : 0 ≤ (2 * A * K + 6 * A * (1 + K) * (Nat.clog 2 c : ℝ)) * C.J.length := by
      positivity
    split_ifs with hE
    · push_cast; linarith
    have hc' : 1 ≤ C.J.length := List.length_pos_iff.2 hE
    have hlt : C.J.length < c := by
      have := hHs.length_le; rw [hc] at this
      rcases hH with rfl | rfl
      · have := half1_length_lt nd (by omega); omega
      · have := half2_length_lt nd (by omega); omega
    have hih := ih _ hlt C hok rfl hc'
    have hcl := xm_clog_half c C.J.length hge (hJl.trans hHlen)
    have hcl' : (Nat.clog 2 C.J.length : ℝ) + 1 ≤ (Nat.clog 2 c : ℝ) := by exact_mod_cast hcl
    set j : ℝ := (C.J.length : ℝ)
    have hj : 0 ≤ j := Nat.cast_nonneg _
    have e1 : 6 * A * (1 + K) * j * ((Nat.clog 2 C.J.length : ℝ) + 1) ≤
        6 * A * (1 + K) * j * (Nat.clog 2 c : ℝ) :=
      mul_le_mul_of_nonneg_left hcl' (by positivity)
    have e2 : (2 + 2 * (w : ℝ)) * (((C.k + C.arcs.length : ℕ) : ℝ) + 1) ≤
        (2 + 2 * (w : ℝ)) * (2 + K * j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have : (6 + 6 * (w : ℝ)) * (1 + K) * j * ((Nat.clog 2 C.J.length : ℝ) + 1) =
        6 * A * (1 + K) * j * ((Nat.clog 2 C.J.length : ℝ) + 1) := by rw [hA]; ring
    nlinarith
  have hl1 := xm_half1_length nd
  have hl2 := xm_half2_length nd
  have b1 := half nd.half1 (Or.inl rfl) (by omega)
  have b2 := half nd.half2 (Or.inr rfl) (by omega)
  have j1 := child_J_length_le nd nd.half1 (O (encQ nd nd.half1 U)).shore
  have j2 := child_J_length_le nd nd.half2 (O (encQ nd nd.half2 U)).shore
  rw [xm_treeC_node O U w nd (by omega), xm_encQ_size, xm_encQ_size]
  set C1 := (if (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore))
  set C2 := (if (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore))
  set c1 := (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J.length
  set c2 := (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J.length
  have hcc : ((c1 : ℕ) : ℝ) + ((c2 : ℕ) : ℝ) ≤ c := by
    have : c1 + c2 ≤ c := by omega
    exact_mod_cast this
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hge
  have hlen : ((nd.half1.length : ℕ) : ℝ) + ((nd.half2.length : ℕ) : ℝ) = c := by
    have : nd.half1.length + nd.half2.length = c := by omega
    exact_mod_cast this
  set L : ℝ := (Nat.clog 2 c : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  set km : ℝ := ((nd.k + nd.arcs.length : ℕ) : ℝ)
  have hkm : 0 ≤ km := Nat.cast_nonneg _
  have hc1' : 0 ≤ ((c1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc2' : 0 ≤ ((c2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsum : (2 * A * K + 6 * A * (1 + K) * L) * (c1 : ℝ) +
      (2 * A * K + 6 * A * (1 + K) * L) * (c2 : ℝ) ≤ (2 * A * K + 6 * A * (1 + K) * L) * c := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcc (by positivity)
  have hcast : ((nd.k + 1 + nd.arcs.length + nd.half1.length + w + C1 +
      (nd.k + 1 + nd.arcs.length + nd.half2.length + w + C2) : ℕ) : ℝ) =
      2 * km + 2 + (((nd.half1.length : ℕ) : ℝ) + ((nd.half2.length : ℕ) : ℝ)) + 2 * w +
        (C1 : ℝ) + (C2 : ℝ) := by
    simp only [km]; push_cast; ring
  rw [hcast, hlen]
  have hAK : 0 ≤ A * K * c := by positivity
  have hAKL : 0 ≤ A * (1 + K) * c * L := by positivity
  have hwc : (w : ℝ) * 2 ≤ (w : ℝ) * c := mul_le_mul_of_nonneg_left hcR hw
  have hkmw : 0 ≤ (w : ℝ) * km := mul_nonneg hw hkm
  have hKc : 0 ≤ K * c := by positivity
  have hwKc : 0 ≤ (w : ℝ) * (K * c) := mul_nonneg hw hKc
  simp only [hA] at b1 b2 hsum hAK hAKL ⊢
  nlinarith

theorem xm_vol (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd) (hne : nd.J ≠ []) (w : ℕ) :
    (treeC O U w nd : ℝ) ≤ (2 + 2 * (w : ℝ)) * ((nd.k + nd.arcs.length : ℕ) + 1) +
      (6 + 6 * (w : ℝ)) * (1 + U / η) * nd.J.length * ((Nat.clog 2 nd.J.length : ℝ) + 1) :=
  xm_vol_aux hP hO w _ nd h rfl (List.length_pos_iff.2 hne)

theorem xm_poly_aux (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) (w : ℕ) :
    ∀ c : ℕ, ∀ nd : Node, NodeOK G r b J U η nd → nd.J.length = c → 1 ≤ c →
    treeC O U w nd + 2 * (nd.k + nd.arcs.length + c + 1 + w) ≤
      3 * c * (nd.k + nd.arcs.length + c + 1 + w) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro nd h hc hc1
  rcases Nat.lt_or_ge c 2 with hlt | hge
  · rw [xm_treeC_leaf O U w nd (by omega)]
    have : c = 1 := by omega
    subst this; omega
  set s := nd.k + nd.arcs.length + c + 1 + w with hs
  have half : ∀ H : List ℕ, (H = nd.half1 ∨ H = nd.half2) →
      ((nd.child H (O (encQ nd H U)).shore).J = [] →
        (if (nd.child H (O (encQ nd H U)).shore).J = [] then 0
          else treeC O U w (nd.child H (O (encQ nd H U)).shore)) = 0) ∧
      ((nd.child H (O (encQ nd H U)).shore).J ≠ [] →
        (if (nd.child H (O (encQ nd H U)).shore).J = [] then 0
          else treeC O U w (nd.child H (O (encQ nd H U)).shore)) + 2 * s ≤
          3 * (nd.child H (O (encQ nd H U)).shore).J.length * s) := by
    intro H hH
    have hHs := xm_half_sublist nd hH
    obtain ⟨hok, hk, hm, hJl, -⟩ := xm_child_measures hP hO h hHs
    set C := nd.child H (O (encQ nd H U)).shore with hC
    refine ⟨fun hE => by rw [if_pos hE], fun hE => ?_⟩
    rw [if_neg hE]
    have hc' : 1 ≤ C.J.length := List.length_pos_iff.2 hE
    have hlt : C.J.length < c := by
      have := hHs.length_le; rw [hc] at this
      rcases hH with rfl | rfl
      · have := half1_length_lt nd (by omega); omega
      · have := half2_length_lt nd (by omega); omega
    have hih := ih _ hlt C hok rfl hc'
    set s' := C.k + C.arcs.length + C.J.length + 1 + w
    have hss : s' ≤ s := by omega
    have : (3 * C.J.length - 2) * s' ≤ (3 * C.J.length - 2) * s := Nat.mul_le_mul_left _ hss
    have e1 : 3 * C.J.length * s' = (3 * C.J.length - 2) * s' + 2 * s' := by
      rw [← Nat.add_mul]; congr 1; omega
    have e2 : 3 * C.J.length * s = (3 * C.J.length - 2) * s + 2 * s := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hl1 := xm_half1_length nd
  have hl2 := xm_half2_length nd
  obtain ⟨a1, b1⟩ := half nd.half1 (Or.inl rfl)
  obtain ⟨a2, b2⟩ := half nd.half2 (Or.inr rfl)
  have j1 := child_J_length_le nd nd.half1 (O (encQ nd nd.half1 U)).shore
  have j2 := child_J_length_le nd nd.half2 (O (encQ nd nd.half2 U)).shore
  rw [xm_treeC_node O U w nd (by omega), xm_encQ_size, xm_encQ_size]
  set C1 := (if (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore))
  set C2 := (if (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J = [] then 0
       else treeC O U w (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore))
  set c1 := (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J.length
  set c2 := (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J.length
  have hcs : ∀ x, x ≤ c → x * s ≤ c * s := fun x hx => Nat.mul_le_mul_right _ hx
  have hcs2 : (c1 + c2) * s ≤ c * s := hcs _ (by omega)
  have hc1s : (c1 + 1) * s ≤ c * s := hcs _ (by omega)
  have hc2s : (c2 + 1) * s ≤ c * s := hcs _ (by omega)
  have h2s : 2 * s ≤ c * s := hcs _ hge
  have hh : nd.half1.length + nd.half2.length = c := by omega
  have hc12 : c1 + c2 ≤ c := by omega
  have hc1c : c1 + 1 ≤ c := by omega
  have hc2c : c2 + 1 ≤ c := by omega
  by_cases E1 : (nd.child nd.half1 (O (encQ nd nd.half1 U)).shore).J = [] <;>
    by_cases E2 : (nd.child nd.half2 (O (encQ nd nd.half2 U)).shore).J = []
  · have := a1 E1; have := a2 E2
    nlinarith
  · have := a1 E1; have := b2 E2
    nlinarith
  · have := b1 E1; have := a2 E2
    nlinarith
  · have := b1 E1; have := b2 E2
    nlinarith

theorem xm_poly (hP : BatchParameters G r b J U η) {O : ExactQuery → ExactAnswer}
    (hO : LawfulExactOracle O) {nd : Node} (h : NodeOK G r b J U η nd) (hne : nd.J ≠ []) (w : ℕ) :
    treeC O U w nd ≤ 3 * nd.J.length * (nd.k + nd.arcs.length + nd.J.length + 1 + w) := by
  have := xm_poly_aux hP hO w _ nd h rfl (List.length_pos_iff.2 hne)
  omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def memOf (A : XSt) : ExactMemory := ⟨fun a => A.e a.toNat, fun a => A.f a.toNat⟩

noncomputable def sizeS (G : Network) (J : Finset ℕ) : ℕ := G.vertices.card + G.arcs.length + J.card + 1

noncomputable def Kreq (G : Network) (r : ℕ) (J : Finset ℕ) (O : ExactQuery → ExactAnswer) (U : ℝ) : ℕ :=
  64 * (p0Of G J + nodeSize (rootNode G r J) + 8 * treeC O U 1 (rootNode G r J) + 8 * sizeS G J + 1000)

def BatchRunOK (P : XS) : Prop :=
  ∀ (G : Network) (r : ℕ) (b : ℕ → ℕ) (J : Finset ℕ) (U η : ℝ), BatchParameters G r b J U η →
    ∀ O : ExactQuery → ExactAnswer, LawfulExactOracle O → ∀ K : ℕ, Kreq G r J O U ≤ K →
      ∃ t tr A', XExec K O P (X0 (batchingInput G r J U)) t tr A' ∧
        batchingOutput G r J U (memOf A') ∧
        t ≤ 2000 * treeC O U 1 (rootNode G r J) + 1000 * sizeS G J ∧
        exactVolume tr ≤ treeC O U 0 (rootNode G r J)

end ChenCapacityTerminals.Exact.XV


end


