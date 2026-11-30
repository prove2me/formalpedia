-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.SegmentCode.exists_segmentSeparated
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:27:59.675993+00:00
-- url     : https://prove2.me/submissions/0b40de60-0f2d-4cae-a3ee-59195f0688d6

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.SegmentCode
open RandomMatching CodeUnionBound
theorem h49_choose_mul_pow_le (n k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    (n.choose k : ℝ) * x^k ≤ (x+1)^n := by
  rw [add_pow]
  have ht : k ∈ Finset.range (n+1) := Finset.mem_range.2 (by omega)
  calc (n.choose k : ℝ) * x^k = x^k * 1^(n-k) * (n.choose k) := by ring
    _ ≤ ∑ m ∈ Finset.range (n+1), x^m * 1^(n-m) * (n.choose m) :=
      Finset.single_le_sum (f := fun m => x^m * 1^(n-m) * (n.choose m : ℝ))
        (fun m _ => by positivity) ht

theorem h49_nearly (a s : ℕ) (hs : s ≤ a) (hlarge : 99*a ≤ 100*s) :
    (a.choose s : ℝ)^2 * (1/2 : ℝ)^s ≤ (9/10 : ℝ)^a := by
  obtain ⟨t, rfl⟩ : ∃ t, a = s + t := ⟨a - s, by omega⟩
  have ht : 99 * t ≤ s := by omega
  rw [Nat.choose_symm_add]
  have hC := h49_choose_mul_pow_le (s+t) t (by omega) (1/100) (by norm_num)
  have hC' : ((s+t).choose t : ℝ) ≤ (101/100)^(s+t) * 100^t := by
    have h100 : (1/100:ℝ)^t * 100^t = 1 := by rw [← mul_pow]; norm_num
    calc ((s+t).choose t : ℝ) = ((s+t).choose t : ℝ) * (1/100)^t * 100^t := by
          rw [mul_assoc, h100, mul_one]
      _ ≤ (1/100 + 1)^(s+t) * 100^t := by gcongr
      _ = (101/100)^(s+t) * 100^t := by norm_num
  have hA : ((101/100:ℝ)^2 * (5/9))^s ≤ ((101/100:ℝ)^2 * (5/9))^(99*t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  have hAB : ((101/100:ℝ)^2 * (5/9))^99 * ((101/100)^2 * (100000/9)) ≤ 1 := by norm_num
  have hkey : ((101/100:ℝ)^2 * (5/9))^s * ((101/100)^2 * (100000/9))^t ≤ 1 := by
    calc ((101/100:ℝ)^2 * (5/9))^s * ((101/100)^2 * (100000/9))^t
        ≤ ((101/100:ℝ)^2 * (5/9))^(99*t) * ((101/100)^2 * (100000/9))^t := by gcongr
      _ = (((101/100:ℝ)^2 * (5/9))^99 * ((101/100)^2 * (100000/9)))^t := by
          rw [pow_mul, ← mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) hAB
  have g1 : ∀ (p q r : ℝ), (p^(s+t) * q^t)^2 * r^s = (p^2*r)^s * (p^2*q^2)^t := by intros; ring
  have g2 : ∀ (c A B : ℝ), (c*A)^s * (c*B)^t = c^(s+t) * (A^s * B^t) := by intros; ring
  have hexp : ((101/100:ℝ)^(s+t) * 100^t)^2 * (1/2)^s
      = (9/10:ℝ)^(s+t) * (((101/100:ℝ)^2 * (5/9))^s * ((101/100)^2 * (100000/9))^t) := by
    rw [g1, ← g2]; norm_num
  calc ((s+t).choose t : ℝ)^2 * (1/2)^s ≤ ((101/100:ℝ)^(s+t) * 100^t)^2 * (1/2)^s := by gcongr
    _ = _ := hexp
    _ ≤ (9/10:ℝ)^(s+t) * 1 := by gcongr
    _ = _ := mul_one _

theorem h49_card_event {K P a s : ℕ} (i j : Fin K) (hne : i ≠ j) (u v : Fin a → Fin P)
    (hv : Function.Injective v) :
    (segmentMatchingEvent s i j u v).card ≤ (a.choose s) ^ 2 * 2 ^ (K * P - s) := by
  classical
  let E : IncreasingPositions a s × IncreasingPositions a s → Finset (Fin K → Fin P → Bool) :=
    fun fg => Finset.univ.filter fun c => ∀ t, c i (u (fg.1.1 t)) = c j (v (fg.2.1 t))
  have hsub : segmentMatchingEvent s i j u v ⊆ Finset.univ.biUnion E := by
    intro c hc
    simp only [segmentMatchingEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨f, g, h⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨(f, g), Finset.mem_univ _, by simp [E, h]⟩
  have hE : ∀ fg, (E fg).card ≤ 2 ^ (K * P - s) := by
    rintro ⟨f, g⟩
    let T : Finset (Fin K × Fin P) := Finset.univ.image fun t => (j, v (g.1 t))
    have hT : T.card = s := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro t1 t2 h
      simp only [Prod.mk.injEq] at h
      exact g.2.injective (hv h.2)
    have hcardT : Fintype.card {x : Fin K × Fin P // x ∉ T} = K * P - s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hT, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    let φ : (Fin K → Fin P → Bool) → ({x : Fin K × Fin P // x ∉ T} → Bool) :=
      fun c x => c x.1.1 x.1.2
    have hinj : Set.InjOn φ (E (f, g)) := by
      intro c hc c' hc' heq
      simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
      have hoff : ∀ x : Fin K × Fin P, x ∉ T → c x.1 x.2 = c' x.1 x.2 := fun x hx =>
        congrFun heq ⟨x, hx⟩
      funext k p
      by_cases hkp : (k, p) ∈ T
      · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hkp
        simp only [Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have hn : (i, u (f.1 t)) ∉ T := by
          intro hm
          obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hm
          simp only [Prod.mk.injEq] at ht'
          exact hne ht'.1.symm
        rw [← hc t, ← hc' t]
        exact hoff _ hn
      · exact hoff (k, p) hkp
    calc (E (f, g)).card ≤ (Finset.univ : Finset ({x : Fin K × Fin P // x ∉ T} → Bool)).card :=
          Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = 2 ^ (K * P - s) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardT]
  have hIP : Fintype.card (IncreasingPositions a s) = a.choose s := by
    rw [Fintype.card_congr (increasingPositionsEquiv a s), Fintype.card_finset_len, Fintype.card_fin]
  calc (segmentMatchingEvent s i j u v).card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ fg, (E fg).card := Finset.card_biUnion_le
    _ ≤ ∑ _fg : IncreasingPositions a s × IncreasingPositions a s, 2 ^ (K * P - s) :=
        Finset.sum_le_sum fun fg _ => hE fg
    _ = (a.choose s) ^ 2 * 2 ^ (K * P - s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hIP, smul_eq_mul, sq]


theorem h49_frac {K P : ℕ} (a₀ : ℕ) (t : SegmentComparison K (P+1)) :
    ((comparisonBad a₀ t).card : ℝ) / Fintype.card (Fin K → Fin P → Bool) ≤ (9/10 : ℝ)^a₀ := by
  classical
  obtain ⟨k, l, a, i, j⟩ := t
  have hcardU : (Fintype.card (Fin K → Fin P → Bool) : ℝ) = 2 ^ (K * P) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm P K]; push_cast; ring
  rw [hcardU]
  unfold comparisonBad
  simp only
  split_ifs with h
  · obtain ⟨hkl, ha, hi, hj⟩ := h
    set s := a.val - a.val / 100 with hs
    have hinj : Function.Injective (window (P := P) a.val j.val hj) := by
      intro t1 t2 h; simp only [window, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    have hc := h49_card_event k l hkl (window a.val i.val hi) (window a.val j.val hj) hinj (s := s)
    have hK : 1 ≤ K := by have := k.isLt; omega
    have hsP : s ≤ K * P := by
      calc s ≤ a.val := by omega
        _ ≤ P := by omega
        _ ≤ K * P := Nat.le_mul_of_pos_left _ (by omega)
    have hnb := h49_nearly a.val s (by omega) (by omega)
    have hpos : (0:ℝ) < 2 ^ (K * P) := by positivity
    rw [div_le_iff₀ hpos]
    have hc' : ((segmentMatchingEvent s k l (window a.val i.val hi) (window a.val j.val hj)).card : ℝ)
        ≤ (a.val.choose s : ℝ) ^ 2 * 2 ^ (K * P - s) := by exact_mod_cast hc
    have h2 : (2:ℝ) ^ (K * P - s) = (1/2 : ℝ)^s * 2 ^ (K * P) := by
      rw [show K * P = (K * P - s) + s from (Nat.sub_add_cancel hsP).symm, pow_add]
      rw [Nat.add_sub_cancel, mul_comm ((1/2:ℝ)^s), mul_assoc, ← mul_pow]; norm_num
    have h3 : (9/10 : ℝ)^(a.val) ≤ (9/10 : ℝ)^a₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    calc _ ≤ (a.val.choose s : ℝ) ^ 2 * 2 ^ (K * P - s) := hc'
      _ = ((a.val.choose s : ℝ) ^ 2 * (1/2 : ℝ)^s) * 2 ^ (K * P) := by rw [h2]; ring
      _ ≤ (9/10 : ℝ)^a₀ * 2 ^ (K * P) := by gcongr; exact hnb.trans h3
  · simp; positivity

theorem h49_avoid {Ω I : Type*} [Fintype Ω] [Fintype I]
    (bad : I → Finset Ω) (h : (∑ i, (bad i).card) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i : I, ω ∉ bad i := by
  classical
  by_contra hc
  push_neg at hc
  have hsub : (Finset.univ : Finset Ω) ⊆ Finset.univ.biUnion bad := by
    intro ω _
    obtain ⟨i, hi⟩ := hc ω
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
  have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at this
  omega

theorem solution (K P a₀ : ℕ)
    (hprob : (K : ℝ)^2 * ((P+1 : ℕ) : ℝ)^3 * (9/10 : ℝ)^a₀ < 1) :
    ∃ c : Fin K → Fin P → Bool, SegmentSeparated c a₀ := by
  classical
  have hN : (0:ℝ) < Fintype.card (Fin K → Fin P → Bool) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ t : SegmentComparison K (P+1), (comparisonBad a₀ t).card) <
      Fintype.card (Fin K → Fin P → Bool) := by
    have h1 : ∀ t : SegmentComparison K (P+1), ((comparisonBad a₀ t).card : ℝ) ≤
        (9/10 : ℝ)^a₀ * Fintype.card (Fin K → Fin P → Bool) := by
      intro t
      have := h49_frac a₀ t
      rwa [div_le_iff₀ hN] at this
    have h2 : ((∑ t : SegmentComparison K (P+1), (comparisonBad a₀ t).card : ℕ) : ℝ) ≤
        (K:ℝ)^2 * ((P+1:ℕ):ℝ)^3 * (9/10 : ℝ)^a₀ * Fintype.card (Fin K → Fin P → Bool) := by
      push_cast
      calc _ ≤ ∑ _t : SegmentComparison K (P+1),
            (9/10 : ℝ)^a₀ * Fintype.card (Fin K → Fin P → Bool) := Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [SegmentComparison, Fintype.card_prod, Fintype.card_fin]
          push_cast; ring
    have h3 : (K:ℝ)^2 * ((P+1:ℕ):ℝ)^3 * (9/10 : ℝ)^a₀ * Fintype.card (Fin K → Fin P → Bool) <
        Fintype.card (Fin K → Fin P → Bool) := by
      have := mul_lt_mul_of_pos_right hprob hN; linarith
    exact_mod_cast h2.trans_lt h3
  obtain ⟨c, hc⟩ := h49_avoid (comparisonBad a₀) hsum
  refine ⟨c, ?_⟩
  intro k l hkl a i j ha hi hj s f g hm
  by_contra hcon
  have hsa : s ≤ a := by
    have := Fintype.card_le_of_injective f.1 f.2.injective
    simpa using this
  set s' := a - a / 100 with hs'
  have hs's : s' ≤ s := by omega
  let f' : IncreasingPositions a s' := ⟨fun t => f.1 (Fin.castLE hs's t),
    fun x y h => f.2 h⟩
  let g' : IncreasingPositions a s' := ⟨fun t => g.1 (Fin.castLE hs's t),
    fun x y h => g.2 h⟩
  apply hc ((k, l, ⟨a, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩) : SegmentComparison K (P+1))
  unfold comparisonBad
  simp only
  rw [dif_pos ⟨hkl, ha, hi, hj⟩]
  simp only [segmentMatchingEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨f', g', fun t => hm _⟩

