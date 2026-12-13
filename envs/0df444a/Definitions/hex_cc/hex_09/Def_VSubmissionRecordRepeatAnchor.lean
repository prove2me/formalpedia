-- Prove2me | Definitions.hex_cc.hex_09.Def_VSubmissionRecordRepeatAnchor
-- name    : VSubmissionRecordRepeatAnchor
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:41:05.315857+00:00
-- url     : https://prove2.me/theorems/cc096907-3bbd-5e85-be6f-aa6b886357ba
-- title:
--   Van der Waerden module Submission.Record.RepeatAnchor
-- statement:
--   Module `Submission.Record.RepeatAnchor` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_2e.hex_57.Def_VSubmissionRecordShortPeriodIncidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Anchored counting for literal words containing any repeated full label.

The argument adapts `short_words_through`: `anchored_word_family` is reused
with `M = k`, but the primitive return path is not needed.  For a repeated
pair at gap `p`, the first-coordinate displacement over the gap is at most
one uniform cell, and `xRep_ap_congr` supplies an integral numerator for the
step.  Reducing that numerator modulo `p` by `Int.emod` gives the rational
rotation used by the anchored family. -/
namespace OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence

noncomputable section

theorem repeat_words_through (mesh : AdaptiveMesh) (n D k : ℕ) (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label) :
    ∃ S : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      S.card ≤ (2 * k + 1) * (2 * k) ^ D * k * coordinateBudget mesh (2 * k) k ^ (2 * D) ∧
      ∀ {q lam : ℕ} {a d : CyclicGroup q D},
        0 < q →
        (let w := fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d);
          ¬ Function.Injective w → (∃ i, w i = β) → w ∈ S) := by
  classical
  let data := fun p : Fin (2 * k + 1) => (Fin D → Fin p.val) × Fin k
  choose family hcard hmem using
    (fun (p : Fin (2 * k + 1)) (w : data p) =>
      anchored_word_family mesh n (2 * k) D k p.val hn w.2 β w.1)
  let S := Finset.univ.biUnion fun p : Fin (2 * k + 1) =>
    Finset.univ.biUnion fun w : data p => family p w
  refine ⟨S, ?_, ?_⟩
  · have hunif (p : Fin (2 * k + 1)) :
        (Finset.univ.biUnion fun w : data p => family p w).card ≤
          (2 * k) ^ D * k * coordinateBudget mesh (2 * k) k ^ (2 * D) := by
      apply (Finset.card_biUnion_le_card_mul Finset.univ (family p) _
        (fun w _ => hcard p w)).trans
      simp only [Finset.card_univ, data, Fintype.card_prod, Fintype.card_pi_const,
        Fintype.card_fin]
      have hp : p.val ≤ 2 * k := by omega
      gcongr
    have hb := Finset.card_biUnion_le_card_mul Finset.univ
      (fun p => Finset.univ.biUnion (family p)) _ (fun p _ => hunif p)
    simpa only [S, Finset.card_univ, Fintype.card_fin, Nat.mul_assoc] using hb
  · intro q lam a d hq w hnot hβ
    -- Extract an ordered repeated pair `sIdx.val < tIdx.val`.
    obtain ⟨s0, t0, heq0, hne0⟩ :
        ∃ s t : Fin k,
          literalFullLabel mesh q D lam n hn (a + s.val • d) =
            literalFullLabel mesh q D lam n hn (a + t.val • d) ∧ s ≠ t := by
      by_contra hcon
      apply hnot
      intro x y hxy
      by_contra hne
      exact hcon ⟨x, y, hxy, hne⟩
    obtain ⟨sIdx, tIdx, hst, heq⟩ :
        ∃ s t : Fin k, s.val < t.val ∧
          literalFullLabel mesh q D lam n hn (a + s.val • d) =
            literalFullLabel mesh q D lam n hn (a + t.val • d) := by
      rcases lt_trichotomy s0.val t0.val with h | h | h
      · exact ⟨s0, t0, h, heq0⟩
      · exact absurd (Fin.ext h) hne0
      · exact ⟨t0, s0, h, heq0.symm⟩
    obtain ⟨anchor, hanchor⟩ := hβ
    -- The gap and its basic bounds.
    let pGap : ℕ := tIdx.val - sIdx.val
    have hp_pos : 0 < pGap := Nat.sub_pos_of_lt hst
    have hp_le : pGap ≤ 2 * k := by
      have ht := tIdx.isLt
      dsimp [pGap]
      omega
    have hst_eq : sIdx.val + pGap = tIdx.val := Nat.add_sub_cancel' hst.le
    -- First-coordinate displacement over the repeated gap is at most one cell.
    have hu_bound : ∀ i : Fin D,
        |xRep q D (a + (sIdx.val + pGap) • d) i - xRep q D (a + sIdx.val • d) i| ≤
          1 / (n : ℝ) := by
      intro i
      have hdist := literalFullLabel_same_first_distance mesh q D lam n hn heq i
      rw [← hst_eq] at hdist
      rwa [abs_sub_comm] at hdist
    -- Integral numerator for `pGap` steps, from `xRep_ap_congr` at the two ends.
    have hexN : ∀ i : Fin D, ∃ N : ℤ,
        (pGap : ℝ) * xRep q D d i =
          (xRep q D (a + (sIdx.val + pGap) • d) i -
            xRep q D (a + sIdx.val • d) i) + (N : ℝ) := by
      intro i
      obtain ⟨z3, hz3⟩ := xRep_ap_congr hq a d (sIdx.val + pGap) i
      obtain ⟨z2, hz2⟩ := xRep_ap_congr hq a d sIdx.val i
      refine ⟨z2 - z3, ?_⟩
      push_cast at hz3 hz2 ⊢
      linarith [hz3, hz2]
    choose N hN using hexN
    -- Reduce the numerator modulo the gap.
    let tvec : Fin D → ℤ := fun i => N i % (pGap : ℤ)
    let qvec : Fin D → ℤ := fun i => N i / (pGap : ℤ)
    have ht_nonneg : ∀ i, 0 ≤ tvec i :=
      fun i => Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
    have ht_lt : ∀ i, tvec i < (pGap : ℤ) :=
      fun i => Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
    have hN_decomp : ∀ i, (N i : ℝ) = (tvec i : ℝ) + (pGap : ℝ) * (qvec i : ℝ) := by
      intro i
      have hdecompZ : tvec i + (pGap : ℤ) * qvec i = N i :=
        Int.emod_add_mul_ediv (N i) (pGap : ℤ)
      have := congrArg (fun z : ℤ => (z : ℝ)) hdecompZ
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
      linarith [this]
    -- Representation of every position relative to the anchor, modulo integers.
    have hrep : ∀ (m : ℕ) (i : Fin D), ∃ z : ℤ,
        xRep q D (a + m • d) i - xRep q D (a + anchor.val • d) i -
          (((m : ℝ) - anchor.val) / (pGap : ℝ)) *
            ((tvec i : ℝ) +
              (xRep q D (a + (sIdx.val + pGap) • d) i -
                xRep q D (a + sIdx.val • d) i)) = z := by
      intro m i
      obtain ⟨zm, hzm⟩ := xRep_ap_congr hq a d m i
      obtain ⟨za, hza⟩ := xRep_ap_congr hq a d anchor.val i
      refine ⟨zm - za + ((m : ℤ) - (anchor.val : ℤ)) * qvec i, ?_⟩
      have hpR : (pGap : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hTU : (tvec i : ℝ) +
            (xRep q D (a + (sIdx.val + pGap) • d) i -
              xRep q D (a + sIdx.val • d) i) =
          (pGap : ℝ) * (xRep q D d i - (qvec i : ℝ)) := by
        linarith [hN i, hN_decomp i]
      have hkey : (((m : ℝ) - anchor.val) / (pGap : ℝ)) *
            ((tvec i : ℝ) +
              (xRep q D (a + (sIdx.val + pGap) • d) i -
                xRep q D (a + sIdx.val • d) i)) =
          (((m : ℝ) - anchor.val) * xRep q D d i -
            (((m : ℝ) - anchor.val) * (qvec i : ℝ))) := by
        rw [hTU]
        field_simp
      rw [hkey]
      push_cast
      linarith [hzm, hza]
    -- Adapted `first_coordinate_mem`: the scalar parameter for each coordinate.
    have hfirst_i : ∀ i : Fin D, ∃ P ∈ scalarDomain
        (UniformMesh.left n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)))
        (UniformMesh.right n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)))
        (((2 * k : ℕ) : ℝ) / n),
        ∀ v : Fin k, UniformMesh.label n hn (xRep q D (a + v.val • d) i) =
          UniformMesh.label n hn (scalarValue
            (fun z : Fin k => ((z.val : ℝ) - anchor.val) / k)
            (fun z : Fin k => ((z.val : ℝ) - anchor.val) / pGap * (tvec i : ℝ)) P v) := by
      intro i
      let U : ℝ := xRep q D (a + (sIdx.val + pGap) • d) i -
        xRep q D (a + sIdx.val • d) i
      let P : Fin 2 → ℝ := ![xRep q D (a + anchor.val • d) i, (k : ℝ) * U / pGap]
      have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt anchor.isLt)
      have hp : (0 : ℝ) < pGap := by exact_mod_cast hp_pos
      have hp1 : (1 : ℝ) ≤ pGap := by exact_mod_cast hp_pos
      have hrate : |U| * (k : ℝ) ≤ 2 * (k : ℝ) * (1 / (n : ℝ)) := by
        have hU := hu_bound i
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        calc
          |U| * (k : ℝ) = (k : ℝ) * |U| := mul_comm _ _
          _ ≤ (k : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hU hk0
          _ ≤ (2 * (k : ℝ)) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [hk0]) hn0
          _ = 2 * (k : ℝ) * (1 / (n : ℝ)) := by ring
      have hm := UniformMesh.label_mem n hn (xRep q D (a + anchor.val • d) i)
      have hm' : UniformMesh.left n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)) ≤
            xRep q D (a + anchor.val • d) i ∧
          xRep q D (a + anchor.val • d) i <
            UniformMesh.right n (UniformMesh.label n hn (xRep q D (a + anchor.val • d) i)) := by
        simpa only [UniformMesh.left, UniformMesh.right,
          Int.fract_eq_self.mpr (xRep_mem q D _ i)] using hm
      refine ⟨P, ⟨hm'.1, hm'.2.le, ?_⟩, ?_⟩
      · change |(k : ℝ) * U / pGap| ≤ (((2 * k : ℕ) : ℝ) / n)
        have hwidth : |(k : ℝ) * U / pGap| ≤ (2 * (k : ℝ)) / n := by
          rw [abs_div, abs_of_pos hp, abs_mul, abs_of_pos hk]
          calc
            ((k : ℝ) * |U|) / pGap ≤ (k : ℝ) * |U| := div_le_self (by positivity) hp1
            _ ≤ (2 * (k : ℝ)) / n := by
              have hnn : (0 : ℝ) < n := by exact_mod_cast hn
              rw [le_div_iff₀ hnn]
              calc
                (k : ℝ) * |U| * (n : ℝ) = |U| * (k : ℝ) * (n : ℝ) := by ring
                _ ≤ (2 * (k : ℝ) * (1 / (n : ℝ))) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hrate hnn.le
                _ = 2 * (k : ℝ) := by field_simp
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hwidth
      · intro v
        obtain ⟨zv, hzv⟩ := hrep v.val i
        apply UniformMesh.label_eq_of_integer_difference n hn
        refine ⟨zv, ?_⟩
        have hval : scalarValue (fun z : Fin k => ((z.val : ℝ) - anchor.val) / k)
              (fun z : Fin k => ((z.val : ℝ) - anchor.val) / pGap * (tvec i : ℝ)) P v =
            xRep q D (a + anchor.val • d) i +
              (((v.val : ℝ) - anchor.val) / (pGap : ℝ)) * ((tvec i : ℝ) + U) := by
          dsimp [scalarValue, P, U]
          field_simp [ne_of_gt hp, ne_of_gt hk]
          ring
        rw [hval]
        dsimp [U] at hzv ⊢
        linarith [hzv]
    choose x hxD hxW using hfirst_i
    let P : Fin (2 * k + 1) := ⟨pGap, by omega⟩
    let T : Fin D → Fin P.val := fun i => ⟨(tvec i).toNat, by
      have hltZ : (((tvec i).toNat : ℕ) : ℤ) < (pGap : ℤ) := by
        rw [Int.toNat_of_nonneg (ht_nonneg i)]; exact ht_lt i
      have hlt : (tvec i).toNat < pGap := by exact_mod_cast hltZ
      simpa [P] using hlt⟩
    have htR (i : Fin D) : ((T i).val : ℝ) = (tvec i : ℝ) := by
      have h := Int.toNat_of_nonneg (ht_nonneg i)
      change ((tvec i).toNat : ℝ) = (tvec i : ℝ)
      exact_mod_cast h
    have hxD' (i : Fin D) : x i ∈ scalarDomain (UniformMesh.left n (β.1 i))
        (UniformMesh.right n (β.1 i)) (((2 * k : ℕ) : ℝ) / n) := by
      have hb := congrFun (congrArg Prod.fst hanchor) i
      change UniformMesh.label n hn (xRep q D (a + anchor.val • d) i) = β.1 i at hb
      simpa only [hb] using hxD i
    let A := fun i => yRep q D lam a i + 1 / 2
    let B := fun i => yRep q D lam d i
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨(T, anchor), Finset.mem_univ _, ?_⟩⟩
    have hm := hmem P (T, anchor) x A B hxD'
    convert hm using 1
    funext v
    apply Prod.ext
    · funext i
      change UniformMesh.label n hn (xRep q D (a + v.val • d) i) = _
      simpa only [P, htR] using hxW i v
    · funext i
      change mesh.meshLabel (yRep q D lam (a + v.val • d) i) =
        (adaptivePartition mesh).label (A i + (v.val : ℝ) * B i)
      rw [← adaptivePartition_label]
      obtain ⟨z, hz⟩ := yRep_ap_congr hq lam a d v.val i
      apply (adaptivePartition mesh).label_eq_of_sub_int z
      dsimp [A, B]
      linarith

end
end OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence


