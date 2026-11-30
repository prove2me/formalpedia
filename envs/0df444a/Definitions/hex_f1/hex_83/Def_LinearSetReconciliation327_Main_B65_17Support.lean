-- Prove2me | Definitions.hex_f1.hex_83.Def_LinearSetReconciliation327_Main_B65_17Support
-- name    : LinearSetReconciliation327_Main_B65_17Support
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T10:48:29.783984+00:00
-- url     : https://prove2.me/theorems/f1835b8a-57f0-583c-a075-3cab3053e5e7
-- title:
--   Theorem 6.5 supporting machine proof B65_17Support
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_94.hex_1a.Def_LinearSetReconciliation327_Main_B65_09
set_option autoImplicit false

section S_HintNativeSharedTable20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main
noncomputable section

private theorem hintJoin_packMem_zero_ge_words (W M : ℕ) (hW : 0 < W) (y : Fin M → ZMod 2) (a : ℕ)
    (ha : wordsOf W M ≤ a) : packMem W y a = 0 := by
  unfold packMem
  apply Finset.sum_eq_zero
  intro p _
  apply if_neg
  rintro ⟨he, _⟩
  have hp : p.val / W < wordsOf W M :=
    (Nat.div_lt_iff_lt_mul hW).mpr (p.isLt.trans_le (up_words_cover W M hW))
  omega

private theorem hintJoin_upVirtualMem_zero_pack (W M : ℕ) (hW : 0 < W) (hWords : wordsOf W M ≤ 2 ^ W)
    (y : Fin M → ZMod 2) : upVirtualMem W 0 (packMem W y) = packMem W y := by
  funext a
  by_cases ha : a < 2 ^ W
  · simp only [upVirtualMem, if_pos ha, upCyclicAddr, Nat.zero_add,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (packMem_lt W hW y a)]
  · rw [upVirtualMem, if_neg ha, hintJoin_packMem_zero_ge_words W M hW y a (by omega)]

private theorem hintJoin_upSavedAt_program : At progUpSaved 0 (upSavedSup.compile 0) := by
  intro a ha
  simp only [progUpSaved, Nat.zero_add]
  exact List.getElem?_append_left ha

private theorem hintJoin_upSavedSup_halted (out : RAMState) (hpc : out.pc = 156) : Halted progUpSaved out := by
  have hLen : (upSavedSup.compile 0).length = 156 := by rw [Stmt.length_compile, upSavedSup_len]
  unfold Halted
  simp only [progUpSaved, hpc]
  rw [← hLen]
  simp

private theorem hintJoin_upSaved_toggles_of_fold (E : RAMEnv) (items : List UpIt) {N M : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)) (B : ℝ)
    (h16 : 16 < 2 ^ E.W) (hWpos : 0 < E.W) (hWords : wordsOf E.W M ≤ 2 ^ E.W)
    (hLayout : UpSavedLayout E 0 items) (hCount : E.det 0 % 2 ^ E.W = items.length)
    (hBudget : ((147 * items.length + 10 : ℕ) : ℝ) ≤ B)
    (hEffect : ∀ (y : Fin M → ZMod 2) (i : Fin N) (a : ℕ), a < wordsOf E.W M →
      (upFold E i.val (⟨packMem E.W y, 0, 1⟩ : UpAbs) items).mem a =
        packMem E.W (y + H (Pi.single i 1)) a) :
    TogglesWithin progUpSaved E H B := by
  intro y i
  let s := initState (packMem E.W y) i.val 0 0
  let ab : UpAbs := ⟨packMem E.W y, 0, 1⟩
  have hMem : upVirtualMem E.W 0 s.mem = ab.mem := hintJoin_upVirtualMem_zero_pack E.W M hWpos hWords y
  have hRaw : UpBasedRawPayload 0 (wordsOf E.W M) ab s := by
    intro q hq
    simp only [s, ab, initState, Nat.zero_add]
  have hExec := upSavedSup_payload_sem progUpSaved E 0 0 0 i.val (wordsOf E.W M) items s ab
    hintJoin_upSavedAt_program rfl hLayout hMem rfl rfl hRaw (Nat.two_pow_pos E.W)
    (by simpa only [Nat.zero_add] using hWords) h16
    (by simp [s, initState]) (by simp [s, initState]) (by simp [s, initState])
    (by simpa only [Nat.zero_mod] using hCount)
  obtain ⟨_, k, out, hRun, hPc, hCost, hView, hRawOut, hR0, hR14, hR15⟩ := hExec
  refine ⟨out, ⟨k, ?_, hRun, hintJoin_upSavedSup_halted out (by simpa only [Nat.zero_add] using hPc)⟩, ?_⟩
  · have hk : (k : ℝ) ≤ ((147 * items.length + 10 : ℕ) : ℝ) := by exact_mod_cast hCost
    exact hk.trans hBudget
  · intro a ha
    rw [upFold_shift_zero] at hRawOut
    simpa only [Nat.zero_add] using (hRawOut a ha).trans (hEffect y i a ha)

private theorem hintJoin_upSaved_cost_of_old (L nc d bell bc : ℕ) (B : ℝ)
    (hL : L ≤ nc * (d + 2 * bell + bc))
    (hOld : ((125 * (nc * (d + bell + bc)) + 12 : ℕ) : ℝ) ≤ B) :
    ((147 * L + 10 : ℕ) : ℝ) ≤ 3 * B := by
  have hNat : 147 * (nc * (d + 2 * bell + bc)) + 10 ≤
      3 * (125 * (nc * (d + bell + bc)) + 12) := by
    ring_nf
    omega
  have hLe : 147 * L + 10 ≤ 3 * (125 * (nc * (d + bell + bc)) + 12) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 147 hL) 10).trans hNat
  have hReal : ((147 * L + 10 : ℕ) : ℝ) ≤ 3 * ((125 * (nc * (d + bell + bc)) + 12 : ℕ) : ℝ) := by
    exact_mod_cast hLe
  exact hReal.trans (mul_le_mul_of_nonneg_left hOld (by norm_num))

private theorem hintJoin_upSavedFold_packMem_of_local (CR : CRFamily) (P : HintParams) (T : Node)
    (hT : IsSchemeTree P T) (r : (hintSpec T).Seed) (E : RAMEnv) (Bc colBase sav : ℕ)
    (hW : 1 < 2 ^ E.W) (hWpos : 0 < E.W) (hN : 0 < T.N) (hNM : T.N ≤ 2 ^ E.W)
    (hLocal : ∀ i : Fin T.N, UpLocalTree CR E i.val Bc colBase T (hintKappa P T hT r) 0 0 0)
    (hRoom : UpSaveRoom (wordsOf E.W (synLen CR T)) sav T) :
    ∀ (y : Fin (synLen CR T) → ZMod 2) (i : Fin T.N) (a : ℕ),
      a < wordsOf E.W (synLen CR T) →
      (upFold E i.val (⟨packMem E.W y, 0, 1⟩ : UpAbs)
        (upSched CR Bc colBase T 0 0 0 sav [])).mem a =
      packMem E.W (y + hintH_trees CR P T hT r (Pi.single i 1)) a := by
  intro y i a ha
  rw [packMem_add_H_single CR P T hT r E.W hWpos y i a]
  exact upFold_root_of_local CR E Bc colBase (wordsOf E.W (synLen CR T)) sav T
    (hintKappa P T hT r) i.val hW hN hNM (hLocal i)
    (up_words_cover E.W (synLen CR T) hWpos) hRoom i.isLt (packMem E.W y)
    (fun a => packMem_lt E.W hWpos y a) a ha

theorem upSavedRoot_toggles_assembled (CR : CRFamily) (P : HintParams) (W Bc U Bell : ℕ)
    (T : Node) (hT : IsSchemeTree P T) (B : ℝ) (header : ℕ) (blocks : List HintDetBlock)
    (hPlacement : upRootBase Bc T + upTabLen Bc T ≤ header)
    (hW : 8 ≤ W) (hFits : (hintSpec T).Fits W)
    (hWords : wordsOf W (synLen CR T) ≤ 2 ^ W)
    (hStatic : UpTreeStatic CR Bc U T) (hU : U ≤ 2 ^ W) (hN : 0 < T.N)
    (hBc : Bc ≤ 4 * (2 ^ W) ^ 3) (hBell : 1 ≤ Bell) (hEll : UpEllOK Bell T)
    (hOld : ((125 * (T.nodeCount * (T.depth + Bell + Bc)) + 12 : ℕ) : ℝ) ≤ B)
    (r : (hintSpec T).Seed) :
    TogglesWithin progUpSaved
      ((hintSpec T).env (upWideWord W)
        (hintAssembledDet (upRootDet CR W Bc T) header blocks) r)
      (hintH_trees CR P T hT r) (3 * B) := by
  have hLayout := upRoot_layout_fits CR P W Bc U T hT hW hFits hWords hStatic hU hN hBc
  let V := upWideWord W
  let items := upRootItems CR W Bc T
  let colBase := upRootBase Bc T
  let merged := hintAssembledDet (upRootDet CR W Bc T) header blocks
  let E := (hintSpec T).env V merged r
  have hVpos : 0 < V := by unfold V upWideWord; omega
  have hCol : colBase = 8 + 16 * items.length := by
    change 8 + 16 * upRootCount Bc T = 8 + 16 * items.length
    rw [hLayout.length_eq]
  let F := (hintSpec T).env V (upRootDet CR W Bc T) r
  have hAgree (a : ℕ) (ha : a < header) (h3 : a ≠ 3) : E.det a = F.det a :=
    hintAssembledDet_up (upRootDet CR W Bc T) header blocks a ha h3
  have hHeaderLo : 4 < header := hLayout.colBase.trans_le ((Nat.le_add_right _ _).trans hPlacement)
  have hLocal : ∀ i : Fin T.N, UpLocalTree CR E i.val Bc colBase T
      (hintKappa P T hT r) 0 0 0 := by
    intro i
    apply UpLocalTree.of_table_extension CR E F i.val Bc colBase hLayout.word rfl rfl rfl
      (hAgree 0 (by omega) (by decide)) (hAgree 1 (by omega) (by decide))
      T (hintKappa P T hT r) 0 0 0
    · change colBase + 0 + upTabLen Bc T < 2 ^ V
      rw [Nat.add_zero]
      exact hLayout.table_end
    · intro a ha hb
      have hLow : 4 < colBase := hLayout.colBase
      have hHigh : colBase + upTabLen Bc T ≤ header := hPlacement
      exact hAgree a (by omega) (by omega)
    · exact upRoot_localTree CR P W Bc U T hT r i.val hW hFits hU hStatic hLayout
  have hEffect := hintJoin_upSavedFold_packMem_of_local CR P T hT r E Bc colBase (upRootSlot CR W T)
    hLayout.word hVpos hN hLayout.universe_fits hLocal hLayout.room
  have hL : items.length ≤ T.nodeCount * (T.depth + 2 * Bell + Bc) :=
    upSched_count_le CR Bc Bell colBase hBell T hEll 0 0 0 (upRootSlot CR W T)
  have hBudget := hintJoin_upSaved_cost_of_old items.length T.nodeCount T.depth Bell Bc B hL hOld
  have hFields : ∀ j (hj : j < items.length), ∀ t, t < 16 →
      E.det (8 + 16 * j + t) % 2 ^ E.W = (items[j]).fld t := by
    intro j hj t ht
    have hField : 8 + 16 * j + t < header := by
      have hh : colBase ≤ header := (Nat.le_add_right _ _).trans hPlacement
      omega
    change E.det (8 + 16 * j + t) % 2 ^ V = _
    rw [hAgree _ hField (by omega)]
    exact hLayout.fields j hj t ht
  have hCount : E.det 0 % 2 ^ E.W = items.length := by
    change E.det 0 % 2 ^ V = _
    rw [hAgree 0 (by omega) (by decide)]
    exact hLayout.count_read
  have hHeaderWidth : upvWw E = E.W := by
    change merged (1 % 2 ^ V) % 2 ^ V = V
    rw [Nat.mod_eq_of_lt hLayout.word]
    change E.det 1 % 2 ^ V = _
    rw [hAgree 1 (by omega) (by decide)]
    change upRootDet CR W Bc T 1 % 2 ^ V = V
    simp only [upRootDet, upDet_one]
    change V % 2 ^ V = V
    exact Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := V))
  have hSavedLayout : UpSavedLayout E 0 items := by
    refine ⟨hLayout.address, ?_, ?_, ?_, ?_⟩
    · intro j hj t ht
      change E.det ((0 + (8 + 16 * j + t)) % 2 ^ E.W) % 2 ^ E.W = (items[j]).fld t
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by have hh : 8 + 16 * items.length < 2 ^ E.W := hLayout.address; omega : 8 + 16 * j + t < 2 ^ E.W)]
      exact hFields j hj t ht
    · rw [upvWw_shift_zero]
      exact hHeaderWidth
    · exact upSched_kind CR Bc colBase T 0 0 0 (upRootSlot CR W T) [] (by simp)
    · intro it hi _
      exact hLayout.saves it hi
  have h16 : 16 < 2 ^ E.W := by
    have hFive : 5 ≤ V := by unfold V upWideWord; omega
    have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hFive
    norm_num only [Nat.reducePow] at hPow
    exact lt_of_lt_of_le (by decide : 16 < 2 ^ 5) hPow
  have hWordsV : wordsOf V (synLen CR T) ≤ 2 ^ V :=
    (wordsOf_antitone_word (by omega : 0 < W) (upWideWord_ge W)).trans
      (hWords.trans (Nat.pow_le_pow_right (by decide) (upWideWord_ge W)))
  apply hintJoin_upSaved_toggles_of_fold E items (hintH_trees CR P T hT r) (3 * B)
    h16 hVpos hWordsV hSavedLayout hCount hBudget
  exact hEffect


end
end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.upRoot_layout_fits
#print axioms LinearSetReconciliation327.Main.upRoot_localTree
#print axioms LinearSetReconciliation327.Main.UpLocalTree.of_table_extension
#print axioms LinearSetReconciliation327.Main.crFamily_rows
#print axioms LinearSetReconciliation327.Main.crFamily_columns
#print axioms LinearSetReconciliation327.Main.crFamily_range
#print axioms LinearSetReconciliation327.Main.hintH_trees
#print axioms LinearSetReconciliation327.Main.hintW
#print axioms LinearSetReconciliation327.Main.upSavedRoot_toggles_assembled
end S_HintNativeSharedTable20261120
section S_HintSavedTogglesGrown20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintSavedToggles_grown (S : CRSourceBundle) (H : HintParams) {T : Node}
    (hT : IsSchemeTree H T) (base growth Bc U Bell : ℕ) (B : ℝ) (previous : ℕ → ℕ)
    (hGrowth : 1 ≤ growth) (hW : 8 ≤ base) (hFit : (hintSpec T).Fits base)
    (hWords : wordsOf base (synLen (crFamily S) T) ≤ 2 ^ base)
    (hStatic : UpTreeStatic (crFamily S) Bc U T) (hU : U ≤ 2 ^ base) (hN : 0 < T.N)
    (hBc : Bc ≤ 4 * (2 ^ base) ^ 3) (hBell : 1 ≤ Bell) (hEll : UpEllOK Bell T)
    (hCost : ((125 * (T.nodeCount * (T.depth + Bell + Bc)) + 12 : ℕ) : ℝ) ≤ B)
    (r : (hintSpec T).Seed) :
    let word := growth * base
    let wide := upWideWord word
    let header := decAfterBase (upRootBase Bc T) (upTabLen Bc T)
    let D := hintDecoderTables S H hT wide Bc header
    TogglesWithin progUpSaved
      ((hintSpec T).env wide (D.det S H (upRootDet (crFamily S) word Bc T) previous header T.N) r)
      (hintH_trees (crFamily S) H T hT r) (3 * B) := by
  let word := growth * base
  let wide := upWideWord word
  let header := decAfterBase (upRootBase Bc T) (upTabLen Bc T)
  let D := hintDecoderTables S H hT wide Bc header
  have hLe : base ≤ word := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right base hGrowth
  have hPow : 2 ^ base ≤ 2 ^ word := Nat.pow_le_pow_right (by decide) hLe
  have hPlacement : upRootBase Bc T + upTabLen Bc T ≤ header := Nat.le_add_right _ _
  have hBw : Bc ≤ 4 * (2 ^ word) ^ 3 := hBc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPow 3))
  have hWords' : wordsOf word (synLen (crFamily S) T) ≤ 2 ^ word :=
    (wordsOf_antitone_word (by omega) hLe).trans (hWords.trans hPow)
  exact upSavedRoot_toggles_assembled (crFamily S) H word Bc U Bell T hT B header
    (D.blocks S H previous header T.N) hPlacement (hW.trans hLe) (fits_mono_word _ hLe hFit)
    hWords' hStatic (hU.trans hPow) hN hBw hBell hEll hCost r

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintSavedToggles_grown
end S_HintSavedTogglesGrown20261120


