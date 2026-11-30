-- Prove2me | Definitions.hex_64.hex_66.Def_LinearSetReconciliation327_Main_B65_22Support
-- name    : LinearSetReconciliation327_Main_B65_22Support
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T10:49:34.594363+00:00
-- url     : https://prove2.me/theorems/6466e250-a46b-5748-96cf-88556f310a7f
-- title:
--   Theorem 6.5 supporting machine proof B65_22Support
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_46.hex_b8.Def_LinearSetReconciliation327_Main_B65_12
set_option autoImplicit false

section S_ChildCoins6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main
namespace Top65

/-- Only the indices belonging to the child need to carry HintSketch coins.
The composite seed is free to assign a different coefficient alphabet to its top row. -/
def ChildCoins (H : HintParams) (E : RAMEnv) :
    (T : Node) → IsSchemeTree H T → T.Seed → ℕ → Prop
  | _, .store _, _, _ => True
  | _, .cr _ _, _, _ => True
  | _, .direct N X Y _, lr, k =>
      PermAl E k N lr.1 ∧ CoefAl H E k N X Y lr.2 ∧
        H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W
  | _, .recursive N X Y _ _ _ child hc, r, k =>
      PermAl E k N r.1.1 ∧ CoefAl H E k N X Y r.1.2 ∧
        H.rows X Y * H.ell N X Y * H.Nmax N X Y ≤ 2 ^ E.W ∧
        ∀ s : Fin (H.scheme N X Y).ℓ,
          ChildCoins H E (child s) (hc s) (r.2 s)
            (k + 1 + ((List.ofFn fun j : Fin (H.scheme N X Y).ℓ =>
              (schemeNodes (child j)).length).take s.val).sum)

/-- The 5.1 local table proof works in a composite public environment
once the child coin indices point to the right entries. -/
theorem upLocalTree_of_childCoins (CR : CRFamily) (H : HintParams)
    (spec : TableSpec) (W cnt Bc colBase U : ℕ) (items : List UpIt)
    (tab : ℕ → ℕ) (rPublic : spec.Seed) (i : ℕ)
    (hW : 1 < 2 ^ W) (hWpos : 0 < W) (hFits : spec.Fits W)
    (hCol : 4 < colBase) (hU : U ≤ 2 ^ W)
    (T : Node) (hT : IsSchemeTree H T) :
    let E := spec.env W (upDet cnt W colBase items tab) rPublic
    ∀ (r : T.Seed) k base toff, ChildCoins H E T hT r k → UpTreeStatic CR Bc U T →
      UpTabFullTree CR Bc tab T toff →
      colBase + toff + upTabLen Bc T < 2 ^ W → base + synLen CR T < 2 ^ W →
      UpLocalTree CR E i Bc colBase T r k base toff := by
  dsimp only
  induction hT with
  | store N =>
      intro r k base toff _ hStatic hFull hEnd hBits
      by_cases hN : 0 < N
      · have hr : r = () := Subsingleton.elim (α := Unit) r ()
        subst r
        exact upLocal_store_of_table CR spec W cnt Bc colBase items tab rPublic
          i N k base toff () hW hWpos hN hBits
      · intro c f hcN
        change c < N at hcN
        omega
  | cr N t =>
      intro r k base toff _ hStatic hFull hEnd hBits
      have hr : r = () := Subsingleton.elim (α := Unit) r ()
      subst r
      exact upLocal_cr_of_table CR spec W cnt Bc colBase items tab rPublic i N t k
        base toff () hW hWpos hFits (hStatic.1.trans hU) hCol hEnd hBits hFull
        (fun c hc => (hStatic.2 c hc).1) (fun c hc => (hStatic.2 c hc).2)
  | direct N X Y t =>
      intro r k base toff hCoins hStatic hFull hEnd hBits
      rcases hCoins with ⟨hPerm, hCoeff, hShape⟩
      exact upLocal_direct_of_table CR H spec W cnt Bc colBase items tab rPublic
        i N X Y t k base toff r hW hWpos hFits hStatic.2.1 hCol hPerm hCoeff hShape hEnd
        (by simpa only [synLen, HintParams.scheme, Nat.add_assoc] using hBits) hFull
        (fun c hc => (hStatic.2.2 c hc).1) (fun c hc => (hStatic.2.2 c hc).2)
  | recursive N X Y t Xs Ys child hchild ih =>
      intro r k base toff hCoins hStatic hFull hEnd hBits
      rcases hCoins with ⟨hPerm, hCoeff, hShape, hKids⟩
      have hOwnLen : N * (Bc + 1) ≤ upTabLen Bc
          (.recursive (H.scheme N X Y) t Xs Ys child) := by
        simpa only [upOwn, HintParams.scheme] using
          (upOwn_le_tabLen Bc (.recursive (H.scheme N X Y) t Xs Ys child))
      have hOwnEnd : colBase + toff + N * (Bc + 1) < 2 ^ W := by omega
      refine ⟨?_, fun s => (hStatic.2.2.2 s).1, ?_, ?_⟩
      · exact upLocal_recursive_of_table CR spec W cnt Bc colBase items tab rPublic
          i k base toff (H.scheme N X Y) t Xs Ys child r
          hW hWpos hFits (hStatic.1.trans hU) hCol hOwnEnd
          (by simpa only [synLen, HintParams.scheme, Nat.add_assoc] using hBits) hFull.1
          (fun c hc => (hStatic.2.2.1 c hc).1) (fun c hc => (hStatic.2.2.1 c hc).2)
      · intro c f hcN hc hf hf01 s
        exact upEdgeData_of_shape H _ i k N X Y c f r.1 s hW hcN
          hStatic.2.1 (hStatic.1.trans hU) hPerm hCoeff hShape
      · intro s
        apply ih s (r.2 s) _ _ _ (hKids s) (hStatic.2.2.2 s).2 (hFull.2 s)
        · have hTop : upKidOff Bc (H.scheme N X Y) child toff s.val + upTabLen Bc (child s) ≤
              toff + upTabLen Bc (.recursive (H.scheme N X Y) t Xs Ys child) :=
            upKidOff_le_top Bc (H.scheme N X Y) child toff s.val s.isLt
          change colBase + upKidOff Bc (H.scheme N X Y) child toff s.val + upTabLen Bc (child s) < 2 ^ W
          omega
        · have hSum := take_sum_add_getElem_le
            (List.ofFn fun j : Fin (H.scheme N X Y).ℓ => synLen CR (child j)) s.val
            (synLen CR (child s)) (getElem?_ofFn' _ s)
          rw [List.sum_ofFn] at hSum
          have hB : base + (∑ s, synLen CR (child s)) + CR.rows N t < 2 ^ W := by
            simpa only [synLen, HintParams.scheme, Nat.add_assoc] using hBits
          omega

/-- Embed the old tree's seed into the composite table. Agreement is needed
only at the permutation and coefficient indices in the selected subtree. -/
theorem childCoins_of_public_agreement (H : HintParams) (R T : Node) (hT : IsSchemeTree H T)
    (r : (hintSpec R).Seed) (W : ℕ) (E : RAMEnv) (hW : E.W = W)
    (hFits : (hintSpec R).Fits W) :
    ∀ k, BlockOf R k (schemeNodes T) →
      (∀ j, k ≤ j → j < k + (schemeNodes T).length →
        E.perm j = ((hintSpec R).env W E.det r).perm j ∧
        E.coeff j = ((hintSpec R).env W E.det r).coeff j) →
      ChildCoins H E T hT (hintKappaAux H R r T hT k) k := by
  induction hT with
  | store N => intro _ _ _; trivial
  | cr N t => intro _ _ _; trivial
  | direct N X Y t =>
      intro k hBlock hAgree
      have hHead := BlockOf_head hBlock
      have hSizes := hintSpec_sizes_of_head R _ k W hHead hFits
      have hAlign := upAlignment_of_head H R _ r W E.det k N X Y hHead rfl
      obtain ⟨hPerm, hCoef⟩ := hAgree k le_rfl (by change k < k + 1; omega)
      change PermAl E k N (permNode R r k N) ∧ CoefAl H E k N X Y (coinsNode H R r N X Y k) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · unfold PermAl at *
        exact fun a ha => (congrFun hPerm a).trans (hAlign.1 a ha)
      · unfold CoefAl at *
        intro j s v
        rw [hCoef]
        exact hAlign.2 j s v
      · rw [hW]
        exact hSizes.2
  | recursive N X Y t Xs Ys child hchild ih =>
      intro k hBlock hAgree
      have hHead := BlockOf_head hBlock
      have hSizes := hintSpec_sizes_of_head R _ k W hHead hFits
      have hAlign := upAlignment_of_head H R _ r W E.det k N X Y hHead rfl
      have hShape : 0 < (schemeNodes (.recursive (H.scheme N X Y) t Xs Ys child)).length := by
        rw [schemeNodes_recursive]
        simp
      obtain ⟨hPerm, hCoef⟩ := hAgree k le_rfl (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold PermAl at *
        exact fun a ha => (congrFun hPerm a).trans (hAlign.1 a ha)
      · unfold CoefAl at *
        intro j s v
        rw [hCoef]
        exact hAlign.2 j s v
      · rw [hW]
        exact hSizes.2
      · intro s
        apply ih s _ (BlockOf_child hBlock s)
        intro j hj₁ hj₂
        apply hAgree j (by omega)
        have hLen := take_sum_add_getElem_le
          (List.ofFn fun a : Fin (H.scheme N X Y).ℓ => (schemeNodes (child a)).length)
          s.val (schemeNodes (child s)).length
          (getElem?_ofFn' _ s)
        rw [schemeNodes_recursive, List.length_append, List.length_singleton, flatten_length_eq_sum]
        omega

/-- A placed child remains callable when the enclosing program supplies its own
public table. The schedule's deterministic records are unchanged. -/
theorem childTable_shared (S : CRSourceBundle) (H : HintParams) (R T : Node)
    (hT : IsSchemeTree H T) (r : (hintSpec R).Seed) (spec : TableSpec) (sr : spec.Seed)
    (W : ℕ) (det : ℕ → ℕ) (Bc control detBase seed sav : ℕ)
    (hW : 0 < W) (hWord : 16 < 2 ^ W)
    (hOldFit : (hintSpec R).Fits W) (hFit : spec.Fits W)
    (hDims : UpDimsBound (2 ^ W - 1) T) (hStatic : UpTreeStatic (crFamily S) Bc T.N T)
    (hBlock : BlockOf R seed (schemeNodes T))
    (hSeed : seed + (schemeNodes T).length < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hSav : sav + 1 < 2 ^ W) (hBits : synLen (crFamily S) T < 2 ^ W)
    (hSpace : detBase + hintSubtreeColBase Bc T + upTabLen Bc T < 2 ^ W) :
    let E := spec.env W det sr
    let colBase := hintSubtreeColBase Bc T
    let items := hintChildUpdateSchedule (crFamily S) Bc colBase T seed sav
    (∀ j, seed ≤ j → j < seed + (schemeNodes T).length →
        E.perm j = ((hintSpec R).env W det r).perm j ∧
        E.coeff j = ((hintSpec R).env W det r).coeff j) →
    (hintSubtreeBlock (crFamily S) W control Bc T seed sav).At E detBase →
    UpSavedLayout E detBase items ∧
      E.det (detBase % 2 ^ W) % 2 ^ W = items.length ∧ E.det (detBase + 3) = control ∧
      ∀ i < T.N, UpLocalTree (crFamily S) (upShiftDetEnv E detBase) i Bc colBase T
        (hintKappaAux H R r T hT seed) seed 0 0 := by
  let CR := crFamily S
  let E := spec.env W det sr
  let colBase := hintSubtreeColBase Bc T
  let items := hintChildUpdateSchedule CR Bc colBase T seed sav
  let columns := upTabFun CR Bc T 0
  let F := spec.env W (upDet items.length W colBase items columns) sr
  dsimp only
  intro hAgree hAt
  obtain ⟨hLayout, hCount, hReturn, _⟩ :=
    hintChildTable_ready S H R T hT r W det Bc control detBase seed sav
      hW hWord hOldFit hDims hStatic hBlock hSeed hBc hSav hBits hSpace hAt
  refine ⟨⟨hLayout.end_addr, hLayout.fields, hLayout.width, hLayout.kind, hLayout.slots⟩,
    hCount, hReturn, ?_⟩
  intro i hi
  have hCoins := childCoins_of_public_agreement H R T hT r W F rfl hOldFit seed hBlock hAgree
  have hCol : 4 < colBase := by unfold colBase hintSubtreeColBase; omega
  have hEnd : colBase + upTabLen Bc T < 2 ^ W := by
    change detBase + colBase + upTabLen Bc T < 2 ^ W at hSpace
    omega
  have hPay : T.N ≤ 2 ^ W := hDims.universe.trans (Nat.sub_le _ _)
  have hLocal := upLocalTree_of_childCoins CR H spec W items.length Bc colBase T.N
    items columns sr i (by omega) hW hFit hCol hPay T hT
    (hintKappaAux H R r T hT seed) seed 0 0 hCoins hStatic
    (upTabFullTree_self CR Bc T 0) (by simpa only [Nat.add_zero] using hEnd)
    (by simpa only [Nat.zero_add] using hBits)
  have hSlice (a : ℕ) (ha : a < colBase + upTabLen Bc T) (hne : a ≠ 3) :
      (upShiftDetEnv E detBase).det a = F.det a := by
    change det ((detBase + a) % 2 ^ W) = upDet items.length W colBase items columns a
    have hPlaced := hAt a ha
    change det (detBase + a) = hintSubtreeDet W control colBase items columns a at hPlaced
    rw [Nat.mod_eq_of_lt (by omega : detBase + a < 2 ^ W), hPlaced,
      hintSubtreeDet, Function.update_of_ne hne]
  apply UpLocalTree.of_table_extension CR (upShiftDetEnv E detBase) F i Bc colBase
    (by change 1 < 2 ^ W; omega) rfl rfl rfl
    (hSlice 0 (by omega) (by decide)) (hSlice 1 (by omega) (by decide))
  · change colBase + 0 + upTabLen Bc T < 2 ^ W
    simpa only [Nat.add_zero] using hEnd
  · intro a ha hb
    exact hSlice a (by omega) (by omega)
  · exact hLocal

end Top65
end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.Top65.upLocalTree_of_childCoins
#print axioms LinearSetReconciliation327.Main.Top65.childCoins_of_public_agreement
#print axioms LinearSetReconciliation327.Main.Top65.childTable_shared
end S_ChildCoins6520261123
section S_RawChildToggle6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

/-- Expose the XOR effect of the existing child updater on arbitrary word
contents, including the padding bits in the final payload word. -/
theorem hintChildToggle_xor_sem (G : Program) (E : RAMEnv)
    (CR : CRFamily) (T : Node) (r : T.Seed) (node : ℕ)
    (base betaDet betaPay Bc colBase workStart sav : ℕ) (items : List UpIt)
    (hItems : items = hintChildUpdateSchedule CR Bc colBase T node sav)
    (i : Fin T.N) (s : RAMState)
    (hAt : At G base (upSavedSup.compile base)) (hpc : s.pc = base)
    (hLayout : UpSavedLayout E betaDet items) (hState : UpWordState E s)
    (hPay : betaPay < 2 ^ E.W) (hEnd : betaPay + (sav + 2) ≤ 2 ^ E.W)
    (hGap : wordsOf E.W (synLen CR T) ≤ workStart)
    (h16 : 16 < 2 ^ E.W) (hNM : T.N ≤ 2 ^ E.W)
    (h0 : s.regs 0 = i.val) (h14 : s.regs 14 = betaDet) (h15 : s.regs 15 = betaPay)
    (hCount : E.det (betaDet % 2 ^ E.W) % 2 ^ E.W = items.length)
    (hLocal : UpLocalTree CR (upShiftDetEnv E betaDet) i.val Bc colBase T r node 0 0)
    (hRoom : UpSaveRoom workStart sav T) :
    Sem G E base (base + 156) s
      (fun k out => k ≤ 147 * items.length + 10 ∧
        (∀ q, q < wordsOf E.W (synLen CR T) →
          out.mem (betaPay + q) = s.mem (betaPay + q) ^^^ packMem E.W (hintChildToggleVec CR T r i) q) ∧
        UpMemFrame (UpTwoRegion betaPay (wordsOf E.W (synLen CR T)) workStart (sav + 2)) s out ∧
        out.regs 0 = s.regs 0 ∧ out.regs 14 = betaDet ∧ out.regs 15 = betaPay ∧ UpWordState E out) := by
  have hW : 1 < 2 ^ E.W := by omega
  have hWpos : 0 < E.W := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, pow_zero] at h16
    omega
  have hWork : workStart ≤ sav + 2 := by have hh := hRoom; unfold UpSaveRoom at hh; omega
  have hPayEnd : betaPay + wordsOf E.W (synLen CR T) ≤ 2 ^ E.W := by omega
  let ab : UpAbs := ⟨upVirtualMem E.W betaPay s.mem, 0, 1⟩
  have hRaw : UpBasedRawPayload betaPay (wordsOf E.W (synLen CR T)) ab s := by
    intro q hq
    have hQ : q < 2 ^ E.W := by omega
    have hAddr : betaPay + q < 2 ^ E.W := by omega
    change s.mem (betaPay + q) = upVirtualMem E.W betaPay s.mem q
    rw [upVirtualMem, if_pos hQ, upCyclicAddr, Nat.mod_eq_of_lt hAddr, Nat.mod_eq_of_lt (hState.2 (betaPay + q))]
  have hFit := up_words_cover E.W (synLen CR T) hWpos
  have hRawBound := upVirtualMem_lt E.W betaPay s.mem
  have hI := i.isLt
  have hIFit := hI.trans_le hNM
  have hReset := upReset_apply_mod (upShiftDetEnv E betaDet) i.val T.N ab
    hW (by omega) hNM hIFit (by exact Nat.two_pow_pos E.W) hW hRawBound
  rw [Nat.mod_eq_of_lt hI] at hReset
  have hFold := upFold_tree_of_local CR (upShiftDetEnv E betaDet) i.val Bc colBase workStart hW T r node 0 0 sav
    hLocal (by
      change 0 + synLen CR T ≤ workStart * E.W
      simpa only [Nat.zero_add] using hFit.trans (Nat.mul_le_mul_right E.W hGap))
    hRoom i.val 1 hI hIFit hW (Or.inr rfl) ab.mem hRawBound
  have hLow (q : ℕ) (hq : q < workStart) :
      (upFold (upShiftDetEnv E betaDet) i.val ab items).mem q =
        ab.mem q ^^^ packSel E.W (bitBlock CR T r {i.val} 0) q := by
    rw [hItems, hintChildUpdateSchedule, upFold, hReset]
    simpa only [upShiftDetEnv, if_pos rfl, if_pos trivial] using hFold.1 q hq
  have hPureFrame (q : ℕ)
      (hOutside : ¬ (q < wordsOf E.W (synLen CR T) ∨ (workStart ≤ q ∧ q < sav + 2))) :
      (upFold (upShiftDetEnv E betaDet) i.val ab items).mem q = ab.mem q := by
    have hq := not_or.mp hOutside
    by_cases hb : q < workStart
    · have hBits : ∀ b ∈ bitBlock CR T r {i.val} 0, b < wordsOf E.W (synLen CR T) * E.W :=
        up_bitBlock_fits CR E.W _ T r 0 {i.val} (by simpa only [Nat.zero_add] using hFit)
      rw [hLow q hb, up_packSel_above E.W _ _ hBits q (by omega), Nat.xor_zero]
    · rw [hItems, hintChildUpdateSchedule, upFold, hReset]
      exact hFold.2 q (by omega)
  have hExec := upSavedSup_payload_sem G E base betaDet betaPay i.val
    (wordsOf E.W (synLen CR T)) items s ab hAt hpc hLayout rfl rfl rfl hRaw hPay hPayEnd h16 h0 h14 h15 hCount
  obtain ⟨hStart, k, out, hRun, hExit, hCost, hView, hRawOut, hR0, hR14, hR15⟩ := hExec
  have hBoundOut : UpWordState E out := hRun ▸ upIterate_word_bound G E s k hState
  have hHigh : ∀ addr, 2 ^ E.W ≤ addr → out.mem addr = s.mem addr := by
    intro addr ha
    rw [← hRun]
    exact upIterate_high_frame G E s k hState addr ha
  have hFrame := upVirtualMem_two_region_frame E.W betaPay (wordsOf E.W (synLen CR T)) workStart
    (sav + 2) s out hPay hEnd hGap hWork hState.2 hBoundOut.2 hHigh (by
      intro a ha hOutside
      rw [hView.mem]
      exact hPureFrame a hOutside)
  refine ⟨hStart, k, out, hRun, hExit, hCost, ?_, hFrame, hR0, hR14, hR15, hBoundOut⟩
  intro q hq
  have hMask := hintPackMem_add_child CR T r E.W hWpos 0 i q
  have hZero : packMem E.W (0 : Fin (synLen CR T) → ZMod 2) q = 0 := by simp [packMem]
  rw [zero_add, hZero, Nat.zero_xor] at hMask
  rw [hRawOut q hq, hLow q (hq.trans_le hGap), ← hRaw q hq, ← hMask]

theorem hintChildUpdateAction_xor_sem (P : Program) (E : RAMEnv) (state : RAMState)
    (CR : CRFamily) (T : Node) (r : T.Seed)
    (node base descriptor gate detBase payBase control Bc colBase workStart sav : ℕ)
    (items : List UpIt) (i : Fin T.N)
    (hItems : items = hintChildUpdateSchedule CR Bc colBase T node sav)
    (tbl : HintToggleGateTable E descriptor gate i.val detBase payBase control)
    (hArgs : state.regs 6 = descriptor) (hWord : UpWordState E state)
    (hAt : At P base (hintToggleGateAction.compile base)) (hPc : state.pc = base)
    (hLayout : UpSavedLayout E detBase items)
    (hPayEnd : payBase + (sav + 2) ≤ 2 ^ E.W)
    (hGap : wordsOf E.W (synLen CR T) ≤ workStart)
    (h16 : 16 < 2 ^ E.W) (hN : T.N ≤ 2 ^ E.W)
    (hCount : E.det (detBase % 2 ^ E.W) % 2 ^ E.W = items.length)
    (hLocal : UpLocalTree CR (upShiftDetEnv E detBase) i.val Bc colBase T r node 0 0)
    (hRoom : UpSaveRoom workStart sav T) :
    Sem P E base (base + hintToggleGateAction.len) state (fun k out =>
      k ≤ 147 * items.length + 24 ∧ out.regs 14 = control ∧
      (∀ q < wordsOf E.W (synLen CR T), out.mem (payBase + q) =
        if state.mem gate = 0 then state.mem (payBase + q)
        else state.mem (payBase + q) ^^^ packMem E.W (hintChildToggleVec CR T r i) q) ∧
      UpMemFrame (UpTwoRegion payBase (wordsOf E.W (synLen CR T)) workStart (sav + 2)) state out) := by
  let Q := fun m : ℕ → ℕ =>
    (∀ q < wordsOf E.W (synLen CR T), m (payBase + q) =
      if state.mem gate = 0 then state.mem (payBase + q)
      else state.mem (payBase + q) ^^^ packMem E.W (hintChildToggleVec CR T r i) q) ∧
    (∀ a, ¬ UpTwoRegion payBase (wordsOf E.W (synLen CR T)) workStart (sav + 2) a → m a = state.mem a)
  change Sem P E base (base + hintToggleGateAction.len) state (fun k out =>
    k ≤ 147 * items.length + 10 + 14 ∧ out.regs 14 = control ∧ Q out.mem)
  apply hintToggleGateAction_sem P E state descriptor gate i.val detBase payBase control base
    (147 * items.length + 10) Q tbl hWord hArgs hAt hPc
  · intro hOff
    exact ⟨by simp only [if_pos hOff, implies_true], fun _ _ => rfl⟩
  · intro hOn st hAtSt hPcSt hMemSt hWordSt h0 h14 h15
    have hRun := hintChildToggle_xor_sem P E CR T r node (base + 10) detBase payBase Bc colBase workStart sav
      items hItems i st hAtSt hPcSt hLayout hWordSt tbl.payload_fit hPayEnd hGap h16 hN h0 h14 h15 hCount
      hLocal hRoom
    apply Sem.mono hRun
    rintro k out ⟨hk, hPayloadOut, hFrame, _, h14Out, _, _⟩
    refine ⟨hk, h14Out, ?_, ?_⟩
    · intro q hq
      simpa only [hMemSt, if_neg hOn] using hPayloadOut q hq
    · intro a ha
      exact (hFrame a ha).trans (congrFun hMemSt a)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintChildToggle_xor_sem
#print axioms LinearSetReconciliation327.Main.hintChildUpdateAction_xor_sem
end S_RawChildToggle6520261123
section S_ChildTogglePlaced6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

/-- Call a child through its placed records. Its scratch region can be allocated
after the whole live payload, so the caller can keep a frame on all other blocks. -/
theorem top65_childToggle_placed
    (S : CRSourceBundle) (H : HintParams) (R T : Node) (hT : IsSchemeTree H T)
    (r : (hintSpec R).Seed) (spec : TableSpec) (sr : spec.Seed) (W : ℕ) (det : ℕ → ℕ)
    (Bc seed sav base descriptor gate detBase payBase control workStart liveEnd : ℕ)
    (P : Program) (s : RAMState) (i : Fin T.N)
    (hW : 0 < W) (hWord : 16 < 2 ^ W) (hOldFit : (hintSpec R).Fits W) (hFit : spec.Fits W)
    (hDims : UpDimsBound (2 ^ W - 1) T)
    (hStatic : UpTreeStatic (crFamily S) Bc T.N T)
    (hBlock : BlockOf R seed (schemeNodes T))
    (hSeed : seed + (schemeNodes T).length < 2 ^ W) (hBc : Bc + 1 < 2 ^ W)
    (hTable : detBase + hintSubtreeColBase Bc T + upTabLen Bc T < 2 ^ W)
    (hRoom : UpSaveRoom workStart sav T)
    (hTail : liveEnd ≤ payBase + workStart)
    (hLive : payBase + wordsOf W (synLen (crFamily S) T) ≤ liveEnd)
    (hEnd : payBase + (sav + 2) ≤ 2 ^ W)
    (hDesc : descriptor + 3 < 2 ^ W)
    (hGate : gate < 2 ^ W) (hControl : control < 2 ^ W)
    (hBits : synLen (crFamily S) T < 2 ^ W) :
    let E := spec.env W det sr
    (∀ j, seed ≤ j → j < seed + (schemeNodes T).length →
      E.perm j = ((hintSpec R).env W det r).perm j ∧
      E.coeff j = ((hintSpec R).env W det r).coeff j) →
    (hintSubtreeBlock (crFamily S) W control Bc T seed sav).At E detBase →
    (hintGateBlock gate i.val detBase payBase).At E descriptor →
    At P base (hintToggleGateAction.compile base) →
    s.pc = base → s.regs 6 = descriptor → UpWordState E s →
    Sem P E base (base + hintToggleGateAction.len) s (fun k out =>
      k ≤ 147 * (1 + upRest Bc T) + 24 ∧ out.regs 14 = control ∧ UpWordState E out ∧
      (∀ q < wordsOf W (synLen (crFamily S) T), out.mem (payBase + q) =
        if s.mem gate = 0 then s.mem (payBase + q) else
          s.mem (payBase + q) ^^^
            packMem W (hintChildToggleVec (crFamily S) T (hintKappaAux H R r T hT seed) i) q) ∧
      (∀ a < liveEnd, (a < payBase ∨ payBase + wordsOf W (synLen (crFamily S) T) ≤ a) →
        out.mem a = s.mem a)) := by
  let E := spec.env W det sr
  let colBase := hintSubtreeColBase Bc T
  dsimp only
  intro hAgree hSubtree hRecord hAt hPc hArg hState
  have hSav : sav + 1 < 2 ^ W := by omega
  obtain ⟨hLayout, hCount, hReturn, hLocal⟩ :=
    Top65.childTable_shared S H R T hT r spec sr W det Bc control detBase seed sav
      hW hWord hOldFit hFit hDims hStatic hBlock hSeed hBc hSav hBits hTable hAgree hSubtree
  have hTable3 : detBase + 3 < 2 ^ W := by
    unfold hintSubtreeColBase at hTable
    omega
  have hN : T.N ≤ 2 ^ W := hDims.universe.trans (Nat.sub_le _ _)
  have hPay : payBase < 2 ^ W := by omega
  have hGateTable := HintToggleGateTable.of_block E descriptor gate i.val detBase payBase control
    hRecord (by change 3 < 2 ^ W; omega) hDesc hTable3 hGate (i.isLt.trans_le hN) hPay hControl hReturn
  have hGap : wordsOf W (synLen (crFamily S) T) ≤ workStart := by omega
  have hRun := hintChildUpdateAction_xor_sem P E s (crFamily S) T (hintKappaAux H R r T hT seed)
    seed base descriptor gate detBase payBase control Bc colBase workStart sav _ i rfl
    hGateTable hArg hState hAt hPc hLayout hEnd hGap hWord hN hCount (hLocal i.val i.isLt) hRoom
  obtain ⟨hStart, k, out, hSteps, hPcOut, hCost, hCtrl, hWords, hFrame⟩ := hRun
  refine ⟨hStart, k, out, hSteps, hPcOut, ?_, hCtrl, ?_, hWords, ?_⟩
  · simpa only [hintChildUpdateSchedule_length] using hCost
  · exact hSteps ▸ upIterate_word_bound P E s k hState
  · intro a ha hOutside
    apply hFrame a
    change ¬ ((payBase ≤ a ∧ a < payBase + wordsOf W (synLen (crFamily S) T)) ∨
      (payBase + workStart ≤ a ∧ a < payBase + (sav + 2)))
    rcases hOutside with hh | hh <;> omega

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.top65_childToggle_placed
end S_ChildTogglePlaced6520261123
section S_SharedSeed6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main
namespace Top65

/-- The first coefficient table belongs to the parent. The remaining
tables stay in precisely the order already used by the 5.1 schedules. -/
def withTopCoefficients (p : List ℕ) (head : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (hHead : 0 < head.2) (hTail : ∀ q ∈ tail, 0 < q.2) : TableSpec :=
  ⟨p, head :: tail, fun q hq => by
    rcases List.mem_cons.mp hq with h | h
    · rwa [h]
    · exact hTail q h⟩

def projectChildCoins (p : List ℕ) (old head : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (hOld : 0 < old.2) (hHead : 0 < head.2) (hTail : ∀ q ∈ tail, 0 < q.2)
    (r : (withTopCoefficients p head tail hHead hTail).Seed) :
    (withTopCoefficients p old tail hOld hTail).Seed :=
  ⟨r.1, Fin.cons (fun _ => ⟨0, hOld⟩) (fun j => r.2 j.succ)⟩

theorem projectChildCoins_perm (p : List ℕ) (old head : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (hOld : 0 < old.2) (hHead : 0 < head.2) (hTail : ∀ q ∈ tail, 0 < q.2)
    (r : (withTopCoefficients p head tail hHead hTail).Seed) (W : ℕ) (det : ℕ → ℕ) :
    ((withTopCoefficients p head tail hHead hTail).env W det r).perm =
    ((withTopCoefficients p old tail hOld hTail).env W det
      (projectChildCoins p old head tail hOld hHead hTail r)).perm := rfl

theorem projectChildCoins_coeff (p : List ℕ) (old head : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (hOld : 0 < old.2) (hHead : 0 < head.2) (hTail : ∀ q ∈ tail, 0 < q.2)
    (r : (withTopCoefficients p head tail hHead hTail).Seed) (W : ℕ) (det : ℕ → ℕ) (j : ℕ) :
    ((withTopCoefficients p head tail hHead hTail).env W det r).coeff (j + 1) =
    ((withTopCoefficients p old tail hOld hTail).env W det
      (projectChildCoins p old head tail hOld hHead hTail r)).coeff (j + 1) := by
  funext a
  let A := withTopCoefficients p head tail hHead hTail
  let B := withTopCoefficients p old tail hOld hTail
  let q := projectChildCoins p old head tail hOld hHead hTail r
  change (A.env W det r).coeff (j + 1) a = (B.env W det q).coeff (j + 1) a
  by_cases hj : j < tail.length
  · have hA : j + 1 < A.coeffShapes.length := by change j + 1 < tail.length + 1; omega
    have hB : j + 1 < B.coeffShapes.length := by change j + 1 < tail.length + 1; omega
    simp only [TableSpec.env, dif_pos hA, dif_pos hB]
    split <;> split
    · next ha hb =>
        change a < tail[j].1 at ha hb
        change (r.2 (⟨j, hj⟩ : Fin tail.length).succ ⟨a, ha⟩).val =
          (q.2 (⟨j, hj⟩ : Fin tail.length).succ ⟨a, hb⟩).val
        rfl
    · next ha hb =>
        change a < tail[j].1 at ha
        change ¬ a < tail[j].1 at hb
        contradiction
    · next ha hb =>
        change ¬ a < tail[j].1 at ha
        change a < tail[j].1 at hb
        contradiction
    · rfl
  · have hA : ¬ j + 1 < A.coeffShapes.length := by change ¬ j + 1 < tail.length + 1; omega
    have hB : ¬ j + 1 < B.coeffShapes.length := by change ¬ j + 1 < tail.length + 1; omega
    simp only [TableSpec.env, dif_neg hA, dif_neg hB]

/-- Each descriptor explains where to put one flag and which word-aligned
child payload it selects. There are four cells per possible row. -/
def columnGateRecords (rows gate detBase payBase : ℕ) : HintDetBlock :=
  ⟨4 * rows, fun a => (hintGateBlock gate (a / 4) detBase payBase).value (a % 4)⟩

theorem columnGateRecords_at (E : RAMEnv) (base rows gate detBase payBase : ℕ)
    (hTable : (columnGateRecords rows gate detBase payBase).At E base)
    (j : Fin rows) :
    (hintGateBlock gate j.val detBase payBase).At E (base + 4 * j.val) := by
  intro a ha
  change a < 4 at ha
  have hBound := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hBound
  have hOff : 4 * j.val + a < (columnGateRecords rows gate detBase payBase).length := by
    change 4 * j.val + a < 4 * rows
    omega
  rw [Nat.add_assoc, hTable _ hOff]
  have hd : (4 * j.val + a) / 4 = j.val := by
    rw [Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt ha, Nat.add_zero]
  have hm : (4 * j.val + a) % 4 = a := by simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
  simp only [columnGateRecords, hd, hm]

end Top65
end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.Top65.projectChildCoins_coeff
#print axioms LinearSetReconciliation327.Main.Top65.columnGateRecords_at
end S_SharedSeed6520261123
section S_UpdateTables6520261123
set_option autoImplicit false
namespace LinearSetReconciliation327.Main.Top65

/-- Append the subtree table just after the row descriptors. -/
def updateBlock (rows gate pay base : ℕ) (subtree : HintDetBlock) : HintDetBlock :=
  hintJoinDetBlocks [columnGateRecords rows gate (base + 4 * rows) pay, subtree]

theorem updateBlock_at (E : RAMEnv) (rows gate pay base : ℕ) (subtree : HintDetBlock)
    (hAt : (updateBlock rows gate pay base subtree).At E base) :
    (columnGateRecords rows gate (base + 4 * rows) pay).At E base ∧
      subtree.At E (base + 4 * rows) := by
  constructor
  · have h := hintJoinDetBlocks_at E base _ hAt ⟨0, by change 0 < 2; decide⟩
    simpa [hintDetBlockOffset] using h
  · have h := hintJoinDetBlocks_at E base _ hAt ⟨1, by change 1 < 2; decide⟩
    simpa [hintDetBlockOffset, columnGateRecords] using h

def updateBitsStart (children : List HintDetBlock) : ℕ := 32 + children.length

def updateChildStart (bitTable : HintDetBlock) (children : List HintDetBlock) (j : ℕ) : ℕ :=
  updateBitsStart children + bitTable.length + hintDetBlockOffset children j

def updateTailStart (bitTable : HintDetBlock) (children : List HintDetBlock) : ℕ :=
  updateChildStart bitTable children children.length

/-- The first 32 cells leave room for the decoder header. Cells 20 to 30
describe the updater, followed by the column offsets and the data blocks. -/
def updateDet (outside : ℕ → ℕ) (d w B N choices control gate : ℕ)
    (bitTable : HintDetBlock) (children : List HintDetBlock) (tail : HintDetBlock)
    (a : ℕ) : ℕ :=
  if a < 32 then
    match a with
    | 20 => children.length
    | 21 => control
    | 22 => d
    | 23 => w
    | 24 => B
    | 25 => N
    | 26 => choices
    | 27 => updateBitsStart children
    | 28 => 32
    | 29 => gate
    | 30 => updateTailStart bitTable children
    | _ => outside a
  else if a < updateBitsStart children then updateChildStart bitTable children (a - 32)
  else if a < updateChildStart bitTable children 0 then bitTable.value (a - updateBitsStart children)
  else if a < updateTailStart bitTable children then
    hintDetBlockRead children (a - updateChildStart bitTable children 0)
  else if a < updateTailStart bitTable children + tail.length then
    tail.value (a - updateTailStart bitTable children)
  else outside a

theorem updateDet_read (outside : ℕ → ℕ) (d w B N choices control gate : ℕ)
    (bitTable : HintDetBlock) (children : List HintDetBlock) (tail : HintDetBlock) :
    let D := updateDet outside d w B N choices control gate bitTable children tail
    (∀ j < children.length, D (32 + j) = updateChildStart bitTable children j) ∧
    (∀ a < bitTable.length, D (updateBitsStart children + a) = bitTable.value a) ∧
    (∀ (j : Fin children.length) a, a < children[j.val].length →
      D (updateChildStart bitTable children j.val + a) = children[j.val].value a) ∧
    (∀ a < tail.length, D (updateTailStart bitTable children + a) = tail.value a) := by
  let D := updateDet outside d w B N choices control gate bitTable children tail
  let p := updateBitsStart children
  let c := updateChildStart bitTable children 0
  let t := updateTailStart bitTable children
  have hp : p = 32 + children.length := rfl
  have hc : c = p + bitTable.length := by simp [c, p, updateChildStart, hintDetBlockOffset]
  have ht : t = c + hintDetBlockOffset children children.length := by
    rw [hc]; rfl
  have hct : c ≤ t := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold updateDet
    rw [if_neg (by omega), if_pos (by change 32 + j < p; omega)]
    rw [Nat.add_sub_cancel_left]
  · intro j hj
    unfold updateDet
    rw [if_neg (by omega), if_neg (by omega), if_pos (by change p + j < c; omega)]
    rw [Nat.add_sub_cancel_left]
  · intro j a ha
    let addr := updateChildStart bitTable children j.val + a
    have hab : addr = c + hintDetBlockOffset children j.val + a := by rw [hc]; rfl
    have hlt : hintDetBlockOffset children j.val + a < hintDetBlockOffset children children.length := by
      have hoff := hintTakeSum_succ (children.map HintDetBlock.length) j.val (by simp)
      have hnext := hintTakeSum_mono (children.map HintDetBlock.length) (Nat.succ_le_of_lt j.isLt)
      calc
        hintDetBlockOffset children j.val + a <
            hintDetBlockOffset children j.val + children[j.val].length :=
          Nat.add_lt_add_left ha _
        _ = ((children.map HintDetBlock.length).take (j.val + 1)).sum := by
          simpa only [hintDetBlockOffset, List.map_take, List.getElem_map] using hoff.symm
        _ ≤ hintDetBlockOffset children children.length := by
          simpa only [hintDetBlockOffset, List.map_take] using hnext
    change D addr = children[j.val].value a
    unfold D updateDet
    rw [if_neg (by omega), if_neg (by change ¬ addr < p; omega),
      if_neg (by change ¬ addr < c; omega), if_pos (by change addr < t; omega)]
    have hSub : addr - c = hintDetBlockOffset children j.val + a := by omega
    change hintDetBlockRead children (addr - c) = _
    rw [hSub]
    exact hintDetBlockRead_at children j.val j.isLt a ha
  · intro a ha
    change D (t + a) = tail.value a
    unfold D updateDet
    rw [if_neg (by omega), if_neg (by change ¬ t + a < p; omega),
      if_neg (by change ¬ t + a < c; omega), if_neg (by change ¬ t + a < t; omega),
      if_pos (by change t + a < t + tail.length; omega)]
    change tail.value (t + a - t) = _
    rw [Nat.add_sub_cancel_left]

@[simp] theorem updateBlock_length (d gate pay base : ℕ) (sub : HintDetBlock) :
    (updateBlock d gate pay base sub).length = 4 * d + sub.length := by
  simp [updateBlock, hintJoinDetBlocks, columnGateRecords]

/-- Lay out the column blocks in column order. The first pass is only used
for lengths, which do not depend on a block's absolute address. -/
def updateColumnBlocks {L : ℕ} (d gate : ℕ) (bitTable : HintDetBlock)
    (pay : Fin L → ℕ) (sub : Fin L → HintDetBlock) : List HintDetBlock :=
  let shapes := List.ofFn fun s => updateBlock d gate (pay s) 0 (sub s)
  List.ofFn fun s => updateBlock d gate (pay s)
    (updateChildStart bitTable shapes s.val) (sub s)

@[simp] theorem updateColumnBlocks_length {L : ℕ} (d gate : ℕ) (bitTable : HintDetBlock)
    (pay : Fin L → ℕ) (sub : Fin L → HintDetBlock) :
    (updateColumnBlocks d gate bitTable pay sub).length = L := by
  simp [updateColumnBlocks]

theorem updateColumnBlocks_get {L : ℕ} (d gate : ℕ) (bitTable : HintDetBlock)
    (pay : Fin L → ℕ) (sub : Fin L → HintDetBlock) (s : Fin L) :
    let blocks := updateColumnBlocks d gate bitTable pay sub
    blocks[s.val]'(by
      change s.val < (updateColumnBlocks d gate bitTable pay sub).length
      rw [updateColumnBlocks_length]
      exact s.isLt) =
      updateBlock d gate (pay s) (updateChildStart bitTable blocks s.val) (sub s) := by
  let shapes := List.ofFn fun j => updateBlock d gate (pay j) 0 (sub j)
  let blocks := updateColumnBlocks d gate bitTable pay sub
  have hLengths : blocks.map HintDetBlock.length = shapes.map HintDetBlock.length := by
    simp [blocks, shapes, updateColumnBlocks, List.map_ofFn, Function.comp_def]
  have hOff : updateChildStart bitTable blocks s.val = updateChildStart bitTable shapes s.val := by
    simp only [updateChildStart, updateBitsStart, hintDetBlockOffset, List.map_take, hLengths]
    simp [blocks, shapes]
  change blocks[s.val]'(by rw [show blocks.length = L by simp [blocks]]; exact s.isLt) = _
  rw [hOff]
  simp only [blocks, updateColumnBlocks, List.getElem_ofFn]
  rfl

/-- The caller's computed descriptor address points to the correct record
array and to the matching, relocated 5.1 table. -/
theorem updateColumns_places_children {L : ℕ} (E : RAMEnv) (outside : ℕ → ℕ)
    (d w B N choices control gate : ℕ) (bitTable tail : HintDetBlock)
    (pay : Fin L → ℕ) (sub : Fin L → HintDetBlock)
    (hDet : E.det = updateDet outside d w B N choices control gate
      bitTable (updateColumnBlocks d gate bitTable pay sub) tail) (s : Fin L) :
    let blocks := updateColumnBlocks d gate bitTable pay sub
    let base := updateChildStart bitTable blocks s.val
    (columnGateRecords d gate (base + 4 * d) (pay s)).At E base ∧
      (sub s).At E (base + 4 * d) := by
  let blocks := updateColumnBlocks d gate bitTable pay sub
  let base := updateChildStart bitTable blocks s.val
  let index : Fin blocks.length := ⟨s.val, by rw [show blocks.length = L by simp [blocks]]; exact s.isLt⟩
  have hBlock : (updateBlock d gate (pay s) base (sub s)).At E base := by
    intro q hq
    have hGet : blocks[index.val] = updateBlock d gate (pay s) base (sub s) :=
      updateColumnBlocks_get d gate bitTable pay sub s
    have hIn : q < blocks[index.val].length := by simpa only [hGet] using hq
    have h := (updateDet_read outside d w B N choices control gate bitTable blocks tail).2.2.1 index q hIn
    change E.det (base + q) = (updateBlock d gate (pay s) base (sub s)).value q
    rw [hDet]
    simpa only [hGet] using h
  exact updateBlock_at E d gate (pay s) base (sub s) hBlock

end LinearSetReconciliation327.Main.Top65
#print axioms LinearSetReconciliation327.Main.Top65.updateBlock_at
#print axioms LinearSetReconciliation327.Main.Top65.updateDet_read
#print axioms LinearSetReconciliation327.Main.Top65.updateColumns_places_children
end S_UpdateTables6520261123


