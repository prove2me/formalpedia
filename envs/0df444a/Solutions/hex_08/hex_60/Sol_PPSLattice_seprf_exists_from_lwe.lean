-- Prove2me | solution 1 for PPSLattice.seprf_exists_from_lwe
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:57:57.946285+00:00
-- url     : https://prove2.me/submissions/04035b43-bd51-4bd2-8794-ff35355c3870

import Theorems.hex_04.hex_28.Thm_PPSLattice_fixed_expansion_of_lwe
import Theorems.hex_5b.hex_4e.Thm_PPSLattice_seprf_tree_uniform_runtime
import Theorems.hex_8d.hex_e0.Thm_PPSLattice_seprf_tree_key_game_secure

open QAlgorithms.Complexity
set_option autoImplicit false

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem fromLwe_untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem fromLwe_decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem fromLwe_tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace PPSLattice

namespace TwoKeyBundle

private theorem fromLwe_independent_support {α : Type} (law : PMF α) (n : ℕ) (as : List α)
    (has : as ∈ (independent law n).support) : as.length = n ∧ ∀ a ∈ as, a ∈ law.support := by
  induction n generalizing as with
  | zero =>
    rw [independent, PMF.mem_support_pure_iff] at has
    subst as
    simp
  | succ n ih =>
    rw [independent, PMF.mem_support_bind_iff] at has
    obtain ⟨a, ha, ht⟩ := has
    obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨hlen, hmem⟩ := ih ts hts
    refine ⟨by simp [hlen], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hmem b hb

@[simp] private theorem pairDecode_code (p : Str × Str) : pairDecode (pairCode p) = p := by
  simp [pairDecode, pairCode]

@[simp] private theorem getPairs_equivKey (xs : Str) (ps : List (Str × Str)) :
    getPairs (BeyondDS.untup (equivKey xs ps)) = ps := by
  simp [getPairs, equivKey, List.map_map, Function.comp_def, pairDecode_code]

@[simp] private theorem keys_normal (ks : List Str) : keys (normalKey ks) = ks := by
  simp [keys, normalKey]

@[simp] private theorem keys_equiv (xs : Str) (ps : List (Str × Str)) :
    keys (equivKey xs ps) = ps.map Prod.fst := by
  unfold keys
  have h : (BeyondDS.untup (equivKey xs ps)).getD 0 [] = [true] := by simp [equivKey]
  rw [if_pos h, getPairs_equivKey]

private theorem chooseKey_at (T : Family) (xs : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 xs ≠ T.eval p.2 xs) : T.eval (chooseKey T xs p y) xs = y := by
  unfold chooseKey
  split <;> rename_i he
  · exact he
  · cases hy : T.eval p.1 xs <;> cases hz : T.eval p.2 xs <;> cases y <;> simp_all

private theorem chooseKey_off (T : Family) (xs x : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 x = T.eval p.2 x) : T.eval (chooseKey T xs p y) x = T.eval p.1 x := by
  unfold chooseKey
  split
  · rfl
  · exact h.symm

private theorem chooseKey_bound (T : Family) (xs : Str) (p : Str × Str) (y : Bool) (b : ℕ)
    (h : p.1.length ≤ b ∧ p.2.length ≤ b) : (chooseKey T xs p y).length ≤ b := by
  unfold chooseKey
  split
  · exact h.1
  · exact h.2

@[simp] private theorem fromLwe_equivocate_eq (T : Family) (xs ys : Str) (ps : List (Str × Str)) :
    equivocate T (equivKey xs ps) ys = normalKey (ps.zipWith (chooseKey T xs) ys) := by
  unfold equivocate
  dsimp only
  have h : (BeyondDS.untup (equivKey xs ps)).getD 1 [] = xs := by simp [equivKey]
  rw [h,getPairs_equivKey]

private theorem zip_choose_at (T : Family) (xs ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 xs ≠ T.eval p.2 xs) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k xs) = ys := by
  induction ps generalizing ys with
  | nil => cases ys <;> simp_all
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_at _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

private theorem zip_choose_off (T : Family) (xs x ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 x = T.eval p.2 x) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k x) = ps.map (fun p => T.eval p.1 x) := by
  induction ps generalizing ys with
  | nil => rfl
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_off _ _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

theorem fromLwe_scheme_correct (T : Family)
    (h : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x) :
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ key ∈ ((scheme T).setup lam lo).support, ∀ x : Str, x.length = lam →
      ((scheme T).eval key x).length = lo) ∧
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ xs : Str, xs.length = lam → ∀ ys : Str, ys.length = lo →
      ∀ ek ∈ ((scheme T).sim1 lam lo xs).support, ∀ key ∈ ((scheme T).sim2 ek ys).support,
        (∀ x : Str, x.length = lam → x ≠ xs → (scheme T).eval key x = (scheme T).eval ek x) ∧
          (scheme T).eval key xs = ys ∧ ∀ x : Str, x.length = lam → ((scheme T).eval key x).length = lo) := by
  constructor
  · intro lam lo _ _ key hk x _
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    have hlen := (fromLwe_independent_support _ _ _ hks).1
    simp [scheme, hlen]
  · intro lam lo _ _ xs hxs ys hys ek hek key hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hlen,hmem⟩ := fromLwe_independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, fromLwe_equivocate_eq] at hk
    subst key
    have ht p hp := h lam xs hxs p (hmem p hp)
    have hsame := hlen.trans hys.symm
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hne
      simpa [scheme, List.map_map, Function.comp_def] using
        zip_choose_off T xs x ys ps hsame (fun p hp => (ht p hp).2 x hx hne)
    · simpa [scheme] using zip_choose_at T xs ys ps hsame (fun p hp => (ht p hp).1)
    · intro x _
      simp [scheme, hlen, hys]

private theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have he := Nat.add_le_add (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))
    omega

private theorem normalKey_length_le (ks : List Str) (lo b : ℕ) (hlo : 1 ≤ lo)
    (hlen : ks.length ≤ lo) (hb : ∀ k ∈ ks, k.length ≤ b) : (normalKey ks).length ≤ (2*b+6)*lo := by
  have hsum := (sum_le_length_mul ks List.length b hb).trans (Nat.mul_le_mul_right b hlen)
  simp only [normalKey, BeyondDS.fromLwe_tup_length_eq,List.map_cons,List.sum_cons,List.length_cons,List.length_nil]
  have hlin : 2*(1+lo*b+(lo+1)) = 2*lo*b+2*lo+4 := by ring
  have hlin' : (2*b+6)*lo = 2*lo*b+6*lo := by ring
  rw [hlin']
  have hr : 2*(1+(ks.map List.length).sum+(ks.length+1)) ≤ 2*(1+lo*b+(lo+1)) := by omega
  rw [hlin] at hr
  omega

private theorem zip_choose_bound (T : Family) (xs ys : Str) (ps : List (Str × Str)) (b : ℕ)
    (h : ∀ p ∈ ps, p.1.length ≤ b ∧ p.2.length ≤ b) :
    ∀ k ∈ ps.zipWith (chooseKey T xs) ys, k.length ≤ b := by
  induction ps generalizing ys with
  | nil => simp
  | cons p ps ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      intro k hk
      rw [List.zipWith_cons_cons,List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact chooseKey_bound T xs p y b (h p (by simp))
      · exact ih ys (fun q hq => h q (by simp [hq])) _ hk

theorem fromLwe_scheme_key_bound (T : Family) (c : ℕ)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2) :
    ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ ((scheme T).setup lam lo).support, key.length ≤ C * (lam+1)^2 * lo) ∧
      ∀ xs : Str, xs.length = lam → ∀ ek ∈ ((scheme T).sim1 lam lo xs).support,
        ∀ ys : Str, ys.length = lo → ∀ key ∈ ((scheme T).sim2 ek ys).support,
          key.length ≤ C * (lam+1)^2 * lo := by
  refine ⟨2*c+6, ?_⟩
  intro lam lo hlam hlo
  have hcap : 2*(c*(lam+1)^2)+6 ≤ (2*c+6)*(lam+1)^2 := by
    have h : 1 ≤ (lam+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hf ks (hl : ks.length ≤ lo) (hk : ∀ k ∈ ks, k.length ≤ c*(lam+1)^2) :
      (normalKey ks).length ≤ (2*c+6)*(lam+1)^2*lo :=
    (normalKey_length_le _ _ _ hlo hl hk).trans (Nat.mul_le_mul_right _ hcap)
  constructor
  · intro k hk
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    obtain ⟨hl,hm⟩ := fromLwe_independent_support _ _ _ hks
    exact hf _ hl.le (fun k hk => h0 lam k (hm k hk))
  · intro xs hxs ek hek ys hys k hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hl,hm⟩ := fromLwe_independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, fromLwe_equivocate_eq] at hk
    subst k
    exact hf _ (by simp [hl, hys]) (zip_choose_bound _ _ _ _ _ (fun p hp => h1 lam xs hxs p (hm p hp)))

theorem fromLwe_theorem_4_3_of_two_key_bundle (T : Family) (c : ℕ)
    (hc : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2)
    (he : (scheme T).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((seprfGame (scheme T) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo := by
  obtain ⟨hsyn,hcorr⟩ := fromLwe_scheme_correct T hc
  exact ⟨scheme T, he, ⟨hsyn,hcorr,hs⟩, fromLwe_scheme_key_bound T c h0 h1⟩

end TwoKeyBundle

end PPSLattice

namespace PPSLattice

namespace TwoKeyTree

variable {n : ℕ}

@[simp] private theorem xorNode_cancel (a b : Node n) : xorNode a (xorNode a b) = b := by
  apply Prod.ext
  · funext i
    change xor (a.1 i) (xor (a.1 i) (b.1 i)) = b.1 i
    cases a.1 i <;> cases b.1 i <;> rfl
  · change xor a.2 (xor a.2 b.2) = b.2
    cases a.2 <;> cases b.2 <;> rfl

private theorem target_tags_ne (r : LayerCoins n) : r.1.2 ≠ (targetRight r).2 := by
  cases h : r.1.2 <;> simp [targetRight, h]

private theorem step_layer_left (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n) :
    step g s (layer g s t b r) a = if a = b then r.1 else r.2.2 := by
  simp [step, layer]

private theorem step_layer_right (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n)
    (ht : s.2 ≠ t.2) :
    step g t (layer g s t b r) a = if a = b then targetRight r else r.2.2 := by
  simp [step, layer, Ne.symm ht]

@[simp] theorem fromLwe_masks_length (g : Expand n) (s t : Node n) (target : Str) (r : List (LayerCoins n)) :
    (masks g s t target r).length = target.length := by
  induction target generalizing s t r with
  | nil => rfl
  | cons b tail ih => simp [masks, ih]

theorem fromLwe_target_differs (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target : Str) (coins : List (LayerCoins n)) :
    (follow g s (masks g s t target coins) target).2 ≠
      (follow g t (masks g s t target coins) target).2 := by
  induction target generalizing s t coins with
  | nil => exact ht
  | cons b bs ih =>
    simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
    exact ih _ _ (target_tags_ne _) _

theorem fromLwe_off_target_agrees (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target input : Str) (hlen : input.length = target.length) (hne : input ≠ target)
    (coins : List (LayerCoins n)) :
    follow g s (masks g s t target coins) input = follow g t (masks g s t target coins) input := by
  induction target generalizing s t input coins with
  | nil => simp_all
  | cons b bs ih =>
    cases input with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
      by_cases h : a = b
      · subst a
        simpa only [if_pos (rfl : b = b), ite_true] using
          ih _ _ (target_tags_ne (coins.headD defaultCoins)) _ hlen
            (fun hh => hne (congrArg (b :: ·) hh)) coins.tail
      · simp only [if_neg h]

@[simp] theorem fromLwe_keyBits_length (s : Node n) (ms : List (Mask n)) :
    (keyBits s ms).length = (n+1) + 4*(n+1)*ms.length := by
  unfold keyBits
  have hm (ls : List (Mask n)) : (ls.flatMap fun m =>
      (List.ofFn (m false false).1 ++ [(m false false).2]) ++
      (List.ofFn (m false true).1 ++ [(m false true).2]) ++
      (List.ofFn (m true false).1 ++ [(m true false).2]) ++
      (List.ofFn (m true true).1 ++ [(m true true).2])).length = 4*(n+1)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons,
        List.length_nil, ih, Nat.mul_succ]
      omega
  rw [List.length_append, hm]
  simp

theorem fromLwe_generated_key_length (g : Expand n) (s t : Node n) (target : Str) (coins : List (LayerCoins n)) :
    (keyBits s (masks g s t target coins)).length = (n+1) + 4*(n+1)*target.length := by
  simp

theorem fromLwe_generated_key_length_quadratic (g : Expand n) (s t : Node n) (target : Str)
    (coins : List (LayerCoins n)) (hl : target.length = n) :
    (keyBits s (masks g s t target coins)).length ≤ 4*(n+1)^2 := by
  rw [fromLwe_generated_key_length, hl]
  nlinarith

end TwoKeyTree

end PPSLattice

namespace PPSLattice

namespace TwoKeyTree

@[simp] private theorem fromLwe_nodeWord_length {n : ℕ} (p : Node n) :
    (nodeWord p).length = n+1 := by simp [nodeWord]

@[simp] private theorem parseNode_roundtrip {n : ℕ} (p : Node n) : parseNode n (nodeWord p) = p := by
  apply Prod.ext
  · funext i
    change (List.ofFn p.1 ++ [p.2]).getD i.val false = _
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp
  · change (List.ofFn p.1 ++ [p.2]).getD n false = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl

@[simp] private theorem parseLayer_roundtrip {n : ℕ} (m : Mask n) : parseLayer n (layerWord m) = m := by
  funext x t
  cases x <;> cases t <;> simp [parseLayer, layerWord]

@[simp] private theorem layerWord_length {n : ℕ} (m : Mask n) : (layerWord m).length = 8*n+16 := by
  rw [layerWord, BeyondDS.fromLwe_tup_length_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    fromLwe_nodeWord_length]
  omega

@[simp] private theorem readCarrier_roundtrip {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    readCarrier n (carrier p ms) = (p,ms) := by
  simp [readCarrier, carrier, List.map_map, Function.comp_def, parseLayer_roundtrip]

private theorem carrier_length {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    (carrier p ms).length = 2*((n+1) + (8*n+16)*ms.length + (ms.length+1)) := by
  have hl (ls : List (Mask n)) : ((ls.map layerWord).map List.length).sum = (8*n+16)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, layerWord_length, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _
  rw [carrier, BeyondDS.fromLwe_tup_length_eq]
  simp only [List.map_cons, List.sum_cons, fromLwe_nodeWord_length, hl, List.length_cons, List.length_map]

private theorem carrier_poly {n : ℕ} (p : Node n) (ms : List (Mask n)) (hlen : ms.length = n) :
    (carrier p ms).length ≤ 24*(n+1)^2 := by
  rw [carrier_length, hlen]
  nlinarith

private theorem evalCarrier_roundtrip (g : ExpansionFamily) (x : Str) (p : Node x.length)
    (ms : List (Mask x.length)) : evalCarrier g (carrier p ms) x = evalBit (g x.length) p ms x := by
  simp [evalCarrier]

private theorem evalCarrier_roundtrip' (g : ExpansionFamily) (n : ℕ) (x : Str) (h : x.length = n)
    (p : Node n) (ms : List (Mask n)) : evalCarrier g (carrier p ms) x = evalBit (g n) p ms x := by
  subst n
  exact evalCarrier_roundtrip _ _ _ _

theorem fromLwe_family_correct (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    (family g).eval p.1 target ≠ (family g).eval p.2 target ∧
      ∀ x : Str, x.length = n → x ≠ target → (family g).eval p.1 x = (family g).eval p.2 x := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  let s : Node n := (r.1, r.2.2.1)
  let t : Node n := (r.2.1, !r.2.2.1)
  let coins := List.ofFn r.2.2.2
  let shared := masks (g n) s t target coins
  have hst : s.2 ≠ t.2 := by cases h : r.2.2.1 <;> simp [s,t,h]
  constructor
  · change evalCarrier g (carrier s shared) target ≠ evalCarrier g (carrier t shared) target
    rw [evalCarrier_roundtrip' _ _ _ ht, evalCarrier_roundtrip' _ _ _ ht]
    exact fromLwe_target_differs (g n) s t hst target coins
  · intro x hx hne
    change evalCarrier g (carrier s shared) x = evalCarrier g (carrier t shared) x
    rw [evalCarrier_roundtrip' _ _ _ hx, evalCarrier_roundtrip' _ _ _ hx]
    exact congrArg Prod.snd (fromLwe_off_target_agrees (g n) s t hst target x (hx.trans ht.symm) hne coins)

theorem fromLwe_family_honest_key_length (g : ExpansionFamily) (n : ℕ) (k : Str)
    (hk : k ∈ ((family g).keyGen n).support) : k.length ≤ 24*(n+1)^2 := by
  change k ∈ (honest n).support at hk
  rw [honest] at hk
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
  exact carrier_poly _ _ List.length_ofFn

theorem fromLwe_family_pair_key_length (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    p.1.length ≤ 24*(n+1)^2 ∧ p.2.length ≤ 24*(n+1)^2 := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  unfold pairFromCoins
  exact ⟨carrier_poly _ _ (by simp [ht]), carrier_poly _ _ (by simp [ht])⟩

theorem fromLwe_theorem_4_3_of_expansion_family (g : ExpansionFamily)
    (he : (TwoKeyBundle.scheme (family g)).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun lam =>
       |((seprfGame (TwoKeyBundle.scheme (family g)) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo :=
  TwoKeyBundle.fromLwe_theorem_4_3_of_two_key_bundle _ 24 (fromLwe_family_correct g) (fromLwe_family_honest_key_length g)
    (fromLwe_family_pair_key_length g) he hs

end TwoKeyTree

end PPSLattice

open PPSLattice

theorem solution {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (hLWE : LWEHard q χ) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo := by
  obtain ⟨g, hg, hp⟩ := fixed_expansion_of_lwe hε h hLWE
  exact TwoKeyTree.fromLwe_theorem_4_3_of_expansion_family g (seprf_tree_uniform_runtime g hg)
    (seprf_tree_key_game_secure g hg hp)
