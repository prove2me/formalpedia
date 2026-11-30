-- Prove2me | Definitions.hex_a9.hex_79.Def_HRC_IMPL18
-- name    : HRC_IMPL18
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:52.04934+00:00
-- url     : https://prove2.me/theorems/a9797dcd-6001-4fa2-ab76-d37fc324c379
-- title:
--   Hypergraph recovery library, part IMPL18 (IMPL)
-- statement:
--   Part `HRC_IMPL18` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.ALG.CSEqF`: IMPL-ALG / CSEqF — the raw completion step over `fieldOps F` is ALGC's `complStep`
--
--   - `Solutions.IMPL.ALG.CSEqH`: IMPL-ALG / CSEqH — the raw completion step commutes with record homomorphisms
--
--   It builds on the parts `HRC_IMPL2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_7a.hex_6d.Def_HRC_IMPL2

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open HypRecov.ALG HypRecov.IMPL
section Gen
variable {α β : Type}
theorem take_append_take (l l' : List α) (m : ℕ) : (l.take m ++ l').take m = (l ++ l').take m := by
  by_cases h : l.length ≤ m
  · rw [List.take_of_length_le h]
  · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by omega),
      List.take_take, min_self]
theorem row_fold (T : ℕ → Bool) (u m : ℕ) : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)), acc.length ≤ m →
    l.foldl (fun acc v => if T v && decide (acc.length < m) then acc ++ [(u, v)] else acc) acc =
      (acc ++ (l.filter T).map (fun v => (u, v))).take m
  | [], acc, h => by simp [List.take_of_length_le h]
  | v :: l, acc, h => by
    rw [List.foldl_cons]
    by_cases hT : T v = true
    · by_cases hm : acc.length < m
      · rw [if_pos (by simp [hT, hm]), row_fold T u m l _ (by simp; omega)]
        simp [List.filter_cons, hT]
      · rw [if_neg (by simp [hm]), row_fold T u m l _ h]
        simp only [List.filter_cons, hT, if_true, List.map_cons]
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    · rw [if_neg (by simp [hT]), row_fold T u m l _ h]
      simp [List.filter_cons, hT]
theorem tab_fold (T : ℕ → ℕ → Bool) (l2 : List ℕ) (m : ℕ) : ∀ (L : List ℕ) (acc : List (ℕ × ℕ)),
    acc.length ≤ m →
    L.foldl (fun acc u => l2.foldl (fun acc v => if T u v && decide (acc.length < m) then
      acc ++ [(u, v)] else acc) acc) acc =
      (acc ++ L.flatMap (fun u => (l2.filter (T u)).map (fun v => (u, v)))).take m
  | [], acc, h => by simp [List.take_of_length_le h]
  | u :: L, acc, h => by
    rw [List.foldl_cons, row_fold (T u) u m l2 acc h,
      tab_fold T l2 m L _ (List.length_take_le _ _), take_append_take]
    simp
theorem count_fold (T : ℕ → ℕ → Bool) (l2 : List ℕ) : ∀ (L : List ℕ) (c : ℕ),
    L.foldl (fun c u => c + l2.countP (T u)) c =
      c + (L.flatMap (fun u => (l2.filter (T u)).map (fun v => (u, v)))).length
  | [], c => by simp
  | u :: L, c => by
    rw [List.foldl_cons, count_fold T l2 L]
    simp [List.countP_eq_length_filter]
    omega
theorem any_carL (T : ℕ → ℕ → Bool) (n w : ℕ) (hw : w < n) :
    ((List.range n).flatMap (fun u => ((List.range n).filter (T u)).map (fun v => (u, v)))).any
      (fun f => decide (f.1 = w) || decide (f.2 = w)) =
      (List.range n).any (fun v => T w v || T v w) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, ⟨u, hu, v, ⟨hv, hT⟩, rfl⟩, h⟩
    rcases h with h | h
    · subst h; exact ⟨v, hv, Or.inl hT⟩
    · subst h; exact ⟨u, hu, Or.inr hT⟩
  · rintro ⟨v, hv, h | h⟩
    · exact ⟨(w, v), ⟨w, hw, v, ⟨hv, h⟩, rfl⟩, Or.inl rfl⟩
    · exact ⟨(v, w), ⟨v, hv, w, ⟨hw, h⟩, rfl⟩, Or.inr rfl⟩
theorem flatMap_two_length {g : α → List β} : ∀ (cs : List α), (∀ c ∈ cs, (g c).length = 2) →
    (cs.flatMap g).length = 2 * cs.length
  | [], _ => by simp
  | c :: cs, h => by
    rw [List.flatMap_cons, List.length_append, h c (List.mem_cons_self ..),
      flatMap_two_length cs (fun c hc => h c (List.mem_cons_of_mem _ hc)), List.length_cons]
    ring
theorem flatMap_take_two {g : α → List β} : ∀ (cs : List α) (m : ℕ), (∀ c ∈ cs, (g c).length = 2) →
    (cs.take m).flatMap g = (cs.flatMap g).take (2 * m)
  | [], m, _ => by simp
  | c :: cs, 0, _ => by simp
  | c :: cs, m + 1, h => by
    have h2 := h c (List.mem_cons_self ..)
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons,
      flatMap_take_two cs m (fun c hc => h c (List.mem_cons_of_mem _ hc)),
      show 2 * (m + 1) = (g c).length + 2 * m by omega, List.take_length_add_append]
end Gen
theorem ratRecon_congr {F : Type} [Field F] [DecidableEq F] (u : ℕ) (l l' : List (F × F))
    (h1 : l.take (2 * u) = l'.take (2 * u)) (h2 : l.length < 2 * u ↔ l'.length < 2 * u) :
    LA.ratRecon u l = LA.ratRecon u l' := by
  unfold LA.ratRecon
  by_cases h : l.length < 2 * u
  · rw [if_pos h, if_pos (h2.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (h2.2 h')), h1]
section Field
variable {F : Type} [Field F] [DecidableEq F] (I : Iface F)
theorem rAvail_eq (k : ℕ) (D : List (List ℕ)) (u v : ℕ) :
    rAvail (CRd.ofIface I) k D u v = availB k I D u v := by
  unfold rAvail availB
  rw [mpowF_eq]
  rfl
theorem rLink_eq (D : List (List ℕ)) (u v : ℕ) : rLink (CRd.ofIface I) D u v = linkOf I D u v := rfl
theorem rHasTag_eq (D : List (List ℕ)) (u v : ℕ) (τ : F) :
    rHasTag (fieldOps F) (CRd.ofIface I) D u v τ = hasTag I D u v τ := rfl
theorem rCarB_eq (k : ℕ) (D : List (List ℕ)) (τ : F) (u v : ℕ) :
    rCarB (fieldOps F) (CRd.ofIface I) k D τ u v =
      (decide (u < v) && (availB k I D u v && hasTag I D u v τ)) := by
  unfold rCarB
  rw [rAvail_eq, rHasTag_eq]
theorem rCount_eq (n k : ℕ) (D : List (List ℕ)) (τ : F) :
    rCount (fieldOps F) (CRd.ofIface I) n k D τ = (carriers n k I D τ).length := by
  unfold rCount
  rw [count_fold (fun u v => rCarB (fieldOps F) (CRd.ofIface I) k D τ u v), zero_add]
  unfold carriers
  simp only [rCarB_eq]
theorem rCarTake_eq (n k : ℕ) (D : List (List ℕ)) (τ : F) (m : ℕ) :
    rCarTake (fieldOps F) (CRd.ofIface I) n k D τ m = (carriers n k I D τ).take m := by
  unfold rCarTake rCarRow
  refine (tab_fold (fun u v => rCarB (fieldOps F) (CRd.ofIface I) k D τ u v) (List.range n) m
    (List.range n) [] (by simp)).trans ?_
  rw [List.nil_append]
  unfold carriers
  simp only [rCarB_eq]
theorem rKnown_eq (n k : ℕ) (D : List (List ℕ)) (τ : F) :
    rKnown (fieldOps F) (CRd.ofIface I) n k D τ = knownL n k I D τ := by
  unfold rKnown knownL
  refine List.filter_congr fun w hw => ?_
  rw [List.mem_range] at hw
  rw [carriers, any_carL (fun u v => decide (u < v) && (availB k I D u v && hasTag I D u v τ)) n w hw]
  simp only [rCarB_eq]
theorem rEnv_eq (n k : ℕ) (D : List (List ℕ)) (τ : F) (Pτ : List ℕ) :
    rEnv (fieldOps F) (CRd.ofIface I) n k D τ Pτ = envL n k I D τ Pτ := by
  unfold rEnv envL
  simp only [rAvail_eq, rHasTag_eq]
  rfl
theorem rPairPts_eq (D : List (List ℕ)) (τ : F) (f : ℕ × ℕ) :
    rPairPts (fieldOps F) (CRd.ofIface I) D τ f = pairPts I D τ f := by
  have e : rRec (fieldOps F) (CRd.ofIface I) D τ f =
      (linkOf I D f.1 f.2).find? (fun x => decide (x.1 = τ)) := rfl
  unfold rPairPts pairPts
  rw [e]
  cases hx : (linkOf I D f.1 f.2).find? (fun x => decide (x.1 = τ)) with
  | none => simp
  | some x => rfl
theorem foldl_add_sum {α : Type} (f : α → F) : ∀ (S : List α) (c : F),
    S.foldl (fun acc w => acc + f w) c = c + (S.map f).sum
  | [], c => by simp
  | a :: S, c => by rw [List.foldl_cons, foldl_add_sum f S, List.map_cons, List.sum_cons, add_assoc]
theorem rCauchy_eq (a : F) (S : List ℕ) :
    rCauchy (fieldOps F) (CRd.ofIface I) a S = cauchyL I a S := by
  show S.foldl (fun acc w => acc + (a - I.pole w)⁻¹) 0 = _
  rw [foldl_add_sum, zero_add]
  rfl
theorem rPtsU_eq (Uτ : List ℕ) (pts : List (F × F)) :
    rPtsU (fieldOps F) (CRd.ofIface I) Uτ pts = pts.map (fun p => (p.1, cauchyL I p.1 Uτ - p.2)) := by
  unfold rPtsU
  simp only [rCauchy_eq]
  rfl
theorem rPtsP_eq (Pτ : List ℕ) (pts : List (F × F)) :
    rPtsP (fieldOps F) (CRd.ofIface I) Pτ pts = pts.map (fun p => (p.1, p.2 - cauchyL I p.1 Pτ)) := by
  unfold rPtsP
  simp only [rCauchy_eq]
  rfl
theorem rRecon_eq (r : ℕ) (Pτ Uτ : List ℕ) (pts : List (F × F)) :
    rRecon (fieldOps F) LA.ratRecon (CRd.ofIface I) r Pτ Uτ pts = recon r I Pτ Uτ pts := by
  unfold rRecon recon
  rw [rPtsU_eq, rPtsP_eq]
  by_cases h1 : Uτ.length - r ≤ r - Pτ.length
  · rw [if_pos h1, if_pos h1]
    cases hQ : LA.ratRecon (Uτ.length - r) (pts.map (fun p => (p.1, cauchyL I p.1 Uτ - p.2))) with
    | none => simp
    | some Q =>
      simp only [Option.isSome_some, if_true, Option.getD_some, rEval_field]
      rfl
  · rw [if_neg h1, if_neg h1]
    cases hQ : LA.ratRecon (r - Pτ.length) (pts.map (fun p => (p.1, p.2 - cauchyL I p.1 Pτ))) with
    | none => simp
    | some Q =>
      simp only [Option.isSome_some, if_true, Option.getD_some, rEval_field]
      congr 1
      refine List.filter_congr fun w _ => ?_
      simp [fieldOps]
      rfl
theorem carriers_two (n k : ℕ) (D : List (List ℕ)) (τ : F) :
    ∀ f ∈ carriers n k I D τ, (pairPts I D τ f).length = 2 := by
  intro f hf
  unfold carriers at hf
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hf
  obtain ⟨u, -, v, ⟨-, hT⟩, rfl⟩ := hf
  simp only [Bool.and_eq_true] at hT
  have hs : ((linkOf I D u v).find? (fun x => decide (x.1 = τ))).isSome := by
    rw [List.find?_isSome]
    have := hT.2.2
    unfold hasTag at this
    simpa [List.any_eq_true] using this
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  unfold pairPts
  simp only
  rw [hx]
  rfl
theorem recon_take (r : ℕ) (Pτ Uτ : List ℕ) (D : List (List ℕ)) (τ : F) (cs : List (ℕ × ℕ))
    (h2 : ∀ f ∈ cs, (pairPts I D τ f).length = 2) :
    recon r I Pτ Uτ (ptsL I D τ (cs.take r)) = recon r I Pτ Uτ (ptsL I D τ cs) := by
  have key : ∀ u, u ≤ r → ∀ g : F × F → F × F,
      LA.ratRecon u ((ptsL I D τ (cs.take r)).map g) = LA.ratRecon u ((ptsL I D τ cs).map g) := by
    intro u hu g
    unfold ptsL
    have hl1 := flatMap_two_length (cs.take r) (fun c hc => h2 c (List.mem_of_mem_take hc))
    have hl2 := flatMap_two_length cs h2
    refine ratRecon_congr u _ _ ?_ ?_
    · rw [flatMap_take_two cs r h2, List.map_take, List.take_take, min_eq_left (by omega)]
    · simp only [List.length_map, hl1, hl2, List.length_take]
      omega
  unfold recon
  by_cases h1 : Uτ.length - r ≤ r - Pτ.length
  · rw [if_pos h1, if_pos h1, key _ (by omega)]
  · rw [if_neg h1, if_neg h1, key _ (by omega)]
theorem rRecT_eq (n r k : ℕ) (D : List (List ℕ)) (τ : F) :
    rRecT (fieldOps F) LA.ratRecon (CRd.ofIface I) n r k D τ =
      recon r I (knownL n k I D τ) (envL n k I D τ (knownL n k I D τ)) (ptsL I D τ (carriers n k I D τ)) := by
  unfold rRecT rPtsT rPts
  rw [rCarTake_eq, rKnown_eq, rEnv_eq, rRecon_eq]
  have e : (List.take r (carriers n k I D τ)).flatMap (rPairPts (fieldOps F) (CRd.ofIface I) D τ) =
      ptsL I D τ (List.take r (carriers n k I D τ)) := by
    unfold ptsL
    congr 1
    funext f
    exact rPairPts_eq I D τ f
  rw [e]
  exact recon_take I r _ _ D τ _ (carriers_two I n k D τ)
theorem rDecodeTag_eq (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) (τ : F) :
    rDecodeTag (fieldOps F) LA.ratRecon (CRd.ofIface I) n r k P D τ = decodeTag n r k I P D τ := by
  unfold rDecodeTag decodeTag
  rw [rRecT_eq, rKnown_eq, rEnv_eq, rCount_eq]
  dsimp only
  by_cases h1 : 2 * min (r - (knownL n k I D τ).length) ((envL n k I D τ (knownL n k I D τ)).length - r) ≤
      2 * (carriers n k I D τ).length
  · rw [if_pos h1, if_pos h1]
    cases hR : recon r I (knownL n k I D τ) (envL n k I D τ (knownL n k I D τ))
      (ptsL I D τ (carriers n k I D τ)) with
    | none => simp
    | some e => simp
  · rw [if_neg h1, if_neg h1]
theorem rComplStep_field (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) :
    rComplStep (fieldOps F) LA.ratRecon (CRd.ofIface I) n r k P D = complStep n r k I P D := by
  unfold rComplStep complStep
  simp only [rAvail_eq, rLink_eq, rDecodeTag_eq]
end Field
section Out
variable {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : CRd R)
theorem rRecT_mem {n r k : ℕ} {D : List (List ℕ)} {τ : R} {e : List ℕ}
    (h : rRecT O rr C n r k D τ = some e) : ∀ v ∈ e, v < n := by
  intro v hv
  unfold rRecT rRecon at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    · have := (List.mem_filter.1 hv).1
      unfold rEnv at this
      simpa using (List.mem_filter.1 this).1
theorem rDecodeTag_out {n r k : ℕ} {P : List ℕ} {D : List (List ℕ)} {τ : R} {e : List ℕ}
    (h : rDecodeTag O rr C n r k P D τ = some e) : e.length = r ∧ ∀ v ∈ e, v < n := by
  unfold rDecodeTag at h
  split_ifs at h with h1 h2
  · rw [h] at h2
    simp only [Option.isSome_some, Option.getD_some, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    exact ⟨h2.2, rRecT_mem O rr C h⟩
theorem rComplStep_out {n r k : ℕ} {P : List ℕ} {D : List (List ℕ)} {e : List ℕ}
    (h : rComplStep O rr C n r k P D = some e) : e.length = r ∧ ∀ v ∈ e, v < n := by
  obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v, -, hv⟩ := List.exists_of_findSome?_eq_some hu
  split_ifs at hv
  obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hv
  exact rDecodeTag_out O rr C hx
end Out
end HypRecov.IMPL.ALG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.ALG
open HypRecov.ALG HypRecov.IMPL
section Hom
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
  (C : CRd R₁)
def h3 (h : R₁ → R₂) (t : R₁ × R₁ × R₁) : R₂ × R₂ × R₂ := (h t.1, h t.2.1, h t.2.2)
def h2 (h : R₁ → R₂) (p : R₁ × R₁) : R₂ × R₂ := (h p.1, h p.2)
omit hh in
theorem rAvail_map (k : ℕ) (D : List (List ℕ)) (u v : ℕ) :
    rAvail (C.map h) k D u v = rAvail C k D u v := rfl
omit hh in
theorem rLink_map (D : List (List ℕ)) (u v : ℕ) :
    rLink (C.map h) D u v = (rLink C D u v).map (h3 h) := rfl
include hh
theorem rHasTag_map (D : List (List ℕ)) (u v : ℕ) (τ : R₁) :
    rHasTag O₂ (C.map h) D u v (h τ) = rHasTag O₁ C D u v τ := by
  unfold rHasTag
  rw [rLink_map, List.any_map]
  congr 1
  funext x
  exact hh.eqb x.1 τ
theorem rCarB_map (k : ℕ) (D : List (List ℕ)) (τ : R₁) (u v : ℕ) :
    rCarB O₂ (C.map h) k D (h τ) u v = rCarB O₁ C k D τ u v := by
  unfold rCarB
  rw [rHasTag_map hh, rAvail_map]
theorem rCount_map (n k : ℕ) (D : List (List ℕ)) (τ : R₁) :
    rCount O₂ (C.map h) n k D (h τ) = rCount O₁ C n k D τ := by
  unfold rCount
  simp only [rCarB_map hh]
theorem rCarTake_map (n k : ℕ) (D : List (List ℕ)) (τ : R₁) (m : ℕ) :
    rCarTake O₂ (C.map h) n k D (h τ) m = rCarTake O₁ C n k D τ m := by
  unfold rCarTake rCarRow
  simp only [rCarB_map hh]
theorem rKnown_map (n k : ℕ) (D : List (List ℕ)) (τ : R₁) :
    rKnown O₂ (C.map h) n k D (h τ) = rKnown O₁ C n k D τ := by
  unfold rKnown
  simp only [rCarB_map hh]
theorem rEnv_map (n k : ℕ) (D : List (List ℕ)) (τ : R₁) (Pτ : List ℕ) :
    rEnv O₂ (C.map h) n k D (h τ) Pτ = rEnv O₁ C n k D τ Pτ := by
  unfold rEnv
  simp only [rHasTag_map hh, rAvail_map]
  rfl
theorem rRec_map (D : List (List ℕ)) (τ : R₁) (f : ℕ × ℕ) :
    rRec O₂ (C.map h) D (h τ) f = (rRec O₁ C D τ f).map (h3 h) := by
  unfold rRec
  rw [rLink_map, List.find?_map]
  congr 2
  funext x
  exact hh.eqb x.1 τ
theorem rPairPts_map (D : List (List ℕ)) (τ : R₁) (f : ℕ × ℕ) :
    rPairPts O₂ (C.map h) D (h τ) f = (rPairPts O₁ C D τ f).map (h2 h) := by
  unfold rPairPts
  rw [rRec_map hh]
  cases hr : rRec O₁ C D τ f with
  | none => simp
  | some x => simp [h2, h3, CRd.map]
theorem rPts_map (D : List (List ℕ)) (τ : R₁) (cs : List (ℕ × ℕ)) :
    rPts O₂ (C.map h) D (h τ) cs = (rPts O₁ C D τ cs).map (h2 h) := by
  unfold rPts
  rw [List.map_flatMap]
  congr 1
  funext f
  exact rPairPts_map hh C D τ f
theorem rCauchy_map (a : R₁) (S : List ℕ) :
    rCauchy O₂ (C.map h) (h a) S = h (rCauchy O₁ C a S) := by
  unfold rCauchy
  rw [← hh.zero]
  generalize O₁.zero = c
  induction S generalizing c with
  | nil => rfl
  | cons w S ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    show O₂.add (h c) (O₂.inv (O₂.sub (h a) (h (C.pole w)))) = _
    rw [← hh.sub, ← hh.inv, ← hh.add]
theorem rPtsU_map (Uτ : List ℕ) (pts : List (R₁ × R₁)) :
    rPtsU O₂ (C.map h) Uτ (pts.map (h2 h)) = (rPtsU O₁ C Uτ pts).map (h2 h) := by
  unfold rPtsU
  simp only [List.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply, h2, rCauchy_map hh, hh.sub]
theorem rPtsP_map (Pτ : List ℕ) (pts : List (R₁ × R₁)) :
    rPtsP O₂ (C.map h) Pτ (pts.map (h2 h)) = (rPtsP O₁ C Pτ pts).map (h2 h) := by
  unfold rPtsP
  simp only [List.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply, h2, rCauchy_map hh, hh.sub]
theorem eqb_zero_map (x : R₁) : O₂.eqb (h x) O₂.zero = O₁.eqb x O₁.zero := by
  rw [← hh.zero, hh.eqb]
variable (rr₁ : ℕ → List (R₁ × R₁) → Option (List R₁)) (rr₂ : ℕ → List (R₂ × R₂) → Option (List R₂))
  (hrr : ∀ u (pts : List (R₁ × R₁)), rr₂ u (pts.map (fun p => (h p.1, h p.2))) = (rr₁ u pts).map (List.map h))
include hrr
theorem rRecon_map (r : ℕ) (Pτ Uτ : List ℕ) (pts : List (R₁ × R₁)) :
    rRecon O₂ rr₂ (C.map h) r Pτ Uτ (pts.map (h2 h)) = rRecon O₁ rr₁ C r Pτ Uτ pts := by
  have hrr' : ∀ u (pts : List (R₁ × R₁)), rr₂ u (pts.map (h2 h)) = (rr₁ u pts).map (List.map h) :=
    hrr
  unfold rRecon
  rw [rPtsU_map hh, rPtsP_map hh, hrr', hrr']
  by_cases h1 : Uτ.length - r ≤ r - Pτ.length
  · rw [if_pos h1, if_pos h1]
    cases hQ : rr₁ (Uτ.length - r) (rPtsU O₁ C Uτ pts) with
    | none => simp
    | some Q =>
      simp only [Option.map_some, Option.isSome_some, if_true, Option.getD_some]
      congr 2
      funext w
      show (!O₂.eqb (rEval O₂ (Q.map h) (h (C.pole w))) O₂.zero) = _
      rw [rEval_map hh, eqb_zero_map hh]
  · rw [if_neg h1, if_neg h1]
    cases hQ : rr₁ (r - Pτ.length) (rPtsP O₁ C Pτ pts) with
    | none => simp
    | some Q =>
      simp only [Option.map_some, Option.isSome_some, if_true, Option.getD_some]
      congr 2
      funext w
      show (Pτ.contains w || O₂.eqb (rEval O₂ (Q.map h) (h (C.pole w))) O₂.zero) = _
      rw [rEval_map hh, eqb_zero_map hh]
theorem rRecT_map (n r k : ℕ) (D : List (List ℕ)) (τ : R₁) :
    rRecT O₂ rr₂ (C.map h) n r k D (h τ) = rRecT O₁ rr₁ C n r k D τ := by
  unfold rRecT rPtsT
  rw [rKnown_map hh, rEnv_map hh, rCarTake_map hh, rPts_map hh, rRecon_map hh C rr₁ rr₂ hrr]
theorem rDecodeTag_map (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) (τ : R₁) :
    rDecodeTag O₂ rr₂ (C.map h) n r k P D (h τ) = rDecodeTag O₁ rr₁ C n r k P D τ := by
  unfold rDecodeTag
  rw [rRecT_map hh C rr₁ rr₂ hrr, rKnown_map hh, rEnv_map hh, rCount_map hh]
theorem rComplStep_hom (n r k : ℕ) (P : List ℕ) (D : List (List ℕ)) :
    rComplStep O₂ rr₂ (C.map h) n r k P D = rComplStep O₁ rr₁ C n r k P D := by
  unfold rComplStep
  simp only [rAvail_map, rLink_map, List.findSome?_map, Function.comp_def, h3,
    rDecodeTag_map hh C rr₁ rr₂ hrr]
end Hom
end HypRecov.IMPL.ALG

end


