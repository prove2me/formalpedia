-- Prove2me | Definitions.hex_98.hex_ec.Def_DSubmissionMultiscalePlanFits2
-- name    : DSubmissionMultiscalePlanFits2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:13:33.675501+00:00
-- url     : https://prove2.me/theorems/98ecf3da-c999-5ba4-92fe-c4532de6ee92
-- title:
--   D module Submission.Multiscale.PlanFits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # Endpoint data of the plan: congruence and existence

The halves of a rectangle endpoint depend only on the data the plan pins down
(`SrcFits` etc.), so the classical choice in `srcHalvesOf` agrees with any
concrete rectangle through the same endpoint. Fitting data exist for every red
source and every blue destination of a key. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
noncomputable section

variable {S : Shape} (B : S.Banks)

theorem mkHalf_congr' (hL : Odd S.L) {u u' : S.Label} (isDual : Bool)
    {A A' : Space S.Sym →ₗ[F] Space S.Sym} {hA : Function.Injective A}
    {hA' : Function.Injective A'} {ψ ψ' : Space S.Sym →ₗ[F] F}
    {hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, u p⟩) = 0 → ψ (A y) = 0}
    {hψ' : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, u' p⟩) = 0 → ψ' (A' y) = 0}
    {ps ps' : Fin S.L} {O : S.Order ps} {O' : S.Order ps'}
    {hψs : ψ (eu ⟨ps, u ps⟩) = 1} {hψs' : ψ' (eu ⟨ps', u' ps'⟩) = 1}
    {pick pick' : Fin S.auxDim → Prop} [ip : DecidablePred pick] [ip' : DecidablePred pick']
    {hpick : ∀ i, pick i → ψ (eu (S.tauOf u O.pos i)) = 0}
    {hpick' : ∀ i, pick' i → ψ' (eu (S.tauOf u' O'.pos i)) = 0}
    (hu : u = u') (hAA : A = A') (hψψ : ψ = ψ') (hps : ps = ps') (hO : O.pos = O'.pos)
    (hpk : ∀ i, pick i ↔ pick' i) :
    S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick =
      S.mkHalf hL u' isDual A' hA' ψ' hψ' ps' O' hψs' pick' hpick' := by
  subst hu hAA hψψ hps
  obtain ⟨pos, i1, n1, s1⟩ := O
  obtain ⟨pos', i2, n2, s2⟩ := O'
  simp only at hO
  subst hO
  obtain rfl : pick = pick' := funext fun i => propext (hpk i)
  obtain rfl : ip = ip' := Subsingleton.elim _ _
  rfl

theorem SrcData.halves_congr (x x' : SrcData S) (hv : x.R.v = x'.R.v) (hD : x.R.D = x'.R.D)
    (hpt : x.R.pt = x'.R.pt) (hb : ∀ s, x.R.blue s ↔ x'.R.blue s) (hps : x.ps = x'.ps)
    (hO : x.O.pos = x'.O.pos) : x.halves = x'.halves := by
  obtain ⟨hL, R, ps, hps', O, hO'⟩ := x
  obtain ⟨hL', R', ps', hps'', O', hO''⟩ := x'
  simp only at hv hD hpt hb hps hO ⊢
  subst hps
  have hI : R.I = R'.I := by unfold Rect.I; rw [hD, hv]
  have ht : R.t = R'.t := by unfold Rect.t; rw [hpt, hv]
  have hψ : R.ψsrc = R'.ψsrc := by
    apply LinearMap.ext; intro c; simp only [Rect.ψsrc, LinearMap.coe_mk, AddHom.coe_mk, hpt, hv]
  have hpk : ∀ i, R.srcPick i ↔ R'.srcPick i := by
    intro i; unfold Rect.srcPick; rw [hv, hpt, hb]
  unfold SrcData.halves Rect.srcHalf
  simp only
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
  · exact mkHalf_congr' hL _ hv (by rw [hI, ht]) hψ rfl hO hpk

theorem DstData.halves_congr (x x' : DstData S) (hw : x.R.w = x'.R.w) (hD : x.R.D = x'.R.D)
    (hpt : x.R.pt = x'.R.pt) (hb : ∀ s, x.R.blue s ↔ x'.R.blue s)
    (hv : ∀ p ∉ x.R.D, x.R.v p = x'.R.v p) (hO : x.O.pos = x'.O.pos) : x.halves = x'.halves := by
  obtain ⟨hL, R, O, hO'⟩ := x
  obtain ⟨hL', R', O', hO''⟩ := x'
  simp only at hw hD hpt hb hv hO ⊢
  have hI : R.I = R'.I := by
    unfold Rect.I; rw [← hD]
    apply Finset.filter_congr
    intro s _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hv _ h1).symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hv _ h1).trans h2⟩
  have ht : R.t = R'.t := by
    unfold Rect.t; rw [← hpt, hv _ R.hpt]
  have hψ : R.ψdst = R'.ψdst := by
    apply LinearMap.ext; intro c
    simp only [Rect.ψdst, LinearMap.coe_mk, AddHom.coe_mk, ht, hD, hw]
  have hpk : ∀ i, R.dstPick i ↔ R'.dstPick i := by
    intro i; unfold Rect.dstPick; rw [hI, hw, hpt, hb]
  unfold DstData.halves Rect.dstHalf
  simp only
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
  · exact mkHalf_congr' hL _ hw (by rw [hI, ht]) hψ hpt hO hpk

theorem PlainData.srcHalves_congr (x x' : PlainData S) (hv : x.R.v = x'.R.v)
    (hb : ∀ s, x.R.blue s ↔ x'.R.blue s) (hps : x.ps = x'.ps) (hO : x.O.pos = x'.O.pos) :
    x.srcHalves = x'.srcHalves := by
  obtain ⟨hL, R, ps, O⟩ := x
  obtain ⟨hL', R', ps', O'⟩ := x'
  simp only at hv hb hps hO ⊢
  have hpk : ∀ i, R.srcPick i ↔ R'.srcPick i := by
    intro i; unfold PlainRect.srcPick; rw [hv, hb]
  unfold PlainData.srcHalves PlainRect.srcHalf
  simp only
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
  · exact mkHalf_congr' hL _ hv rfl (by rw [hv]) hps hO hpk

theorem PlainData.dstHalves_congr (x x' : PlainData S) (hw : x.R.w = x'.R.w)
    (hb : ∀ s, x.R.blue s ↔ x'.R.blue s) (hps : x.ps = x'.ps) (hO : x.O.pos = x'.O.pos) :
    x.dstHalves = x'.dstHalves := by
  obtain ⟨hL, R, ps, O⟩ := x
  obtain ⟨hL', R', ps', O'⟩ := x'
  simp only at hw hb hps hO ⊢
  have hpk : ∀ i, R.dstPick i ↔ R'.dstPick i := by
    intro i; unfold PlainRect.dstPick; rw [hw, hb]
  unfold PlainData.dstHalves PlainRect.dstHalf
  simp only
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
  · exact mkHalf_congr' hL _ hw rfl (by rw [hw]) hps hO hpk


/-! ## Orders from lists -/

theorem length_of_nodup_mem (ps : Fin S.L) (l : List (Fin S.L)) (hnd : l.Nodup)
    (hmem : ∀ p, p ∈ l ↔ p ≠ ps) : l.length = S.L - 1 := by
  rw [← List.toFinset_card_of_nodup hnd]
  have : l.toFinset = univ.erase ps := by
    ext p; simp [hmem]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- An order read off a duplicate-free list of the positions other than `ps`. -/
def orderOfList (ps : Fin S.L) (l : List (Fin S.L)) (hnd : l.Nodup)
    (hmem : ∀ p, p ∈ l ↔ p ≠ ps) : S.Order ps where
  pos k := l.getD k.val S.p₀
  inj := by
    intro i j hij
    have hlen := length_of_nodup_mem ps l hnd hmem
    have hi : i.val < l.length := by omega
    have hj : j.val < l.length := by omega
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact Fin.ext ((hnd.getElem_inj_iff).1 hij)
  ne := by
    intro k
    have hlen := length_of_nodup_mem ps l hnd hmem
    have hk : k.val < l.length := by omega
    simp only [List.getD_eq_getElem _ _ hk]
    exact (hmem _).1 (List.getElem_mem hk)
  surj := by
    intro p hp
    have hlen := length_of_nodup_mem ps l hnd hmem
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 ((hmem p).2 hp)
    refine ⟨⟨i, by omega⟩, ?_⟩
    simp only [List.getD_eq_getElem _ _ hi, hpi]

theorem find_spec (P : Fin S.L → Prop) [DecidablePred P] (h : ∃ p, P p) (d : Fin S.L) :
    P (((List.finRange S.L).find? fun p => decide (P p)).getD d) := by
  cases hf : (List.finRange S.L).find? fun p => decide (P p) with
  | some x => simpa using List.find?_some hf
  | none =>
    obtain ⟨p, hp⟩ := h
    have := List.find?_eq_none.1 hf p (List.mem_finRange p)
    simp [hp] at this

theorem ptOf_notMem (σ : S.Key) (hU : σ.D ≠ univ) : S.ptOf σ ∉ σ.D := by
  have : ∃ p, p ∉ σ.D := by
    by_contra h; push Not at h; exact hU (eq_univ_iff_forall.2 h)
  exact find_spec (fun p => p ∉ σ.D) this S.p₀

theorem psOf_ne (σ : S.Key) (hσ : Odd σ.D.card) (hU : σ.D ≠ univ) : S.psOf σ ≠ S.ptOf σ := by
  obtain ⟨q, hq⟩ := card_pos.1 hσ.pos
  have : ∃ p, p ≠ S.ptOf σ := ⟨q, fun h => ptOf_notMem σ hU (h ▸ hq)⟩
  exact find_spec (fun p => p ≠ S.ptOf σ) this S.p₀

theorem length_filter_finRange (P : Fin S.L → Prop) [DecidablePred P] :
    ((List.finRange S.L).filter fun p => decide (P p)).length = (univ.filter P).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange S.L).filter _)]
  congr 1; ext p; simp

theorem card_I_le (R : S.Rect) : R.I.card ≤ R.Dᶜ.card := by
  apply card_le_card_of_injOn Sigma.fst
  · intro s hs
    simp only [Rect.I, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hs
    simpa using hs.1
  · rintro ⟨p, l⟩ hs ⟨p', l'⟩ hs' (h : p = p')
    simp only [Rect.I, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hs hs'
    obtain ⟨-, rfl⟩ := hs
    obtain ⟨-, rfl⟩ := hs'
    subst h; rfl

variable (hL : Odd S.L) (σ : S.Key) (hσ : Odd σ.D.card)
include hL hσ

/-- A red source of a key with `D ≠ univ` has fitting data, if every position of `D`
has some blue letter. -/
theorem src_fits_exists (hU : σ.D ≠ univ) (v : S.Label) (hc : ∀ p ∉ σ.D, v p = σ.common p)
    (hred : ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩) (hblue : ∀ p ∈ σ.D, ∃ y, S.blueOf B σ ⟨p, y⟩) :
    ∃ x : SrcData S, S.SrcFits B σ v x := by
  have hpt := ptOf_notMem σ hU
  have hps := psOf_ne σ hσ hU
  let w : S.Label := fun p => if h : p ∈ σ.D then Classical.choose (hblue p h) else v p
  let R : S.Rect :=
    { D := σ.D, v := v, w := w, pt := S.ptOf σ, blue := S.blueOf B σ, hD := hσ, hpt := hpt
      agree := fun p hp => by simp only [w, hp, ↓reduceDIte]
      srcRed := hred
      dstBlue := fun p hp => by simp only [w, hp, ↓reduceDIte]; exact Classical.choose_spec (hblue p hp) }
  have hnd : (S.ptOf σ :: (List.finRange S.L).filter fun p => p ≠ S.psOf σ ∧ p ≠ S.ptOf σ).Nodup := by
    refine List.nodup_cons.2 ⟨?_, (List.nodup_finRange _).filter _⟩
    simp
  have hmem : ∀ p, p ∈ (S.ptOf σ :: (List.finRange S.L).filter fun p => p ≠ S.psOf σ ∧ p ≠ S.ptOf σ) ↔
      p ≠ S.psOf σ := by
    intro p
    simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨h, -⟩)
      · exact hps.symm
      · exact h
    · intro h
      by_cases hp : p = S.ptOf σ
      · exact Or.inl hp
      · exact Or.inr ⟨h, hp⟩
  let O := orderOfList (S.psOf σ) _ hnd hmem
  exact ⟨⟨hL, R, S.psOf σ, hps, O, fun _ => rfl⟩, rfl, rfl, rfl, fun _ => Iff.rfl, rfl, rfl⟩

theorem dst_fits_exists (hU : σ.D ≠ univ) (w : S.Label) (hc : ∀ p ∉ σ.D, w p = σ.common p)
    (hblue : ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩) (hred : ∀ p ∈ σ.D, ∃ y, ¬ S.blueOf B σ ⟨p, y⟩) :
    ∃ x : DstData S, S.DstFits B σ w x := by
  have hpt := ptOf_notMem σ hU
  let v : S.Label := fun p => if h : p ∈ σ.D then Classical.choose (hred p h) else w p
  let R : S.Rect :=
    { D := σ.D, v := v, w := w, pt := S.ptOf σ, blue := S.blueOf B σ, hD := hσ, hpt := hpt
      agree := fun p hp => by simp only [v, hp, ↓reduceDIte]
      srcRed := fun p hp => by simp only [v, hp, ↓reduceDIte]; exact Classical.choose_spec (hred p hp)
      dstBlue := hblue }
  have hnd : ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) ++
      (List.finRange S.L).filter (fun p => p ∈ σ.D)).Nodup := by
    refine List.Nodup.append ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) ?_
    intro a ha hb
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    exact ha.1 hb
  have hmem : ∀ p, p ∈ ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) ++
      (List.finRange S.L).filter (fun p => p ∈ σ.D)) ↔ p ≠ S.ptOf σ := by
    intro p
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact h
      · rintro rfl; exact hpt h
    · intro h
      by_cases hp : p ∈ σ.D
      · exact Or.inr hp
      · exact Or.inl ⟨hp, h⟩
  let O := orderOfList (S.ptOf σ) _ hnd hmem
  have hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D := by
    intro k hk
    have h1 := card_I_le R
    have h2 : ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)).length =
        σ.Dᶜ.card - 1 := by
      rw [length_filter_finRange (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)]
      have : univ.filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) = σ.Dᶜ.erase (S.ptOf σ) := by
        ext p; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_compl]; tauto
      rw [this, card_erase_of_mem (mem_compl.2 hpt)]
    have hk' : k.val < ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ)).length := by
      change k.val < R.I.card - 1 at hk
      change R.I.card ≤ σ.Dᶜ.card at h1
      omega
    show List.getD (_ ++ _) k.val S.p₀ ∉ σ.D
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
      List.getElem_append_left hk']
    have := List.getElem_mem hk'
    simp only [List.mem_filter, decide_eq_true_eq] at this
    exact this.2.1
  exact ⟨⟨hL, R, O, hO⟩, rfl, rfl, rfl, fun _ => Iff.rfl,
    fun p hp => by simp only [R, v, hp, ↓reduceDIte]; exact hc p hp, rfl⟩

theorem plain_src_fits_exists (hU : σ.D = univ) (v : S.Label)
    (hred : ∀ p, ¬ S.blueOf B σ ⟨p, v p⟩) (hblue : ∀ p, ∃ y, S.blueOf B σ ⟨p, y⟩) :
    ∃ x : PlainData S, S.PlainSrcFits B σ v x := by
  have hnd : ((List.finRange S.L).filter fun p => p ≠ S.p₀).Nodup := (List.nodup_finRange _).filter _
  have hmem : ∀ p, p ∈ ((List.finRange S.L).filter fun p => p ≠ S.p₀) ↔ p ≠ S.p₀ := by
    intro p; simp
  let R : PlainRect S :=
    { v := v, w := fun p => Classical.choose (hblue p), blue := S.blueOf B σ
      differ := fun p h => by
        have := Classical.choose_spec (hblue p)
        rw [h] at this; exact hred p this
      srcRed := hred
      dstBlue := fun p => Classical.choose_spec (hblue p) }
  exact ⟨⟨hL, R, S.p₀, orderOfList S.p₀ _ hnd hmem⟩, rfl, fun _ => Iff.rfl, rfl, rfl⟩

theorem plain_dst_fits_exists (hU : σ.D = univ) (w : S.Label)
    (hblue : ∀ p, S.blueOf B σ ⟨p, w p⟩) (hred : ∀ p, ∃ y, ¬ S.blueOf B σ ⟨p, y⟩) :
    ∃ x : PlainData S, S.PlainDstFits B σ w x := by
  have hnd : ((List.finRange S.L).filter fun p => p ≠ S.p₀).Nodup := (List.nodup_finRange _).filter _
  have hmem : ∀ p, p ∈ ((List.finRange S.L).filter fun p => p ≠ S.p₀) ↔ p ≠ S.p₀ := by
    intro p; simp
  let R : PlainRect S :=
    { v := fun p => Classical.choose (hred p), w := w, blue := S.blueOf B σ
      differ := fun p h => by
        have := Classical.choose_spec (hred p)
        rw [← h] at this; exact this (hblue p)
      srcRed := fun p => Classical.choose_spec (hred p)
      dstBlue := hblue }
  exact ⟨⟨hL, R, S.p₀, orderOfList S.p₀ _ hnd hmem⟩, rfl, fun _ => Iff.rfl, rfl, rfl⟩

end
end Multiscale.Shape


