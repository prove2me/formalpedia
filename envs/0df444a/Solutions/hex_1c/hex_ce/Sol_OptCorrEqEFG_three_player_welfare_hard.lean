-- Prove2me | solution 1 for OptCorrEqEFG.three_player_welfare_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:29:59.454506+00:00
-- url     : https://prove2.me/submissions/30c21ef3-3595-4aed-a5e0-eac67711f8b5

import Theorems.hex_af.hex_14.Thm_OptCorrEqEFG_etr_bilinear_feasibility
import Theorems.hex_e5.hex_33.Thm_OptCorrEqEFG_write_signed_payoffs
import Theorems.hex_4d.hex_24.Thm_OptCorrEqEFG_bilinear_welfare_correct
import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans
open OptCorrEqEFG OptCorrEqEFG.ThreePlayer OptCorrEqEFG.BilinearGame HZFixp.Main FixpReciprocal OnlineCRS.Combine
open ApproxPolySatCH.Main.Supplement
set_option autoImplicit false

private theorem bit_inj {s t : List Sym}
    (h : s.flatMap EFGData.symBits = t.flatMap EFGData.symBits) : s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [EFGData.symBits]
  | cons a s ih =>
    cases t with
    | nil => simp [EFGData.symBits] at h
    | cons b t =>
      simp only [List.flatMap_cons,EFGData.symBits,List.cons_append,List.nil_append,List.cons.injEq] at h
      have det : ∀ a b : Fin 4, decide (2 ≤ a.val) = decide (2 ≤ b.val) → decide (a.val%2=1) = decide (b.val%2=1) → a=b := by decide
      have he := det a b h.1 h.2.1
      exact congrArg₂ List.cons he (ih h.2.2)


private theorem data_prefix : PrefixFree encNashData := by
  rintro ⟨m,t⟩ ⟨n,u⟩ x y he
  simp only [encNashData,List.append_assoc] at he
  obtain ⟨hm,h⟩ := fNat_prefixFree.fList he
  obtain ⟨ht,e⟩ := fRat_prefixFree.fList.fList h
  cases hm;cases ht;exact ⟨rfl,e⟩

private theorem bad_output : [] ∉ welfareLanguage := by
  rintro ⟨D,q,h,_⟩
  have he : encNashData D.1 ++ fRat q = [] := bit_inj (t:=[]) h.symm
  have hf := (List.append_eq_nil_iff.mp he).2
  simpa [fRat,FixpReciprocal.frame] using hf

theorem solution : CookPvsNP.PolyReducible ETRLanguage welfareLanguage := by
  apply CookPvsNP.polyReducible_trans etr_bilinear_feasibility
  obtain ⟨f,hf,hgood,hbad⟩ := write_signed_payoffs
  refine ⟨f,hf,?_⟩
  intro w
  constructor
  · rintro ⟨S,hn,hk,rfl,hs⟩
    obtain ⟨hv,he⟩ := bilinear_welfare_correct S hn hk
    exact ⟨⟨normal S,hv⟩,0,hgood S hn hk,by simpa using he.mp hs⟩
  · intro hw
    by_cases h : ∃ S : System, 0 < S.n ∧ 0 < S.k ∧ code S = w
    · obtain ⟨S,hn,hk,rfl⟩ := h
      obtain ⟨D,q,hd,hsol⟩ := hw
      rw [hgood _ hn hk] at hd
      obtain ⟨he,hq⟩ := data_prefix (bit_inj hd)
      have eq0 := fRat_prefixFree.injective hq
      rw [← he,← eq0] at hsol
      exact ⟨S,hn,hk,rfl,(bilinear_welfare_correct S hn hk).2.mpr (by simpa using hsol)⟩
    · exact (bad_output (hbad _ h ▸ hw)).elim
