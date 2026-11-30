-- Prove2me | Definitions.hex_ea.hex_b8.Def_HRC_SYN1
-- name    : HRC_SYN1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:19:24.037595+00:00
-- url     : https://prove2.me/theorems/eab8e9d5-64d3-513b-8f39-e41ce49c30b8
-- title:
--   Hypergraph recovery library, part SYN1 (syndrome decoding)
-- statement:
--   Part `HRC_SYN1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component SYN (syndrome decoding).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Syndrome decoding: a computable field structure on bit lists, BCH-type labels and their decoder (Lemma A.2), sparse recovery from power syndromes by trace splitting (Theorem A.3), and recovery of a sparse full cut (Theorem A.6), instantiated over the cyclotomic binary fields.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.SYN.GDefs`: SYN/GDefs — concrete computable decoders over `G (levB n r)` (O(K) workspace outer decoder)
--
--   - `Solutions.SYN.PadeAdapt`: SYN/PadeAdapt — adapter: fork PADE's `padeLam_spec` / `padeCoef_spec` in SYN's form (`LamSpec`, `CoefSpec`)
--
--   - `Solutions.SYN.Main`: SYN/Main — concrete instantiation over the cyclotomic bit-list fields, degrees, bit coordinates
--
--   It builds on the parts `HRC_ALG2`, `HRC_MEAS1`, `HRC_PADE1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix A, Lemma A.2, Theorems A.3 and A.6

import Mathlib
import Definitions.hex_0a.hex_e1.Def_HRC_ALG2
import Definitions.hex_33.hex_7e.Def_HRC_MEAS1
import Definitions.hex_c9.hex_83.Def_HRC_PADE1

section
namespace HypRecov.SYN
open HypRecov.GF
def gOuterDec (n r Kb : ℕ) (S : List (G (levB n r))) : Option (List (List ℕ × G (levB n r))) :=
  outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) (gInnerDec n r) ((gLD n r).alphaL r)
    r Kb S
def gFullCutDec (n r Kb : ℕ) (R : ℕ → ℕ → G (levB n r)) (S : List ℕ) : Option (List (List ℕ)) :=
  (gLD n r).fullCutDec PADE.padeLam PADE.padeCoef n r Kb (d (levB n r)) (gBasis n r) R S
end HypRecov.SYN

end
section
namespace HypRecov.SYN
theorem padeLam_lamSpec {K : Type} [Field K] [DecidableEq K] : LamSpec (K := K) PADE.padeLam := by
  intro Kb t x c s hx hx0 hc htK _ hs
  obtain ⟨l, hl, hP, -, -⟩ := PADE.padeLam_spec Kb s x c hx hx0 hc htK hs
  exact ⟨l, hl, hP⟩
theorem padeCoef_coefSpec {K : Type} [Field K] [DecidableEq K] :
    CoefSpec (K := K) PADE.padeLam PADE.padeCoef := by
  intro Kb t x c s hx hx0 hc htK _ hs lam hlam i
  obtain ⟨l, hl, hP, -, -⟩ := PADE.padeLam_spec Kb s x c hx hx0 hc htK hs
  rw [hlam] at hl
  cases hl
  exact PADE.padeCoef_spec Kb s x c hx hx0 htK hs _ hP i
end HypRecov.SYN

end
section
namespace HypRecov.SYN
open HypRecov.GF HypRecov.ALG HypRecov.LA
set_option linter.unusedSectionVars false
def gM (n r : ℕ) : ℕ := 3 ^ (levB n r - levA n)
theorem n_lt_pow_levA (n : ℕ) : n < 2 ^ d (levA n) :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (le_d_gfLevel _))
theorem gLD_valid (n r : ℕ) : (gLD n r).Valid n r (gM n r) where
  hβ v w hv hw h := by
    have := n_lt_pow_levA n
    exact gBeta_inj (a := levA n) (by omega) (by omega) h
  hm := by
    have h1 := le_d_gfLevel (4 * r)
    have h2 : levB n r - levA n = gfLevel (4 * r) := by unfold levB; omega
    unfold gM; rw [h2]; unfold d at h1; omega
  hcoord c j hj := gCoord_sum (levA_le_levB n r) c j hj
theorem gTrace01 (n r : ℕ) (y : G (levB n r)) :
    trF (d (levB n r)) y = 0 ∨ trF (d (levB n r)) y = 1 := trF_G_01 _ y
theorem gTraceSep (n r : ℕ) (x : G (levB n r)) (hx : x ≠ 0) :
    ∃ b ∈ gBasis n r, trF (d (levB n r)) (b * x) ≠ 0 := by
  obtain ⟨t, ht, h⟩ := trF_G_sep _ x hx
  exact ⟨gRoot _ ^ t, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, h⟩
noncomputable abbrev gAlpha (n r : ℕ) (T : Finset (Fin n)) : G (levB n r) := (gLD n r).alphaF r T
theorem gInnerDec_alpha (n r : ℕ) (T : Finset (Fin n)) (hT : T.card ≤ r) :
    gInnerDec n r ((gLD n r).alphaL r (canon T)) = some (canon T) :=
  (gLD_valid n r).innerDec_alpha T hT
theorem gInnerDec_sound (n r : ℕ) (x : G (levB n r)) (T : List ℕ) (h : gInnerDec n r x = some T) :
    T = canon (toFS n T) ∧ T.length ≤ r ∧ (gLD n r).alphaL r T = x :=
  LabelData.innerDec_sound h
theorem gAlpha_inj (n r : ℕ) {T T' : Finset (Fin n)} (hT : T.card ≤ r) (hT' : T'.card ≤ r)
    (h : gAlpha n r T = gAlpha n r T') : T = T' := (gLD_valid n r).alphaF_inj hT hT' h
theorem gAlpha_ne_zero (n r : ℕ) {T : Finset (Fin n)} (hT : T.card ≤ r) (hne : T.Nonempty) :
    gAlpha n r T ≠ 0 := (gLD_valid n r).alphaF_ne_zero hT hne
theorem gOuterDec_complete (n r Kb : ℕ) (es : List (List ℕ)) (μ : List ℕ → G (levB n r))
    (hnd : es.Nodup) (hcan : ∀ e ∈ es, ∃ T : Finset (Fin n), e = canon T ∧ T.card = r)
    (hμ : ∀ e ∈ es, μ e ≠ 0) (hlab0 : ∀ e ∈ es, (gLD n r).alphaL r e ≠ 0) (hK : es.length ≤ Kb)
    (S : List (G (levB n r))) (hSlen : S.length = 2 * Kb)
    (hS : ∀ j < 2 * Kb, S.getD j 0 = (es.map fun e => μ e * (gLD n r).alphaL r e ^ j).sum) :
    ∃ L, gOuterDec n r Kb S = some L ∧ L.Perm (es.map fun e => (e, μ e)) :=
  outerDec_complete _ _ padeLam_lamSpec padeCoef_coefSpec _ _ (gTrace01 n r) (gTraceSep n r) _ _ r
    Kb es μ hnd
    (fun e he => by
      obtain ⟨T, rfl, hT⟩ := hcan e he
      exact gInnerDec_alpha n r T hT.le)
    (fun e he => by
      obtain ⟨T, rfl, hT⟩ := hcan e he
      rw [length_canon, hT])
    hμ hlab0 hK S hSlen hS
theorem gOuterDec_sound (n r Kb : ℕ) (S : List (G (levB n r))) (L : List (List ℕ × G (levB n r)))
    (h : gOuterDec n r Kb S = some L) :
    L.length ≤ Kb ∧ (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, ∃ T : Finset (Fin n), p.1 = canon T ∧ T.card = r) ∧
      ∀ j < 2 * Kb, S.getD j 0 = (L.map fun p => p.2 * (gLD n r).alphaL r p.1 ^ j).sum := by
  obtain ⟨h1, h2, h3, h4⟩ := outerDec_sound _ _ _ _ _ _ _ _ _ _ h
  refine ⟨h1, h2, fun p hp => ?_, h4⟩
  obtain ⟨hlen, z, hz⟩ := h3 p hp
  obtain ⟨hc, -, -⟩ := gInnerDec_sound n r z p.1 hz
  exact ⟨toFS n p.1, hc, by rw [← length_canon, ← hc, hlen]⟩
noncomputable abbrev gReg (n r : ℕ) (Eg : Finset (Finset (Fin n))) : ℕ → ℕ → G (levB n r) :=
  (gLD n r).fcReg r Eg
theorem gFullCutDec_complete (n r Kb : ℕ) (Eg : Finset (Finset (Fin n))) (hE : ∀ e ∈ Eg, e.card = r)
    (S : List ℕ) (hcut : (bdry Eg (toFS n S)).card ≤ Kb) :
    gFullCutDec n r Kb (gReg n r Eg) S = some (((bdry Eg (toFS n S)).image canon).sort (· ≤ ·)) :=
  (gLD_valid n r).fullCutDec_complete _ _ _ padeLam_lamSpec padeCoef_coefSpec _ _ (gTrace01 n r)
    (gTraceSep n r) Kb Eg hE S hcut
theorem gFullCutDec_sound (n r Kb : ℕ) (R : ℕ → ℕ → G (levB n r)) (S : List ℕ)
    (out : List (List ℕ)) (h : gFullCutDec n r Kb R S = some out) :
    out.length ≤ Kb ∧ out.Nodup ∧ out.Pairwise (· ≤ ·) ∧
      ∀ l ∈ out, ∃ e : Finset (Fin n), l = canon e ∧ e.card = r ∧
        (e ∩ toFS n S).Nonempty ∧ (e \ toFS n S).Nonempty :=
  LabelData.fullCutDec_sound _ _ _ Kb _ _ R S out h
theorem gFullCutDec_eq_idealOrc (n r Kb : ℕ) (Eg : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ Eg, e.card = r) (D : List (List ℕ)) (S : List ℕ)
    (hcut : (bdry (Eg \ toFam n D) (toFS n S)).card ≤ Kb) :
    gFullCutDec n r Kb (gReg n r (Eg \ toFam n D)) S = idealOrc n Kb Eg D S := by
  rw [gFullCutDec_complete n r Kb _ (fun e he => hE e (Finset.mem_sdiff.mp he).1) S hcut, idealOrc,
    if_pos hcut]
theorem gReg_sdiff (n r : ℕ) (Eg Dg : Finset (Finset (Fin n))) (hD : Dg ⊆ Eg) (v j : ℕ) :
    gReg n r (Eg \ Dg) v j = gReg n r Eg v j - ∑ e ∈ Dg, (gLD n r).fcValL r v j (canon e) :=
  (gLD n r).fcReg_sdiff r Eg Dg hD v j
theorem fcValL_eq_fFC {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K]
    (L : LabelData E K) {n : ℕ} (r : ℕ) (v : Fin n) (j : ℕ) (C : Finset (Fin n)) :
    L.fcValL r v.val j (canon C) = MEAS.fFC (fun w : Fin n => L.gam r w.val) v j C := by
  have hmem : v.val ∈ canon C ↔ v ∈ C := by
    rw [mem_canon]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  simp only [LabelData.fcValL, MEAS.fFC, hmem, LabelData.alphaL_canon]
  rfl
theorem degLE_fcVal {E K : Type} [Field E] [DecidableEq E] [Field K] [DecidableEq K] [CharP K 2]
    (L : LabelData E K) (n r v k j : ℕ) (hj : j < 2 * (k - 1)) :
    MEAS.DegLE (fun C : Finset (Fin n) => L.fcValL r v j (canon C)) (Nat.clog 2 k + 1) := by
  by_cases hv : v < n
  · have := MEAS.degLE_fFC_clog (fun w : Fin n => L.gam r w.val) ⟨v, hv⟩ k j hj
    convert this using 1
    funext C
    exact fcValL_eq_fFC L r ⟨v, hv⟩ j C
  · have h0 : (fun C : Finset (Fin n) => L.fcValL r v j (canon C)) = fun _ => 0 := by
      funext C
      have : v ∉ canon C := fun h => hv ((mem_canon C v).mp h).1
      simp [LabelData.fcValL, this]
    rw [h0]
    exact MEAS.degLE_zero_fun _
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0
theorem bitZ_xor (a b : Bool) : bitZ (xor a b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide
def gBits (l : ℕ) : G l →+ (Fin (d l) → ZMod 2) where
  toFun x t := bitZ (x.1.getD t false)
  map_zero' := by
    funext t
    show bitZ ((gfZero l).getD t false) = 0
    simp [gfZero, bitZ]
  map_add' x y := by
    funext t
    show bitZ ((gfAdd x.1 y.1).getD t false) = bitZ (x.1.getD t false) + bitZ (y.1.getD t false)
    have hx : (t : ℕ) < x.1.length := by rw [x.2]; exact t.2
    have hy : (t : ℕ) < y.1.length := by rw [y.2]; exact t.2
    rw [gfAdd, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
      List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy, bitZ_xor]
theorem gBits_injective (l : ℕ) : Function.Injective (gBits l) := by
  intro x y h
  apply Subtype.ext
  apply List.ext_getElem (by rw [x.2, y.2])
  intro t h1 h2
  have := congrFun h ⟨t, by rw [← x.2]; exact h1⟩
  simp only [gBits, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem _ _ h2] at this
  revert this
  cases x.1[t] <;> cases y.1[t] <;> simp [bitZ]
end HypRecov.SYN

end


