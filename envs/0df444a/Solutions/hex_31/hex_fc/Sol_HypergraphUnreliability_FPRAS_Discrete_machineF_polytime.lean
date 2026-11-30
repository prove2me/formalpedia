-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.machineF_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:44.859715+00:00
-- url     : https://prove2.me/submissions/54092f8f-5ba0-47cc-bdf2-4557353bcdf2

import Mathlib
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Theorems.hex_ed.hex_12.Thm_HypergraphUnreliability_FPRAS_DData_output_toData
import Theorems.hex_4b.hex_31.Thm_HypergraphUnreliability_FPRAS_DData_Alg_core_polytime
import Theorems.hex_6a.hex_33.Thm_HypergraphUnreliability_FPRAS_DData_Alg_outA_prm
import Theorems.hex_9d.hex_d6.Thm_HypergraphUnreliability_FPRAS_Parse_isEncoding_iff
import Theorems.hex_f9.hex_8d.Thm_HypergraphUnreliability_FPRAS_Parse_isEncoding_polytime
import Theorems.hex_3b.hex_7a.Thm_HypergraphUnreliability_FPRAS_Parse_parseData_encode
import Theorems.hex_52.hex_bc.Thm_HypergraphUnreliability_FPRAS_Parse_parseData_polytime
import Theorems.hex_5d.hex_6e.Thm_HypergraphUnreliability_FPRAS_Parse_totalBitsData_polytime
import Theorems.hex_f8.hex_7f.Thm_HypergraphUnreliability_FPRAS_Parse_totalBitsData_toData

open Turing.MultiTapeTM

namespace HypergraphUnreliability.FPRAS.DData.Final

open Parse PT Alg

/-- The machine-friendly form of `Discrete.machineF`. -/
def G (v : List Bool) : List Bool :=
  if (isEncoding (unframe v) && decide (frame (unframe v) ++ dropFrame v = v) &&
      decide ((dropFrame v).length = totalBitsData (parseData (unframe v)))) = true then
    core ((parseData (unframe v), (dropFrame v).reverse), v.length)
  else []

lemma unframe_frame_append' (w u : List Bool) : unframe (frame w ++ u) = w := by
  induction w <;> simp_all [frame, unframe]

lemma dropFrame_frame_append' (w u : List Bool) : dropFrame (frame w ++ u) = u := by
  induction w <;> simp_all [frame, dropFrame]

lemma bridgeInput_eq (w c : List Bool) : bridgeInput w c = frame w ++ c.reverse := by
  simp [bridgeInput, doubledCode, frame]

lemma n_le_length (x : RawInstance) : (toData x).1 ≤ x.encode.length := by
  have h := (isEncoding_iff x.encode).mpr ⟨x, rfl⟩
  unfold isEncoding at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [parseData_encode] at h
  exact h.1.1

lemma totalBitsData_eq (d : RawData) : totalBitsData d = r d * S d * sampleBits d := by
  simp only [totalBitsData, r, S, N, sampleBits, chainBits, events, Q, L, β, cε, n, m,
    Nat.choose_two_right]

lemma G_bridge (x : RawInstance) (coins : List Bool) (hc : coins.length = Discrete.totalBits x) :
    G (bridgeInput x.encode coins) =
      fracCode (Discrete.outFrac (Discrete.output x (fun i => coins.getD i false))) := by
  have hv := bridgeInput_eq x.encode coins
  have hu : unframe (bridgeInput x.encode coins) = x.encode := by
    rw [hv, unframe_frame_append']
  have hd : dropFrame (bridgeInput x.encode coins) = coins.reverse := by
    rw [hv, dropFrame_frame_append']
  have hT : totalBitsData (toData x) = coins.length := by rw [totalBitsData_toData, hc]
  unfold G
  rw [hu, hd, parseData_encode, if_pos]
  · simp only [core, List.reverse_reverse]
    have hlen : (bridgeInput x.encode coins).length = x.encode.length * 2 + (coins.length + 1) := by
      rw [hv]; simp [frame]
    rw [outA_prm, DData.output_toData]
    · exact le_trans (n_le_length x) (by rw [hlen]; omega)
    · intro hSB
      rw [totalBitsData_eq] at hT
      have hr : 1 ≤ r (toData x) := by unfold r; omega
      have h1 : S (toData x) ≤ r (toData x) * S (toData x) * sampleBits (toData x) := by
        calc S (toData x) = 1 * S (toData x) * 1 := by ring
          _ ≤ r (toData x) * S (toData x) * sampleBits (toData x) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul hr le_rfl) hSB
      omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨(isEncoding_iff _).mpr ⟨x, rfl⟩, ?_⟩, ?_⟩
    · exact hv.symm
    · simp [hT]

theorem machineF_eq_G (v : List Bool) : Discrete.machineF v = G v := by
  unfold Discrete.machineF
  split_ifs with h
  · obtain ⟨hc, hv⟩ := Classical.choose_spec (Classical.choose_spec h)
    conv_rhs => rw [hv]
    rw [G_bridge _ _ hc]
  · unfold G
    rw [if_neg]
    intro hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨he, hf⟩, hl⟩ := hg
    obtain ⟨x, hx⟩ := (isEncoding_iff _).mp he
    apply h
    refine ⟨x, (dropFrame v).reverse, ?_, ?_⟩
    · rw [List.length_reverse, hl, ← hx, parseData_encode, totalBitsData_toData]
    · rw [bridgeInput_eq, List.reverse_reverse, hx, hf]

theorem G_pt : ComputableInPolyTime G encBits encBits := by
  have hu : ComputableInPolyTime unframe encBits encBits := .of_tidy ComputableTidilyInPolyTime.unframe
  have hd : ComputableInPolyTime dropFrame encBits encBits :=
    .of_tidy ComputableTidilyInPolyTime.dropFrame
  have hp : ComputableInPolyTime (fun v => parseData (unframe v)) encBits encRawData :=
    (ComputableInPolyTime.of_tidy parseData_polytime).comp hu
  have h1 : ComputableInPolyTime (fun v => isEncoding (unframe v)) encBits encBool :=
    (ComputableInPolyTime.of_tidy isEncoding_polytime).comp hu
  have hfr : ComputableInPolyTime (fun v => frame (unframe v)) encBits encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp hu
  have h2 : ComputableInPolyTime (fun v => decide (frame (unframe v) ++ dropFrame v = v)) encBits
      encBool := by
    have ha : ComputableInPolyTime (fun v => frame (unframe v) ++ dropFrame v) encBits encBits :=
      ComputableInPolyTime.bitsAppend hfr hd
    have hid : ComputableInPolyTime (fun v : List Bool => v) encBits encBits := by fun_prop
    exact .of_tidy (ComputableTidilyInPolyTime.decide_eq' ha.tidy hid.tidy)
  have h3 : ComputableInPolyTime (fun v => decide ((dropFrame v).length =
      totalBitsData (parseData (unframe v)))) encBits encBool := by
    have ha : ComputableInPolyTime (fun v => (dropFrame v).length) encBits encNat :=
      (ComputableInPolyTime.unary_to_binary).comp (ComputableInPolyTime.length_bits.comp hd)
    have hb : ComputableInPolyTime (fun v => totalBitsData (parseData (unframe v))) encBits encNat :=
      (ComputableInPolyTime.of_tidy totalBitsData_polytime).comp hp
    exact .of_tidy (ComputableTidilyInPolyTime.decide_eq' ha.tidy hb.tidy)
  have hg : ComputableInPolyTime (fun v => (isEncoding (unframe v) &&
      decide (frame (unframe v) ++ dropFrame v = v) &&
      decide ((dropFrame v).length = totalBitsData (parseData (unframe v))))) encBits encBool := by
    fun_prop
  have hc : ComputableInPolyTime (fun v => core ((parseData (unframe v), (dropFrame v).reverse),
      v.length)) encBits encBits := by
    have hr : ComputableInPolyTime (fun v => (dropFrame v).reverse) encBits encBits := by
      fun_prop
    have hin : ComputableInPolyTime (fun v => ((parseData (unframe v), (dropFrame v).reverse),
        v.length)) encBits (encPair (encPair encRawData encBits) encUnary) :=
      (hp.prod hr).prod ComputableInPolyTime.length_bits
    have h := ComputableInPolyTime.comp core_polytime hin
    exact h
  unfold G
  exact ComputableInPolyTime.ite hg hc (by fun_prop)

end HypergraphUnreliability.FPRAS.DData.Final

open HypergraphUnreliability.FPRAS in
theorem solution :
    Turing.MultiTapeTM.ComputableInPolyTime Discrete.machineF
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by
  have e : Discrete.machineF = DData.Final.G := funext DData.Final.machineF_eq_G
  rw [e]
  exact DData.Final.G_pt
