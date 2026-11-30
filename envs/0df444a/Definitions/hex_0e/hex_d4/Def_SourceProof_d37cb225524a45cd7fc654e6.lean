-- Prove2me | Definitions.hex_0e.hex_d4.Def_SourceProof_d37cb225524a45cd7fc654e6
-- name    : SourceProof_d37cb225524a45cd7fc654e6
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:11.131501+00:00
-- url     : https://prove2.me/theorems/0ed445da-dea7-57bd-8736-c86bb54dedda
-- title:
--   Source proof: lintegral sup rpow edist succ
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist succ in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L235-L262

import Definitions.hex_5a.hex_5f.Def_SourceProof_118ce15cee83d7bcbb2fdd87
import Definitions.hex_de.hex_a7.Def_SourceProof_1311ec0419bb40a82f294e79
import Definitions.hex_c7.hex_30.Def_SourceProof_35b377b571c3a4b02e2c8d30
import Definitions.hex_08.hex_ba.Def_SourceProof_d3b4227567db9d6d1f380ade

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

namespace ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem _root_.Prove2MeSourceProof.h_d37cb225524a45cd7fc654e6 (hX : IsAEKolmogorovProcess X P p q M)
    (hC : ∀ n, IsCover (ε n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J) (hjk : j < k) :
    ∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSeq C t k j) ω) (X (chainingSeq C t k (j + 1)) ω) ^ p ∂P
      ≤ #(C (j + 1)) * M * ε j ^ q := by
  refine (Set.eq_empty_or_nonempty J).elim (by rintro rfl; simp_all [iSup_subtype]) (fun hJ => ?_)
  -- Define the set `C'`, which is called `C` in the blueprint
  let f₀ : { x : T // x ∈ C (j + 1) } → T × T := fun x => (chainingSeq C x (j + 1) j, x.1)
  have hf₀ : Function.Injective f₀ := fun x y h => Subtype.ext (congrArg Prod.snd h)
  let C' : Finset (T × T) := (C (j + 1)).attach.map ⟨f₀, hf₀⟩
  have hC' : #C' = #(C (j + 1)) := by simp [C']
  -- First step: reindex from a `C k`-indexed supremum to a `C'`-indexed supremum
  let f (ω : Ω) : { x : T × T // x ∈ C' } → ℝ≥0∞ :=
    fun x => (edist (X x.1.1 ω) (X x.1.2 ω)) ^ p
  let g (ω : Ω) : { x : T // x ∈ C k } → { x : T × T // x ∈ C' } :=
    fun x => ⟨f₀ ⟨chainingSeq C x k (j + 1),
      _root_.Prove2MeSourceProof.h_1311ec0419bb40a82f294e79 (fun i ↦ (hC i).nonempty hJ) x.2 (n := j + 1) (by omega)⟩, by simp [C']⟩
  have hle := lintegral_mono (μ := P) (fun ω => iSup_comp_le (f ω) (g ω))
  simp only [f, g, f₀] at hle
  conv_lhs at hle =>
    right; ext ω; congr; ext x;
      rw [_root_.Prove2MeSourceProof.h_118ce15cee83d7bcbb2fdd87 (j + 1) (by omega) j (by omega)]
  -- Second step: apply previous results
  refine hle.trans (hC' ▸ _root_.Prove2MeSourceProof.h_d3b4227567db9d6d1f380ade hX (ε := ε j) C' ?_)
  rintro u hu
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hu
  simp only [Function.Embedding.coeFn_mk, f₀]
  exact _root_.Prove2MeSourceProof.h_35b377b571c3a4b02e2c8d30 hC hC_subset u.2
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


