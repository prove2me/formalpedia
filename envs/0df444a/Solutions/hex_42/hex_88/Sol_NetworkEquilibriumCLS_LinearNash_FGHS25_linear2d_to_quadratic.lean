-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.linear2d_to_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:12:58.64086+00:00
-- url     : https://prove2.me/submissions/75061783-eab8-45b2-9f94-e86884378347

import Theorems.hex_83.hex_06.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_backprop_solution
import Theorems.hex_44.hex_3e.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_qp_encoder_poly
import Theorems.hex_94.hex_e9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_qp_decoder_poly
import Theorems.hex_21.hex_33.Thm_NetworkEquilibriumCLS_LinearNash_encQuadratic_injective

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

theorem solution : SearchReduces linear2dSearch quadraticSearch := by
  obtain ⟨f, hf, hfs⟩ := qp_encoder_poly
  obtain ⟨g, hg, hgs⟩ := qp_decoder_poly
  refine ⟨f, g, hf, hg, ?_⟩
  rintro s ⟨gates, ε, δ', hv, hε, hδ, rfl⟩
  have hm : 0 < mV gates := by unfold mV nV; omega
  refine ⟨⟨mV gates, hm, fghsQuad gates δ', (hfs gates ε δ' hv hε hδ).symm⟩, ?_⟩
  rintro t ⟨m, _, p, hp, z, rfl, hk⟩
  rw [hfs gates ε δ' hv hε hδ] at hp
  obtain ⟨rfl, hpe⟩ := encQuadratic_injective _ _ hp
  cases hpe
  have hgt := hgs gates ε δ' z
  unfold pairCode at hgt
  rw [hgt]
  obtain ⟨u, hu, hb⟩ := backprop_solution gates ε δ' hv hε hδ (fun i => (z i : ℝ)) hk
  exact ⟨gates, ε, δ', hv, hε, hδ, rfl, fun i => z (inIdx gates i), rfl, u, hu, hb⟩
