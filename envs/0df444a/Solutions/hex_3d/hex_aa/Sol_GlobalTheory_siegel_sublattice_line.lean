-- Prove2me | solution 1 for GlobalTheory.siegel_sublattice_line
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:15:46.010829+00:00
-- url     : https://prove2.me/submissions/539b6814-f529-4836-a323-097f0d7506ad

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyGeneratedLatticeFullEmbeddingStatement
import Definitions.hex_d0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeIsometricEmbeddingEqStatement
import Definitions.hex_3e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsometricEmbeddingStatement
import Definitions.hex_99.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbeddingStatement
import Definitions.hex_bb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineDegreeLowerBound
import Theorems.hex_d2.hex_b0.Thm_GlobalTheory_T_base_change_isometric_embedding
import Theorems.hex_12.hex_13.Thm_GlobalTheory_T_degree_isometric_embedding_eq
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_T_finitely_generated_lattice_full_embedding
import Theorems.hex_f2.hex_4c.Thm_GlobalTheory_T_hermitian_lattice_base_change
import Theorems.hex_5d.hex_da.Thm_GlobalTheory_T_line_degree_le_under_embedding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
theorem solution : GlobalTheory.Published.AbsoluteSiegel → ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (h : HermFam K (Fin m → K)) (L W : Submodule (𝓞 K) (Fin m → K)), Full L → GlobalTheory.Published.ConjInv h → W ≤ L → 1 ≤ latRank K W → ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (h' : HermFam K' (Fin m → K')) (x : Fin m → K'), IsBC h h' ∧ x ≠ 0 ∧ deg h W / latRank K W - Real.log (latRank K W) / 2 - 1 ≤ deg h' (lineLat (latBC K' L) x) := by
  intro HS K _ _ m h L W hL hc hWL hr
  have hWfg : W.FG := Submodule.FG.of_le hL.1 hWL
  obtain ⟨α, hαi, hfull, hmap⟩ := GlobalTheory.T.finitely_generated_lattice_full_embedding K m W hWfg
  let hW : HermFam K (Fin (latRank K W) → K) :=
    { form := fun σ y z => h.form σ (α y) (α z)
      add_right := fun σ x y z => by simp only [map_add]; exact h.add_right σ _ _ _
      smul_right := fun σ a x y => by simp only [map_smul]; exact h.smul_right σ a _ _
      conj_symm := fun σ x y => h.conj_symm σ _ _
      posDef := fun σ k v hv => h.posDef σ k (fun i => α (v i)) (hv.map' α (LinearMap.ker_eq_bot.mpr hαi)) }
  have hWc : GlobalTheory.Published.ConjInv hW := fun σ y z => hc σ (α y) (α z)
  have hdeg : deg hW (W.comap (α.restrictScalars (𝓞 K))) = deg h W := by
    have := GlobalTheory.T.degree_isometric_embedding_eq K _ m hW h α hαi (fun _ _ _ => rfl) _ hfull.1
    rwa [hmap] at this
  obtain ⟨K', i1, i2, i3, hW', x', hBC', hx', hineq⟩ := HS K (latRank K W) hW (W.comap (α.restrictScalars (𝓞 K))) hr hWc hfull 1 one_pos
  obtain ⟨⟨h', hBC⟩, hLf, -⟩ := GlobalTheory.T.hermitian_lattice_base_change K K' m h L hL.1
  obtain ⟨β, hβi, hβf, hβα⟩ := GlobalTheory.T.base_change_isometric_embedding K K' _ m α h hW h' hW' (fun _ _ _ => rfl) hBC hBC'
  have hM' : Full (latBC K' (W.comap (α.restrictScalars (𝓞 K)))) :=
    (GlobalTheory.T.hermitian_lattice_base_change K K' _ hW _ hfull.1).2.1 hfull
  have hmaps : ∀ y ∈ latBC K' (W.comap (α.restrictScalars (𝓞 K))), β y ∈ latBC K' L := by
    intro y hy
    have hle : latBC K' (W.comap (α.restrictScalars (𝓞 K))) ≤ (latBC K' L).comap (β.restrictScalars (𝓞 K')) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      show β _ ∈ latBC K' L
      rw [hβα z]
      exact Submodule.subset_span ⟨α z, hWL hz, rfl⟩
    exact hle hy
  have hD := GlobalTheory.T.line_degree_le_under_embedding K' _ m hW' h' β _ (latBC K' L) x' hβi hβf hM' (hLf hL) hmaps hx'
  refine ⟨K', i1, i2, i3, h', β x', hBC, fun e => hx' (hβi (by rw [e, map_zero])), ?_⟩
  rw [← hdeg]; linarith
